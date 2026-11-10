"""HTTP end-to-end checks of tracker v3.2 ("valun-circulating-credit/4": bound notes version 3, transfer version 4,
prior acknowledgments over "basis/prior-ack/1") on a pure-credit basis_server.

Covers GET /capabilities and GET /tracker/state (data.local_digest); the timestamp residues (995-999 reserved on
POST /notes, each refusal naming the operation its residue belongs to; 000-994 ordinary); bound notes at 997 with the
issuer's prior acknowledgment PA(I,R,P,p,ts) of the edge's stored total and timestamp, refused once older than one
hour (novation_expired); debt transfers at 999 with seven signatures, two of them the creditors' prior
acknowledgments PA(A,B,X,p,T) and PA(A,C,Y,q,T), the optional diagnostic prior totals and timestamps, every slot
tampered on its own, the version-3 acknowledgments (note messages) refused, and the structural
refusals (absent from-edge, amount 0, B == C, A in {B, C}); set-offs at 998 with per-edge timestamps, and the malformed
ones (1 or 65 edges, a pair named twice, also at two timestamps, a self-edge, a zero decrease); the one-hour maximum
age; bound-only edges; the error codes; and two attacks that version 3 refuses: the F-A amplification (the edges move
between signing and submission) and the colluding-payer underpayment (a hidden note raises the new creditor's edge);
and the two that version 4 / bound notes version 3 refuse (audit VS-1, readiness R-17): a retry built on the same
prior state applies after the edges returned to the acknowledged totals (a transfer, and a bound note).
Every refusal is also checked to change nothing. With --bin it finally starts the binary with pure_credit = true on
stores seeded with a committed and with a pending on-chain total, and requires it to refuse: exit status 1, stderr
starting 'refusing to start in pure_credit mode: ', nothing served.

Run it one of two ways; it prints one line per check, then 'N passed, N failed, N skipped' and 'all checks passed' or
'N failed', and exits 0 or 1:
  PORT=3161 NFT=<64 hex> TOKEN=<64 hex> python3 driver.py
      against a running pure-credit v3 tracker that serves token TOKEN (its notes use denomination token:TOKEN); the
      startup refusals need --bin and are skipped;
  python3 driver.py --bin <v3 basis_server> [--port 3161] [--workdir /home/valun] [--keep] [--seed-tool <path>]
      writes an [ergo.scanner] config with `pure_credit = true` in a new scratch run folder under --workdir,
      starts the tracker there, runs the checks, stops it, runs the startup refusals on the same port, and removes the
      folder (kept with --keep, when a check fails, or on any exception, and its path is printed).
--seed-tool (or SEED_TOOL) is the basis_store example seed_onchain_confirmation (cargo build --release --offline
-p basis_store --example seed_onchain_confirmation); without it, and without one in <dir of --bin>/examples/, the
startup refusals are skipped (and reported as skipped).
EXPECT_COMMIT=<sha> additionally requires GET /capabilities to report that build commit.
All keys are throwaway keys generated for the run.
"""
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import time

sys.dont_write_bytecode = True  # no __pycache__ in the worktree from the local imports below
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import basis as vb  # Valun's Basis signer (checked against Basis's own test vectors)
import prior_ack as pa  # the tracker v3.2 prior-acknowledgment message (checked against the shared fixed vector)
import tracker as tk

FAILS = []
PASSED = [0]
SKIPPED = []
PORT = NFT = DENOM = None
ORD = 500  # the millisecond part of the driver's ordinary notes
MAX_AGE_MS = 3600000  # NOVATION_MAX_AGE_MS, for transfers, set-off edges and bound notes (since version 2)
PRIOR_ACK = 'basis/prior-ack/1'  # the tag of the prior-acknowledgment message (tracker v3.2)
REFUSAL_PREFIX = 'refusing to start in pure_credit mode: '

TRANSFER_SLOTS = ['issuer_from', 'issuer_to', 'from_recipient_prior', 'from_recipient', 'from_recipient_to',
                  'to_recipient_prior', 'to_recipient']


def check(name, cond, detail=''):
    print(('PASS ' if cond else 'FAIL ') + name + ('' if cond else f'  -> {str(detail)[:500]}'), flush=True)
    if cond:
        PASSED[0] += 1
    else:
        FAILS.append(name)


def skip(name, why):
    print(f'SKIP {name}  ({why})', flush=True)
    SKIPPED.append(name)


def call(method, path, body=None, raw=None):
    return tk.call(PORT, method, path, body, raw)


def code(r):
    return r.get('code') if isinstance(r, dict) else None


def message(r):
    return r.get('error') if isinstance(r, dict) else None


class Clock:
    """Strictly increasing timestamps, one second apart, starting `start_s` seconds ago; `at(ms)` picks the residue."""

    def __init__(self, now_ms, start_s=900):
        self.now_s = now_ms // 1000
        self.second = self.now_s - start_s

    def at(self, ms):
        self.second += 1
        if self.second > self.now_s - 5:
            raise RuntimeError('the driver ran out of past timestamps')
        return self.second * 1000 + ms

    def expired(self, ms):
        """A timestamp two minutes past the one-hour maximum age."""
        return (self.now_s - 3600 - 120) * 1000 + ms

    def future(self, ms):
        return (self.now_s + 600) * 1000 + ms


class Key:
    def __init__(self, name):
        self.name = name
        self.secret = vb.generate_secret()
        self.pk = vb.public_key(self.secret)
        self.hex = self.pk.hex()

    def sign(self, issuer, recipient, total, ts):
        """This key's signature over the standard note message M(issuer, recipient, total, ts)."""
        return vb.sign(vb.note_message(issuer.pk, recipient.pk, total, ts, NFT, DENOM), self.secret, self.pk).hex()

    def ack(self, issuer, recipient, prior_total, prior_ts, ts):
        """This key's prior acknowledgment PA(issuer, recipient, prior_total, prior_ts, ts) (tracker v3.2)."""
        msg = pa.prior_ack_message(issuer.pk, recipient.pk, prior_total, prior_ts, ts, NFT, DENOM)
        return vb.sign(msg, self.secret, self.pk).hex()


def verifies(sig_hex, signer, issuer, recipient, total, ts):
    return vb.verify(bytes.fromhex(sig_hex), vb.note_message(issuer.pk, recipient.pk, total, ts, NFT, DENOM), signer.pk)


def verifies_ack(sig_hex, signer, issuer, recipient, prior_total, prior_ts, ts):
    msg = pa.prior_ack_message(issuer.pk, recipient.pk, prior_total, prior_ts, ts, NFT, DENOM)
    return vb.verify(bytes.fromhex(sig_hex), msg, signer.pk)


def note(issuer, recipient, total, ts, signature=None, prior=None, prior_total=None, prior_timestamp=None):
    body = {'issuer_pubkey': issuer.hex, 'recipient_pubkey': recipient.hex, 'amount': total, 'timestamp': ts,
            'signature': signature or issuer.sign(issuer, recipient, total, ts), 'tracker_nft_id': NFT.hex(),
            'denomination': DENOM}
    if prior is not None:
        body['prior_signature'] = prior
    if prior_total is not None:
        body['prior_total'] = prior_total
    if prior_timestamp is not None:
        body['prior_timestamp'] = prior_timestamp
    return call('POST', '/notes', body)


def bound(issuer, recipient, prior_value, total, ts, prior_signer=None, ack_ts=None, send_total=True, prior_ts=None,
          send_stamp=False):
    """A bound note (ts ending in 997): `prior_signer` (default the issuer) acknowledges the edge in the state
    (`prior_value`, `prior_ts`) for the operation at `ack_ts` (default ts). `prior_ts` defaults to the edge's stored
    timestamp as read now (0 for an absent edge): an honest issuer acknowledges what it reads."""
    p = stamp(issuer, recipient) if prior_ts is None else prior_ts
    prior = (prior_signer or issuer).ack(issuer, recipient, prior_value, p, ts if ack_ts is None else ack_ts)
    return note(issuer, recipient, total, ts, prior=prior, prior_total=prior_value if send_total else None,
                prior_timestamp=p if send_stamp else None)


def get_note(issuer, recipient):
    s, r = call('GET', f'/notes/issuer/{issuer.hex}/recipient/{recipient.hex}?denomination={DENOM}')
    if s != 200 or not isinstance(r, dict):
        return None
    return r.get('data')


def edge(issuer, recipient):
    n = get_note(issuer, recipient)
    return n.get('amount_collected') if isinstance(n, dict) else None


def stamp(issuer, recipient):
    """The edge's stored timestamp, 0 when it has no note (the prior timestamp an absent edge is acknowledged at)."""
    n = get_note(issuer, recipient)
    return n.get('timestamp', 0) if isinstance(n, dict) else 0


def edges(*pairs):
    return tuple(edge(i, r) for i, r in pairs)


def transfer_body(a_, b_, c_, x, y, amount, ts, totals=True, px=None, py=None):
    """B pays C `amount` of A's debt: the seven signatures of transfer version 4 over the states (X, p) of A->B and
    (Y, q) of A->C. p and q default to the edges' stored timestamps as read now (0 for an absent edge): honest
    creditors acknowledge what they read. With `totals`, the diagnostic prior totals and timestamps are sent too."""
    f, t = max(x - amount, 0), y + amount
    p = stamp(a_, b_) if px is None else px
    q = stamp(a_, c_) if py is None else py
    body = {'issuer_pubkey': a_.hex, 'from_recipient_pubkey': b_.hex, 'to_recipient_pubkey': c_.hex,
            'denomination': DENOM, 'amount': amount, 'timestamp': ts,
            'issuer_from_signature': a_.sign(a_, b_, f, ts),
            'issuer_to_signature': a_.sign(a_, c_, t, ts),
            'from_recipient_prior_signature': b_.ack(a_, b_, x, p, ts),
            'from_recipient_signature': b_.sign(a_, b_, f, ts),
            'from_recipient_to_signature': b_.sign(a_, c_, t, ts),
            'to_recipient_prior_signature': c_.ack(a_, c_, y, q, ts),
            'to_recipient_signature': c_.sign(a_, c_, t, ts)}
    if totals:
        body.update(from_prior_total=x, to_prior_total=y, from_prior_timestamp=p, to_prior_timestamp=q)
    return body


def transfer(body):
    return call('POST', '/notes/transfer', body)


def sedge(issuer, recipient, before, decrease, ts, own=False):
    """One set-off edge: issuer and creditor sign M(I, R, before - decrease, ts); `own` sends ts as its timestamp."""
    t = before - decrease
    e = {'issuer_pubkey': issuer.hex, 'recipient_pubkey': recipient.hex, 'decrease': decrease,
         'issuer_signature': issuer.sign(issuer, recipient, t, ts),
         'recipient_signature': recipient.sign(issuer, recipient, t, ts)}
    if own:
        e['timestamp'] = ts
    return e


def setoff(ts, edge_list, **extra):
    return call('POST', '/notes/setoff', dict({'denomination': DENOM, 'timestamp': ts, 'edges': edge_list}, **extra))


def refused(name, resp, status, want_code, now_state, before_state, word=None):
    """`resp` is a refusal with this status and code (and, with `word`, a message containing it); nothing changed."""
    s, r = resp
    check(name, s == status and code(r) == want_code and (word is None or word in (message(r) or '')), (s, r))
    check('...and changes nothing', now_state() == before_state, (before_state, now_state()))


def expected_capabilities(commit):
    return {'success': True, 'data': {
        'tracker': 'basis', 'build': 'valun-circulating-credit/4', 'commit': commit, 'pure_credit': True,
        'reserved_ms': [995, 996, 997, 998, 999],
        'bound_notes': {'ms': 997, 'version': 3, 'max_age_ms': MAX_AGE_MS, 'prior_ack': PRIOR_ACK},
        'bound_only_edges': True,
        'novation': {'max_age_ms': MAX_AGE_MS,
                     'transfer': {'ms': 999, 'version': 4, 'signatures': TRANSFER_SLOTS, 'prior_ack': PRIOR_ACK},
                     'setoff': {'ms': 998, 'version': 3, 'max_edges': 64, 'per_edge_timestamps': True,
                                'signatures_per_edge': ['issuer', 'recipient']}},
        'onchain_edges': 0, 'novations_disabled_reason': None}}


def capabilities_and_state():
    s, r = call('GET', '/capabilities')
    data = r.get('data') if isinstance(r, dict) else None
    commit = data.get('commit') if isinstance(data, dict) else None
    want = os.environ.get('EXPECT_COMMIT') or commit
    check('GET /capabilities reports the exact v3.2 contract (build valun-circulating-credit/4, bound notes version 3 '
          'and transfer version 4 with prior_ack basis/prior-ack/1, max_age_ms 3600000, pure_credit, no on-chain edges, '
          'novations enabled)', s == 200 and r == expected_capabilities(want), (s, r))
    print(f'INFO capabilities commit: {commit}')
    if os.environ.get('EXPECT_COMMIT'):
        check('...built from the expected commit', commit == os.environ['EXPECT_COMMIT'], commit)
    s, r = call('GET', '/tracker/state')
    d = r.get('data') if isinstance(r, dict) else None
    digest = d.get('local_digest') if isinstance(d, dict) else None
    check('GET /tracker/state returns data.local_digest', s == 200 and isinstance(digest, str)
          and re.fullmatch(r'[0-9a-f]{2,}', digest or '') is not None, (s, r))
    return digest


def residues(clk):
    a, b = Key('A1'), Key('B1')
    s, r = note(a, b, 100, clk.at(ORD))
    check('an ordinary note (A1->B1 100) is accepted', s == 201 and edge(a, b) == 100, (s, r))
    operation = {995: 'reserved (exchange)', 996: 'reserved (triad compress)',
                 998: 'reserved for set-offs (POST /notes/setoff)',
                 999: 'reserved for debt transfers (POST /notes/transfer)'}
    for ms in (995, 996, 998, 999):
        refused(f'POST /notes refuses a timestamp ending in {ms} ms (reserved_timestamp), and the message names its '
                f'operation ({operation[ms]})', note(a, b, 110, clk.at(ms)), 400, 'reserved_timestamp',
                lambda: edge(a, b), 100, word=f'ending in {ms} ms are {operation[ms]}')
    refused('POST /notes refuses a 997 ms note without prior_signature (reserved_timestamp: a bound note needs '
            'prior_signature)', note(a, b, 110, clk.at(997)), 400, 'reserved_timestamp', lambda: edge(a, b), 100,
            word='a bound note needs prior_signature')
    s, r = note(a, b, 110, clk.at(994))
    check('a note ending in 994 ms is ordinary and accepted', s == 201 and edge(a, b) == 110, (s, r))
    s, r = note(a, b, 120, clk.at(0))
    check('a note ending in 000 ms is ordinary and accepted', s == 201 and edge(a, b) == 120, (s, r))
    return a, b


def bound_notes(clk, a, b):
    c, e, f = Key('C1'), Key('E1'), Key('F1')
    p = edge(a, b)  # 120
    pt = stamp(a, b)
    ts = clk.at(ORD)
    refused('prior_signature on an ordinary (non-997) note is refused (invalid_request)',
            note(a, b, p + 10, ts, prior=a.ack(a, b, p, pt, ts)), 400, 'invalid_request', lambda: edge(a, b), p)
    refused('prior_total without prior_signature on a 997 ms note is refused (reserved_timestamp, not invalid_request)',
            note(a, b, p + 10, clk.at(997), prior_total=p), 400, 'reserved_timestamp', lambda: edge(a, b), p,
            word='a bound note needs prior_signature')
    refused('prior_timestamp without prior_signature on a 997 ms note is refused (reserved_timestamp)',
            note(a, b, p + 10, clk.at(997), prior_timestamp=pt), 400, 'reserved_timestamp', lambda: edge(a, b), p,
            word='a bound note needs prior_signature')
    refused('prior_timestamp without prior_signature on an ordinary note is refused (invalid_request)',
            note(a, b, p + 10, clk.at(ORD), prior_timestamp=pt), 400, 'invalid_request', lambda: edge(a, b), p,
            word='prior_timestamp is only valid together with prior_signature')
    refused('a bound note whose prior_total is not the stored total is refused (409 stale_prior)',
            bound(a, b, p - 1, p + 10, clk.at(997)), 409, 'stale_prior', lambda: edge(a, b), p)
    refused('a bound note whose prior acknowledgment covers another total is refused (invalid_prior_signature)',
            bound(a, b, p + 1, p + 10, clk.at(997), send_total=False), 400, 'invalid_prior_signature',
            lambda: edge(a, b), p)
    refused('a prior acknowledgment signed by the recipient instead of the issuer is refused (invalid_prior_signature)',
            bound(a, b, p, p + 10, clk.at(997), prior_signer=b), 400, 'invalid_prior_signature', lambda: edge(a, b), p)
    ts = clk.at(997)
    refused('a prior acknowledgment signed for another timestamp is refused (invalid_prior_signature)',
            bound(a, b, p, p + 10, ts, ack_ts=ts - 1000), 400, 'invalid_prior_signature', lambda: edge(a, b), p,
            word='basis/prior-ack/1 of the edge\'s current total and timestamp')
    refused('a prior acknowledgment of the stored total at another prior timestamp is refused (invalid_prior_signature)',
            bound(a, b, p, p + 10, clk.at(997), prior_ts=pt - 1), 400, 'invalid_prior_signature', lambda: edge(a, b), p)
    refused('...and with that prior_timestamp sent (409 stale_prior)',
            bound(a, b, p, p + 10, clk.at(997), prior_ts=pt - 1, send_stamp=True), 409, 'stale_prior',
            lambda: edge(a, b), p, word='prior_total or prior_timestamp')
    ts = clk.at(997)
    refused('a bound notes version 2 acknowledgment (the note message at the stored total) is refused '
            '(invalid_prior_signature)', note(a, b, p + 10, ts, prior=a.sign(a, b, p, ts), prior_total=p), 400,
            'invalid_prior_signature', lambda: edge(a, b), p)
    refused('a bound note that does not raise the total is refused (not_an_increase)',
            bound(a, b, p, p, clk.at(997)), 400, 'not_an_increase', lambda: edge(a, b), p)
    ts = clk.at(997)
    ack = a.ack(a, b, p, pt, ts)
    refused('the prior acknowledgment itself, submitted as a note signature, is refused (invalid_signature: a '
            'basis/prior-ack/1 message is no note message)', note(a, b, p, ts, signature=ack), 400, 'invalid_signature',
            lambda: edge(a, b), p)
    refused('...and with itself as the prior (invalid_signature)', note(a, b, p, ts, signature=ack, prior=ack),
            400, 'invalid_signature', lambda: edge(a, b), p)
    ts = clk.at(997)
    s, r = bound(a, b, p, p + 30, ts, send_stamp=True)
    n = get_note(a, b) or {}
    check(f'a bound note {p} -> {p + 30} with the issuer\'s prior acknowledgment of ({p}, {pt}) is accepted '
          '(prior_total and prior_timestamp sent)',
          s == 201 and n.get('amount_collected') == p + 30 and n.get('timestamp') == ts, (s, r, n))
    check('...and the tracker stores the note signature (over the new total), not the acknowledgment',
          verifies(n.get('signature', ''), a, a, b, p + 30, ts), n)
    refused('a first bound note on an absent edge acknowledging another prior timestamp than 0 is refused '
            '(invalid_prior_signature)', bound(a, c, 0, 25, clk.at(997), prior_ts=1), 400, 'invalid_prior_signature',
            lambda: edge(a, c), None)
    s, r = bound(a, c, 0, 25, clk.at(997), send_stamp=True)
    check('a first bound note on an absent edge acknowledges (0, 0) (A1->C1 25)', s == 201 and edge(a, c) == 25, (s, r))
    s, r = note(a, b, p + 40, clk.at(ORD))
    check('a bound note does not make its edge bound-only: an ordinary note follows', s == 201
          and edge(a, b) == p + 40, (s, r))
    # Since bound notes version 2 (tracker v3.1): a bound note older than one hour is refused, like a novation.
    refused('a first bound note older than one hour is refused (novation_expired)',
            bound(a, e, 0, 5, clk.expired(997)), 400, 'novation_expired', lambda: edge(a, e), None)
    s, r = note(a, f, 10, clk.expired(ORD) - 60000)  # ordinary notes have no maximum age
    check('an ordinary note 63 minutes old is accepted (A1->F1 10): ordinary notes have no maximum age',
          s == 201 and edge(a, f) == 10, (s, r))
    refused('a bound note older than one hour on that edge is refused (novation_expired), even with the issuer\'s '
            'acknowledgment of the stored total', bound(a, f, 10, 15, clk.expired(997)), 400, 'novation_expired',
            lambda: edge(a, f), 10)
    s, r = bound(a, f, 10, 15, clk.at(997))
    check('a fresh bound note on the same edge is accepted (10 -> 15)', s == 201 and edge(a, f) == 15, (s, r))


def transfers(clk):
    a, b, c, z, d = Key('A'), Key('B'), Key('C'), Key('Z'), Key('D')
    note(a, b, 100, clk.at(ORD))
    note(a, c, 20, clk.at(ORD))
    ab_ac = lambda: edges((a, b), (a, c))
    check('setup: A owes B 100 and C 20', ab_ac() == (100, 20), ab_ac())
    t = clk.at(999)
    honest = transfer_body(a, b, c, 100, 20, 30, t)
    for ms in (998, 997, ORD):
        refused(f'a transfer at a timestamp ending in {ms} ms is refused (invalid_transfer)',
                transfer(transfer_body(a, b, c, 100, 20, 30, clk.at(ms))), 400, 'invalid_transfer', ab_ac, (100, 20))
    pb, pc = stamp(a, b), stamp(a, c)
    five = {k: v for k, v in honest.items() if k not in ('from_recipient_prior_signature',
                                                          'to_recipient_prior_signature',
                                                          'from_prior_total', 'to_prior_total',
                                                          'from_prior_timestamp', 'to_prior_timestamp')}
    s, r = transfer(five)
    check('a five-signature (version 2) transfer is refused before any check (422)', s == 422, (s, r))
    s, r = transfer(dict(honest, memo='unknown field'))
    check('a transfer with an unknown field is refused (422)', s == 422 and ab_ac() == (100, 20), (s, r))
    refused('B\'s prior acknowledgment signed by another key is refused (invalid_signature)',
            transfer(dict(honest, from_recipient_prior_signature=z.ack(a, b, 100, pb, t))), 400, 'invalid_signature',
            ab_ac, (100, 20))
    refused('B\'s prior acknowledgment over another total is refused (invalid_signature)',
            transfer(dict(honest, from_recipient_prior_signature=b.ack(a, b, 99, pb, t), from_prior_total=None)),
            400, 'invalid_signature', ab_ac, (100, 20))
    refused('B\'s prior acknowledgment of the stored total at another prior timestamp is refused (invalid_signature)',
            transfer(dict(honest, from_recipient_prior_signature=b.ack(a, b, 100, pb - 1, t),
                          from_prior_timestamp=None)), 400, 'invalid_signature', ab_ac, (100, 20))
    refused('B\'s version-3 acknowledgment (the note message M(A,B,X,T)) is refused (invalid_signature)',
            transfer(dict(honest, from_recipient_prior_signature=b.sign(a, b, 100, t))), 400, 'invalid_signature',
            ab_ac, (100, 20))
    refused('C\'s version-3 acknowledgment (the note message M(A,C,Y,T)) is refused (invalid_signature)',
            transfer(dict(honest, to_recipient_prior_signature=c.sign(a, c, 20, t))), 400, 'invalid_signature',
            ab_ac, (100, 20))
    refused('C\'s prior acknowledgment signed by the issuer is refused (invalid_signature)',
            transfer(dict(honest, to_recipient_prior_signature=a.ack(a, c, 20, pc, t))), 400, 'invalid_signature',
            ab_ac, (100, 20))
    refused('a transfer without C\'s acceptance (signed by B) is refused (invalid_signature)',
            transfer(dict(honest, to_recipient_signature=b.sign(a, c, 50, t))), 400, 'invalid_signature',
            ab_ac, (100, 20))
    refused('a stale from_prior_total is refused (409 stale_prior)', transfer(dict(honest, from_prior_total=99)),
            409, 'stale_prior', ab_ac, (100, 20))
    refused('a stale to_prior_total is refused (409 stale_prior)', transfer(dict(honest, to_prior_total=21)),
            409, 'stale_prior', ab_ac, (100, 20))
    refused('a stale from_prior_timestamp is refused (409 stale_prior)',
            transfer(dict(honest, from_prior_timestamp=pb - 1)), 409, 'stale_prior', ab_ac, (100, 20),
            word='from_prior_timestamp')
    refused('a stale to_prior_timestamp (0, the absent state, for an existing edge) is refused (409 stale_prior)',
            transfer(dict(honest, to_prior_timestamp=0)), 409, 'stale_prior', ab_ac, (100, 20))
    puppet = transfer_body(a, b, z, 100, 0, 30, t)
    forged = dict(puppet, from_recipient_signature=honest['from_recipient_signature'],
                  from_recipient_to_signature=honest['from_recipient_to_signature'],
                  from_recipient_prior_signature=honest['from_recipient_prior_signature'])
    refused('B\'s consent cannot be redirected to a puppet creditor (invalid_signature)', transfer(forged), 400,
            'invalid_signature', ab_ac, (100, 20))
    refused('transferring more than A owes B is refused (invalid_transfer)',
            transfer(transfer_body(a, b, c, 100, 20, 101, t)), 400, 'invalid_transfer', ab_ac, (100, 20))
    # The structural refusals (design §3.3 checks 1, 2 and 7).
    lone = Key('B-absent')
    refused('a transfer from an absent edge (A never owed B-absent) is refused (404 not_found)',
            transfer(transfer_body(a, lone, c, 0, 20, 10, t)), 404, 'not_found', ab_ac, (100, 20))
    refused('a transfer of amount 0 is refused (invalid_transfer)',
            transfer(transfer_body(a, b, c, 100, 20, 0, t)), 400, 'invalid_transfer', ab_ac, (100, 20))
    refused('a transfer whose old and new creditor are the same (B == C) is refused (invalid_transfer)',
            transfer(transfer_body(a, b, b, 100, 100, 30, t)), 400, 'invalid_transfer', ab_ac, (100, 20))
    refused('a transfer whose issuer is the old creditor (A == B) is refused (invalid_transfer)',
            transfer(transfer_body(a, a, c, 100, 20, 30, t)), 400, 'invalid_transfer', ab_ac, (100, 20))
    refused('a transfer whose issuer is the new creditor (A == C) is refused (invalid_transfer)',
            transfer(transfer_body(a, b, a, 100, 20, 30, t)), 400, 'invalid_transfer', ab_ac, (100, 20))
    # Every one of the seven signature slots tampered on its own, the other six honest: one bit flipped, and a
    # signature by the slot's own signer over another total.
    # The two prior slots are over PA(A,R,total,stored timestamp,T), the five others over M(A,R,total,T).
    slot_message = {'issuer_from': (a, a, b, 70, None), 'issuer_to': (a, a, c, 50, None),
                    'from_recipient_prior': (b, a, b, 100, pb), 'from_recipient': (b, a, b, 70, None),
                    'from_recipient_to': (b, a, c, 50, None), 'to_recipient_prior': (c, a, c, 20, pc),
                    'to_recipient': (c, a, c, 50, None)}
    for slot in TRANSFER_SLOTS:
        field = slot + '_signature'
        signer, issuer_, recipient_, total_, prior_ts = slot_message[slot]
        if prior_ts is None:
            check(f'(the honest {slot} signature is {signer.name}\'s over M({issuer_.name}->{recipient_.name}, {total_}))',
                  verifies(honest[field], signer, issuer_, recipient_, total_, t))
        else:
            check(f'(the honest {slot} signature is {signer.name}\'s over PA({issuer_.name}->{recipient_.name}, '
                  f'{total_}, {prior_ts}))', verifies_ack(honest[field], signer, issuer_, recipient_, total_, prior_ts, t))
        raw = bytes.fromhex(honest[field])
        flipped = (raw[:-1] + bytes([raw[-1] ^ 1])).hex()
        refused(f'the {slot} signature with one bit flipped is refused (invalid_signature)',
                transfer(dict(honest, **{field: flipped})), 400, 'invalid_signature', ab_ac, (100, 20))
        if prior_ts is None:
            other = signer.sign(issuer_, recipient_, total_ + 1, t)
        else:
            other = signer.ack(issuer_, recipient_, total_ + 1, prior_ts, t)
        refused(f'the {slot} signature by {signer.name} over another total ({total_ + 1}) is refused '
                f'(invalid_signature)', transfer(dict(honest, **{field: other})), 400, 'invalid_signature', ab_ac,
                (100, 20))
    refused('a transfer older than one hour is refused (novation_expired)',
            transfer(transfer_body(a, b, c, 100, 20, 30, clk.expired(999))), 400, 'novation_expired', ab_ac, (100, 20))
    refused('a transfer in the future is refused (future_timestamp)',
            transfer(transfer_body(a, b, c, 100, 20, 30, clk.future(999))), 400, 'future_timestamp', ab_ac, (100, 20))
    refused('the issuer\'s raised-edge signature cannot be cashed on POST /notes (reserved_timestamp)',
            note(a, c, 50, t, signature=honest['issuer_to_signature']), 400, 'reserved_timestamp', ab_ac, (100, 20))
    s, r = note(a, b, 70, t, signature=honest['issuer_from_signature'])
    check('the issuer\'s lowered-edge signature is refused by POST /notes', s == 400 and ab_ac() == (100, 20), (s, r))
    s, r = transfer(honest)
    want = {'transferred': True, 'denomination': DENOM, 'from_new_total': 70, 'to_new_total': 50, 'timestamp': t,
            'from_prior_total': 100, 'to_prior_total': 20}
    check('the honest seven-signature transfer of 30 from B to C applies', s == 200 and isinstance(r, dict)
          and r.get('data') == want, (s, r))
    nb, nc = get_note(a, b) or {}, get_note(a, c) or {}
    check('edges read A->B 70 and A->C 50, both at the transfer timestamp',
          (nb.get('amount_collected'), nc.get('amount_collected'), nb.get('timestamp'), nc.get('timestamp'))
          == (70, 50, t, t), (nb, nc))
    check('...storing the issuer\'s two signatures', (nb.get('signature'), nc.get('signature'))
          == (honest['issuer_from_signature'], honest['issuer_to_signature']), (nb, nc))
    refused('replaying the transfer is refused (409 stale_prior)', transfer(honest), 409, 'stale_prior', ab_ac,
            (70, 50))
    refused('...also without the diagnostic totals and timestamps (past_timestamp)',
            transfer(dict(honest, from_prior_total=None, to_prior_total=None, from_prior_timestamp=None,
                          to_prior_timestamp=None)), 400, 'past_timestamp', ab_ac, (70, 50))
    refused('A->B is bound-only now: an ordinary note is refused (bound_note_required)',
            note(a, b, 80, clk.at(ORD)), 400, 'bound_note_required', ab_ac, (70, 50))
    refused('A->C is bound-only now: an ordinary note is refused (bound_note_required)',
            note(a, c, 60, clk.at(ORD)), 400, 'bound_note_required', ab_ac, (70, 50))
    s, r = bound(a, b, 70, 80, clk.at(997))
    check('a bound note on the bound-only edge A->B is accepted (70 -> 80)', s == 201 and ab_ac() == (80, 50), (s, r))
    t2 = clk.at(999)
    refused('a transfer to an absent edge whose new creditor acknowledges another prior timestamp than 0 is refused '
            '(invalid_signature)', transfer(transfer_body(a, c, d, 50, 0, 20, t2, totals=False, py=1)), 400,
            'invalid_signature', lambda: edges((a, c), (a, d)), (50, None))
    s, r = transfer(transfer_body(a, c, d, 50, 0, 20, t2))
    check('a transfer to an absent edge (C pays D 20; D acknowledges (0, 0)) creates it',
          s == 200 and isinstance(r, dict) and (r.get('data') or {}).get('to_prior_total') == 0
          and edges((a, c), (a, d)) == (30, 20), (s, r, edges((a, c), (a, d))))
    return (a, b, c, t)


def amplification(clk):
    """F-A: B signs a transfer of 30; then A->B rises by 10 and A->C falls by 10. Under version 2's five signatures
    the request with amount 40 verifies (B would lose 40); version 3's prior acknowledgments refuse it."""
    a, b, c = Key('A2'), Key('B2'), Key('C2')
    note(a, b, 100, clk.at(ORD))
    note(a, c, 20, clk.at(ORD))
    note(c, a, 10, clk.at(ORD))
    t_raise, t_set, t = clk.at(ORD), clk.at(998), clk.at(999)
    signed = transfer_body(a, b, c, 100, 20, 30, t, totals=False)
    s1, _ = note(a, b, 110, t_raise)
    s2, r2 = setoff(t_set, [sedge(a, c, 20, 10, t_set), sedge(c, a, 10, 10, t_set)])
    check('F-A setup: after signing, A->B rises to 110 and a set-off lowers A->C to 10',
          s1 == 201 and s2 == 200 and edges((a, b), (a, c)) == (110, 10), (s1, s2, r2))
    amplified = dict(signed, amount=40)
    five_verify = all([verifies(signed['issuer_from_signature'], a, a, b, 110 - 40, t),
                       verifies(signed['from_recipient_signature'], b, a, b, 110 - 40, t),
                       verifies(signed['from_recipient_to_signature'], b, a, c, 10 + 40, t),
                       verifies(signed['issuer_to_signature'], a, a, c, 10 + 40, t),
                       verifies(signed['to_recipient_signature'], c, a, c, 10 + 40, t)])
    check('F-A: the five version-2 signatures would verify for amount 40 (the attack is real)', five_verify)
    refused('F-A: the amplified transfer (amount 40) is refused by B\'s prior acknowledgment (invalid_signature)',
            transfer(amplified), 400, 'invalid_signature', lambda: edges((a, b), (a, c)), (110, 10))
    refused('F-A: the signed amount (30) no longer applies either (invalid_signature)', transfer(signed), 400,
            'invalid_signature', lambda: edges((a, b), (a, c)), (110, 10))


def colluding_payer(clk):
    """C agrees to receive 30 (20 -> 50). A hidden note raises A->C to 40 and B signs a decrease of only 10; the
    to-edge still ends at 50, so C's acceptance verifies. C's prior acknowledgment of 20 refuses it."""
    a, b, c = Key('A3'), Key('B3'), Key('C3')
    note(a, b, 100, clk.at(ORD))
    note(a, c, 20, clk.at(ORD))
    t_hidden, t = clk.at(ORD), clk.at(999)
    c_prior, c_accept = c.ack(a, c, 20, stamp(a, c), t), c.sign(a, c, 50, t)
    s, _ = note(a, c, 40, t_hidden)
    check('colluding payer setup: a hidden note raises A3->C3 to 40', s == 201 and edge(a, c) == 40, s)
    body = dict(transfer_body(a, b, c, 100, 40, 10, t, totals=False), to_recipient_prior_signature=c_prior,
                to_recipient_signature=c_accept)
    refused('the underpaying transfer is refused by C\'s prior acknowledgment (invalid_signature)', transfer(body),
            400, 'invalid_signature', lambda: edges((a, b), (a, c)), (100, 40))


def two_attempts(clk):
    """Two attempts of one payment with the same priors at T1 < T2: whichever applies first kills the other."""
    for first in ('T1', 'T2'):
        a, b, c = Key('A4'), Key('B4'), Key('C4')
        note(a, b, 100, clk.at(ORD))
        t1, t2 = clk.at(999), clk.at(999)
        bodies = {'T1': transfer_body(a, b, c, 100, 0, 30, t1, totals=False),
                  'T2': transfer_body(a, b, c, 100, 0, 30, t2, totals=False)}
        second = 'T2' if first == 'T1' else 'T1'
        s1, r1 = transfer(bodies[first])
        s2, r2 = transfer(bodies[second])
        want = 'invalid_signature' if first == 'T1' else 'past_timestamp'
        check(f'two attempts of one payment: {first} applies, then {second} is refused ({want})',
              s1 == 200 and s2 == 400 and code(r2) == want and edges((a, b), (a, c)) == (70, 30),
              (s1, r1, s2, r2, edges((a, b), (a, c))))


def retries_on_one_prior(clk):
    """Audit VS-1 (spec 18.6) and readiness R-17, over HTTP: a retry built on the same prior state as an attempt that
    applied must stay dead after the edges return to the acknowledged totals (version 3 / bound notes version 2 applied
    it: they acknowledged the totals alone)."""
    a, b, c, d = Key('A5'), Key('B5'), Key('C5'), Key('D5')
    note(a, b, 100, clk.at(ORD))
    note(a, c, 10, clk.at(ORD))
    t1 = clk.at(999)
    attempt1 = transfer_body(a, b, c, 100, 10, 30, t1, totals=False)
    tb, tc = clk.at(997), clk.at(999)
    t2 = clk.at(999)
    attempt2 = transfer_body(a, b, c, 100, 10, 30, t2, totals=False)  # the retry, signed on the same states
    s, r = transfer(attempt1)
    check('VS-1: attempt 1 (B pays C 30) applies', s == 200 and edges((a, b), (a, c)) == (70, 40), (s, r))
    s1, r1 = bound(a, b, 70, 100, tb)
    s2, r2 = transfer(transfer_body(a, c, d, 40, 0, 30, tc))
    check('VS-1: between T1 and T2, A raises A->B back to 100 (a bound note) and C pays D 30 (A->C back to 10)',
          s1 == 201 and s2 == 200 and edges((a, b), (a, c)) == (100, 10), (s1, r1, s2, r2))
    refused('VS-1: the retry built on the same prior state is refused although both totals are back (invalid_signature)',
            transfer(attempt2), 400, 'invalid_signature', lambda: edges((a, b), (a, c), (a, d)), (100, 10, 30))
    s, r = transfer(transfer_body(a, b, c, 100, 10, 30, t2))
    check('VS-1 control: a new attempt acknowledging the current states applies at the same T2',
          s == 200 and edges((a, b), (a, c)) == (70, 40), (s, r))
    # R-17: two bound notes on the same prior; the first applies, a transfer lowers the edge back, the second is dead.
    i, j, k = Key('I6'), Key('J6'), Key('K6')
    note(i, j, 100, clk.at(ORD))
    p = stamp(i, j)
    ts1, tx, ts2 = clk.at(997), clk.at(999), clk.at(997)
    retry = i.ack(i, j, 100, p, ts2)  # signed on the same state as the first
    s, r = bound(i, j, 100, 130, ts1)
    check('R-17: the first bound note (I->J 100 -> 130) applies', s == 201 and edge(i, j) == 130, (s, r))
    s, r = transfer(transfer_body(i, j, k, 130, 0, 30, tx))
    check('R-17: a transfer lowers I->J back to 100 (J pays K 30)', s == 200 and edge(i, j) == 100, (s, r))
    refused('R-17: the second bound note on the same prior is refused although the total is back '
            '(invalid_prior_signature)', note(i, j, 130, ts2, prior=retry), 400, 'invalid_prior_signature',
            lambda: edge(i, j), 100)
    s, r = bound(i, j, 100, 130, ts2)
    check('R-17 control: a bound note acknowledging the current state applies', s == 201 and edge(i, j) == 130, (s, r))


def setoffs(clk):
    p, q, r_ = Key('P'), Key('Q'), Key('R')
    note(p, q, 50, clk.at(ORD))
    note(q, r_, 40, clk.at(ORD))
    note(r_, p, 30, clk.at(ORD))
    cycle = lambda: edges((p, q), (q, r_), (r_, p))
    before = (50, 40, 30)
    check('setup: the cycle P->Q 50, Q->R 40, R->P 30', cycle() == before, cycle())
    for ms in (999, 997, ORD):
        ts = clk.at(ms)
        refused(f'a set-off at a timestamp ending in {ms} ms is refused (invalid_setoff)',
                setoff(ts, [sedge(p, q, 50, 30, ts), sedge(q, r_, 40, 30, ts), sedge(r_, p, 30, 30, ts)]),
                400, 'invalid_setoff', cycle, before)
    ts_a = clk.at(998)
    full = [sedge(p, q, 50, 30, ts_a), sedge(q, r_, 40, 30, ts_a), sedge(r_, p, 30, 30, ts_a)]
    refused('a subset of the cycle\'s signatures (two edges) is refused: it does not balance (invalid_setoff)',
            setoff(ts_a, full[:2]), 400, 'invalid_setoff', cycle, before)
    refused('a set-off that is not net-neutral for Q is refused (invalid_setoff)',
            setoff(ts_a, [full[0], sedge(q, r_, 40, 20, ts_a), full[2]]), 400, 'invalid_setoff', cycle, before)
    # The malformed set-offs (design §3.4, kept from a00233d).
    refused('a set-off with one edge is refused (invalid_setoff)', setoff(ts_a, full[:1]), 400, 'invalid_setoff',
            cycle, before, word='at least two edges')
    refused('a set-off with 65 edges is refused (invalid_setoff)', setoff(ts_a, [full[0]] * 65), 400,
            'invalid_setoff', cycle, before, word='at most 64 edges')
    halves = [sedge(p, q, 50, 10, ts_a), sedge(q, r_, 40, 20, ts_a), sedge(r_, p, 30, 20, ts_a)]
    refused('a set-off naming the pair P->Q twice at one timestamp is refused (invalid_setoff)',
            setoff(ts_a, [halves[0], halves[0]] + halves[1:]), 400, 'invalid_setoff', cycle, before,
            word='more than once')
    ts_d = clk.at(998)
    refused('the pair P->Q twice at two per-edge timestamps, each copy validly signed and the request balanced '
            'otherwise, is refused (invalid_setoff)', setoff(ts_a, [halves[0], sedge(p, q, 50, 10, ts_d, own=True)]
                                                                + halves[1:]), 400, 'invalid_setoff', cycle, before,
            word='more than once')
    refused('a set-off with a self-edge is refused (invalid_setoff)',
            setoff(ts_a, [sedge(p, p, 10, 5, ts_a), sedge(q, r_, 40, 5, ts_a)]), 400, 'invalid_setoff', cycle, before,
            word='must differ')
    refused('a set-off with a zero decrease is refused (invalid_setoff)',
            setoff(ts_a, [sedge(p, q, 50, 0, ts_a), sedge(q, r_, 40, 0, ts_a), sedge(r_, p, 30, 0, ts_a)]), 400,
            'invalid_setoff', cycle, before, word='must be positive')
    s, r = setoff(ts_a, full, memo='unknown field')
    check('a set-off with an unknown top-level field is refused (422)', s == 422 and cycle() == before, (s, r))
    s, r = setoff(ts_a, [dict(full[0], memo='unknown field')] + full[1:])
    check('a set-off edge with an unknown field is refused (422)', s == 422 and cycle() == before, (s, r))
    old = clk.expired(998)
    refused('a set-off edge older than one hour is refused (novation_expired)',
            setoff(ts_a, full[:2] + [sedge(r_, p, 30, 30, old, own=True)]), 400, 'novation_expired', cycle, before)
    fut = clk.future(998)
    refused('a set-off edge in the future is refused (future_timestamp)',
            setoff(ts_a, full[:2] + [sedge(r_, p, 30, 30, fut, own=True)]), 400, 'future_timestamp', cycle, before)
    refused('a set-off edge signed by a stranger is refused (invalid_signature)',
            setoff(ts_a, full[:2] + [dict(full[2], recipient_signature=q.sign(r_, p, 0, ts_a))]), 400,
            'invalid_signature', cycle, before)
    ts_b = clk.at(998)
    moved = sedge(r_, p, 30, 30, ts_b, own=True)  # R->P re-signed on its own, at a newer timestamp
    s, r = setoff(ts_a, full[:2] + [moved])
    data = r.get('data') if isinstance(r, dict) else None
    got = [(e.get('new_total'), e.get('timestamp')) for e in (data or {}).get('edges', [])]
    check('the cycle clears by 30 with per-edge timestamps (R->P re-signed at a newer one)',
          s == 200 and isinstance(data, dict) and data.get('total_cleared') == 90
          and got == [(20, ts_a), (10, ts_a), (0, ts_b)], (s, r))
    stored = [((get_note(i, j) or {}).get('amount_collected'), (get_note(i, j) or {}).get('timestamp'))
              for i, j in ((p, q), (q, r_), (r_, p))]
    check('edges read P->Q 20, Q->R 10, R->P 0, each at its own timestamp',
          stored == [(20, ts_a), (10, ts_a), (0, ts_b)], stored)
    refused('replaying the set-off is refused (invalid_setoff: it would go below zero)',
            setoff(ts_a, full[:2] + [moved]), 400, 'invalid_setoff', cycle, (20, 10, 0))
    for (i, j, total) in ((p, q, 25), (q, r_, 15), (r_, p, 5)):
        refused(f'{i.name}->{j.name} is bound-only after the set-off: an ordinary note is refused (bound_note_required)',
                note(i, j, total, clk.at(ORD)), 400, 'bound_note_required', cycle, (20, 10, 0))
    s, r = bound(p, q, 20, 25, clk.at(997))
    check('a bound note on the bound-only edge P->Q is accepted (20 -> 25)', s == 201 and cycle() == (25, 10, 0),
          (s, r))
    return p, q, r_, ts_a, ts_b


def events(tr, so):
    a, b, c, t = tr
    p, q, r_, ts_a, ts_b = so
    s, r = call('GET', '/events/paginated?page=0&page_size=100000')
    evs = r.get('data') if isinstance(r, dict) else None
    seen = set()
    for e in evs or []:
        if isinstance(e, dict) and (e.get('event_type') or {}).get('type') == 'NoteUpdated':
            seen.add((e.get('issuer_pubkey'), e.get('recipient_pubkey'), e.get('amount'), e.get('timestamp')))
    want = {(a.hex, b.hex, 70, t), (a.hex, c.hex, 50, t), (p.hex, q.hex, 20, ts_a), (q.hex, r_.hex, 10, ts_a),
            (r_.hex, p.hex, 0, ts_b)}
    check('the event log records every novated edge (NoteUpdated, new total, timestamp)',
          s == 200 and want <= seen, (s, sorted(want - seen)))


def run_checks(port, nft_hex, token):
    global PORT, NFT, DENOM
    PORT, NFT, DENOM = int(port), bytes.fromhex(nft_hex), 'token:' + token
    clk = Clock(int(time.time() * 1000))
    check('the driver\'s prior-acknowledgment message reproduces the shared fixed vector (105 bytes, design section 7)',
          pa.vector_ok())
    digest0 = capabilities_and_state()
    a, b = residues(clk)
    bound_notes(clk, a, b)
    tr = transfers(clk)
    amplification(clk)
    colluding_payer(clk)
    two_attempts(clk)
    retries_on_one_prior(clk)
    so = setoffs(clk)
    events(tr, so)
    s, r = call('GET', '/capabilities')
    d = r.get('data') if isinstance(r, dict) else {}
    check('afterwards: still no on-chain edges and novations still enabled',
          s == 200 and d.get('onchain_edges') == 0 and d.get('novations_disabled_reason') is None, (s, r))
    s, r = call('GET', '/tracker/state')
    digest1 = ((r.get('data') if isinstance(r, dict) else None) or {}).get('local_digest')
    check('the state digest moved', s == 200 and isinstance(digest1, str) and digest1 != digest0, (digest0, digest1))


def startup_refusals(binary, run, port, token, seed_tool):
    """design §3.7: with pure_credit = true the binary refuses to start on a store with an on-chain total. Each store is
    seeded by `seed_tool` in its own folder under the run folder; the port must be free (nothing else may answer)."""
    print(f'INFO startup refusals with seed tool {seed_tool}')
    for kind in ('committed', 'pending'):
        folder = os.path.join(run, f'onchain-{kind}')
        tk.write_config(folder, 'scanner', port, token)  # [server] pure_credit = true
        p = subprocess.run([seed_tool, os.path.join(folder, 'data'), kind], stdin=subprocess.DEVNULL,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
        out = p.stdout.decode(errors='replace').strip()
        check(f'the seed tool writes a store with a {kind} on-chain total ({out[:90]})', p.returncode == 0, out)
        if p.returncode != 0:
            continue
        if tk.port_open(port):
            raise RuntimeError(f'something already listens on 127.0.0.1:{port}')
        try:
            r = subprocess.run([binary], cwd=folder, env={'HOME': folder, 'PATH': '/usr/bin:/bin', 'RUST_LOG': 'info'},
                               stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
            rc, err, log = r.returncode, r.stderr.decode(errors='replace'), r.stdout.decode(errors='replace')
        except subprocess.TimeoutExpired:  # subprocess.run kills the child
            rc, err, log = None, '', 'still running after 30 s'
        with open(os.path.join(folder, 'server.log'), 'w') as f:
            f.write(log + '\n===== stderr\n' + err)
        check(f'pure_credit = true on a store with a {kind} on-chain total: the binary exits 1 and stderr starts with '
              f'{REFUSAL_PREFIX!r}', rc == 1 and err.startswith(REFUSAL_PREFIX), (rc, err[:300], log[-300:]))
        check('...naming the stored on-chain total, and it served nothing',
              '1 stored confirmation record(s) carry a committed or pending on-chain total' in err
              and not tk.port_open(port), err[:300])


def default_seed_tool(binary):
    path = os.path.join(os.path.dirname(os.path.abspath(binary)), 'examples', 'seed_onchain_confirmation')
    return path if os.access(path, os.X_OK) else None


def summary():
    print(f'{PASSED[0]} passed, {len(FAILS)} failed, {len(SKIPPED)} skipped')
    print(f'{len(FAILS)} failed' if FAILS else 'all checks passed')
    return 1 if FAILS else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--bin', help='start this v3.2 basis_server in a scratch run folder (else: PORT, NFT, TOKEN)')
    ap.add_argument('--port', type=int, default=3161)
    ap.add_argument('--workdir', default='/home/valun')
    ap.add_argument('--keep', action='store_true', help='keep the scratch run folder')
    ap.add_argument('--seed-tool', default=os.environ.get('SEED_TOOL'),
                    help='the basis_store example seed_onchain_confirmation, for the startup refusals')
    a = ap.parse_args()
    if not a.bin:
        if not all(os.environ.get(k) for k in ('PORT', 'NFT', 'TOKEN')):
            ap.error('give --bin, or PORT, NFT and TOKEN of a running pure-credit v3.2 tracker')
        run_checks(int(os.environ['PORT']), os.environ['NFT'], os.environ['TOKEN'])
        skip('the pure_credit startup refusals', 'they start the binary themselves: give --bin')
        return summary()
    with open(a.bin, 'rb') as f:
        print(f'INFO binary {a.bin} sha256 {hashlib.sha256(f.read()).hexdigest()}')
    seed_tool = a.seed_tool or default_seed_tool(a.bin)
    stamp = time.strftime('%Y%m%dT%H%M%SZ', time.gmtime())
    run = os.path.join(os.path.abspath(a.workdir), f'basis-v3-e2e-{stamp}-{os.getpid()}')
    os.makedirs(run)  # a new folder: never one another process uses
    ok, tr = False, None
    try:
        token = hashlib.sha256(b'valun-pilot-credit/1').hexdigest()  # Valun's pilot credit unit (PILOT_TOKEN_ID)
        nft = tk.write_config(run, 'scanner', a.port, token)
        print(f'INFO run folder {run}, port {a.port}, tracker NFT {nft}, layout scanner, pure_credit = true')
        tr = tk.Tracker(a.bin, run, a.port)
        run_checks(a.port, nft, token)
        code_ = tr.stop()
        tr = None
        print(f'INFO tracker stopped (exit status {code_})')
        if seed_tool:
            startup_refusals(a.bin, run, a.port, token, seed_tool)
        else:
            skip('the pure_credit startup refusals', 'no seed tool: give --seed-tool or SEED_TOOL')
        ok = True
    finally:
        if tr is not None:
            try:
                print(f'INFO tracker stopped (exit status {tr.stop()})')
            except Exception as e:  # keep the folder: the process may still use it
                ok = False
                print(f'INFO could not stop the tracker: {e}')
        if FAILS or not ok:
            print('INFO last lines of the tracker log:\n' + tk._tail(os.path.join(run, 'server.log'), 40))
        if a.keep or FAILS or not ok:
            print(f'INFO kept {run}' + ('' if ok else ' (the run did not finish)'), flush=True)
        else:
            shutil.rmtree(run)
            print(f'INFO removed {run}')
    return summary()


if __name__ == '__main__':
    sys.exit(main())

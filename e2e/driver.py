"""HTTP end-to-end checks of tracker v3 ("valun-circulating-credit/3") on a pure-credit basis_server.

Covers GET /capabilities and GET /tracker/state (data.local_digest); the timestamp residues (995-999 reserved on
POST /notes, 000-994 ordinary); bound notes at 997 with the issuer's prior acknowledgment; debt transfers at 999 with
seven signatures, two of them the creditors' prior acknowledgments; set-offs at 998 with per-edge timestamps; the
one-hour maximum age; bound-only edges; the error codes; and two attacks that version 3 refuses: the F-A
amplification (the edges move between signing and submission) and the colluding-payer underpayment (a hidden note
raises the new creditor's edge). Every refusal is also checked to change nothing.

Run it one of two ways; it prints one line per check, then 'all checks passed' or 'N failed', and exits 0 or 1:
  PORT=3161 NFT=<64 hex> TOKEN=<64 hex> python3 driver.py
      against a running pure-credit v3 tracker that serves token TOKEN (its notes use denomination token:TOKEN);
  python3 driver.py --bin <v3 basis_server> [--port 3161] [--workdir /home/valun] [--keep]
      writes an [ergo.scanner] config with `pure_credit = true` in a new scratch run folder under --workdir,
      starts the tracker there, runs the checks, stops it and removes the folder (kept with --keep or when a
      check fails).
EXPECT_COMMIT=<sha> additionally requires GET /capabilities to report that build commit.
All keys are throwaway keys generated for the run.
"""
import argparse
import hashlib
import os
import re
import shutil
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import basis as vb  # Valun's Basis signer (checked against Basis's own test vectors)
import tracker as tk

FAILS = []
PASSED = [0]
PORT = NFT = DENOM = None
ORD = 500  # the millisecond part of the driver's ordinary notes

TRANSFER_SLOTS = ['issuer_from', 'issuer_to', 'from_recipient_prior', 'from_recipient', 'from_recipient_to',
                  'to_recipient_prior', 'to_recipient']


def check(name, cond, detail=''):
    print(('PASS ' if cond else 'FAIL ') + name + ('' if cond else f'  -> {str(detail)[:500]}'), flush=True)
    if cond:
        PASSED[0] += 1
    else:
        FAILS.append(name)


def call(method, path, body=None, raw=None):
    return tk.call(PORT, method, path, body, raw)


def code(r):
    return r.get('code') if isinstance(r, dict) else None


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
        """A timestamp two minutes past the one-hour maximum novation age."""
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


def verifies(sig_hex, signer, issuer, recipient, total, ts):
    return vb.verify(bytes.fromhex(sig_hex), vb.note_message(issuer.pk, recipient.pk, total, ts, NFT, DENOM), signer.pk)


def note(issuer, recipient, total, ts, signature=None, prior=None, prior_total=None):
    body = {'issuer_pubkey': issuer.hex, 'recipient_pubkey': recipient.hex, 'amount': total, 'timestamp': ts,
            'signature': signature or issuer.sign(issuer, recipient, total, ts), 'tracker_nft_id': NFT.hex(),
            'denomination': DENOM}
    if prior is not None:
        body['prior_signature'] = prior
    if prior_total is not None:
        body['prior_total'] = prior_total
    return call('POST', '/notes', body)


def bound(issuer, recipient, prior_value, total, ts, prior_signer=None, prior_ts=None, send_total=True):
    """A bound note (ts ending in 997): `prior_signer` (default the issuer) acknowledges `prior_value` at `prior_ts`."""
    prior = (prior_signer or issuer).sign(issuer, recipient, prior_value, ts if prior_ts is None else prior_ts)
    return note(issuer, recipient, total, ts, prior=prior, prior_total=prior_value if send_total else None)


def get_note(issuer, recipient):
    s, r = call('GET', f'/notes/issuer/{issuer.hex}/recipient/{recipient.hex}?denomination={DENOM}')
    if s != 200 or not isinstance(r, dict):
        return None
    return r.get('data')


def edge(issuer, recipient):
    n = get_note(issuer, recipient)
    return n.get('amount_collected') if isinstance(n, dict) else None


def edges(*pairs):
    return tuple(edge(i, r) for i, r in pairs)


def transfer_body(a_, b_, c_, x, y, amount, ts, totals=True):
    """B pays C `amount` of A's debt: the seven signatures of transfer version 3 over X = A->B, Y = A->C."""
    f, t = max(x - amount, 0), y + amount
    body = {'issuer_pubkey': a_.hex, 'from_recipient_pubkey': b_.hex, 'to_recipient_pubkey': c_.hex,
            'denomination': DENOM, 'amount': amount, 'timestamp': ts,
            'issuer_from_signature': a_.sign(a_, b_, f, ts),
            'issuer_to_signature': a_.sign(a_, c_, t, ts),
            'from_recipient_prior_signature': b_.sign(a_, b_, x, ts),
            'from_recipient_signature': b_.sign(a_, b_, f, ts),
            'from_recipient_to_signature': b_.sign(a_, c_, t, ts),
            'to_recipient_prior_signature': c_.sign(a_, c_, y, ts),
            'to_recipient_signature': c_.sign(a_, c_, t, ts)}
    if totals:
        body.update(from_prior_total=x, to_prior_total=y)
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


def refused(name, resp, status, want_code, now_state, before_state):
    s, r = resp
    check(name, s == status and code(r) == want_code, (s, r))
    check('...and changes nothing', now_state() == before_state, (before_state, now_state()))


def expected_capabilities(commit):
    return {'success': True, 'data': {
        'tracker': 'basis', 'build': 'valun-circulating-credit/3', 'commit': commit, 'pure_credit': True,
        'reserved_ms': [995, 996, 997, 998, 999], 'bound_notes': {'ms': 997, 'version': 1},
        'bound_only_edges': True,
        'novation': {'max_age_ms': 3600000,
                     'transfer': {'ms': 999, 'version': 3, 'signatures': TRANSFER_SLOTS},
                     'setoff': {'ms': 998, 'version': 3, 'max_edges': 64, 'per_edge_timestamps': True,
                                'signatures_per_edge': ['issuer', 'recipient']}},
        'onchain_edges': 0, 'novations_disabled_reason': None}}


def capabilities_and_state():
    s, r = call('GET', '/capabilities')
    data = r.get('data') if isinstance(r, dict) else None
    commit = data.get('commit') if isinstance(data, dict) else None
    want = os.environ.get('EXPECT_COMMIT') or commit
    check('GET /capabilities reports the exact v3 contract (pure_credit, no on-chain edges, novations enabled)',
          s == 200 and r == expected_capabilities(want), (s, r))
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
    for ms in (995, 996, 998, 999):
        refused(f'POST /notes refuses a timestamp ending in {ms} ms (reserved_timestamp)', note(a, b, 110, clk.at(ms)),
                400, 'reserved_timestamp', lambda: edge(a, b), 100)
    refused('POST /notes refuses a 997 ms note without prior_signature (reserved_timestamp)',
            note(a, b, 110, clk.at(997)), 400, 'reserved_timestamp', lambda: edge(a, b), 100)
    s, r = note(a, b, 110, clk.at(994))
    check('a note ending in 994 ms is ordinary and accepted', s == 201 and edge(a, b) == 110, (s, r))
    s, r = note(a, b, 120, clk.at(0))
    check('a note ending in 000 ms is ordinary and accepted', s == 201 and edge(a, b) == 120, (s, r))
    return a, b


def bound_notes(clk, a, b):
    c = Key('C1')
    p = edge(a, b)  # 120
    ts = clk.at(ORD)
    refused('prior_signature on an ordinary (non-997) note is refused (invalid_request)',
            note(a, b, p + 10, ts, prior=a.sign(a, b, p, ts)), 400, 'invalid_request', lambda: edge(a, b), p)
    refused('a bound note whose prior_total is not the stored total is refused (409 stale_prior)',
            bound(a, b, p - 1, p + 10, clk.at(997)), 409, 'stale_prior', lambda: edge(a, b), p)
    refused('a bound note whose prior acknowledgment covers another total is refused (invalid_prior_signature)',
            bound(a, b, p + 1, p + 10, clk.at(997), send_total=False), 400, 'invalid_prior_signature',
            lambda: edge(a, b), p)
    refused('a prior acknowledgment signed by the recipient instead of the issuer is refused (invalid_prior_signature)',
            bound(a, b, p, p + 10, clk.at(997), prior_signer=b), 400, 'invalid_prior_signature', lambda: edge(a, b), p)
    ts = clk.at(997)
    refused('a prior acknowledgment signed at another timestamp is refused (invalid_prior_signature)',
            bound(a, b, p, p + 10, ts, prior_ts=ts - 1000), 400, 'invalid_prior_signature', lambda: edge(a, b), p)
    refused('a bound note that does not raise the total is refused (not_an_increase)',
            bound(a, b, p, p, clk.at(997)), 400, 'not_an_increase', lambda: edge(a, b), p)
    ts = clk.at(997)
    ack = a.sign(a, b, p, ts)
    refused('the prior acknowledgment itself, submitted as a note, is refused (reserved_timestamp)',
            note(a, b, p, ts, signature=ack), 400, 'reserved_timestamp', lambda: edge(a, b), p)
    refused('...and with itself as the prior (not_an_increase)', note(a, b, p, ts, signature=ack, prior=ack),
            400, 'not_an_increase', lambda: edge(a, b), p)
    ts = clk.at(997)
    s, r = bound(a, b, p, p + 30, ts)
    n = get_note(a, b) or {}
    check(f'a bound note {p} -> {p + 30} with the issuer\'s prior acknowledgment is accepted',
          s == 201 and n.get('amount_collected') == p + 30 and n.get('timestamp') == ts, (s, r, n))
    check('...and the tracker stores the note signature (over the new total), not the acknowledgment',
          verifies(n.get('signature', ''), a, a, b, p + 30, ts), n)
    s, r = bound(a, c, 0, 25, clk.at(997))
    check('a first bound note on an absent edge acknowledges 0 (A1->C1 25)', s == 201 and edge(a, c) == 25, (s, r))
    s, r = note(a, b, p + 40, clk.at(ORD))
    check('a bound note does not make its edge bound-only: an ordinary note follows', s == 201
          and edge(a, b) == p + 40, (s, r))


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
    five = {k: v for k, v in honest.items() if k not in ('from_recipient_prior_signature',
                                                          'to_recipient_prior_signature',
                                                          'from_prior_total', 'to_prior_total')}
    s, r = transfer(five)
    check('a five-signature (version 2) transfer is refused before any check (422)', s == 422, (s, r))
    s, r = transfer(dict(honest, memo='unknown field'))
    check('a transfer with an unknown field is refused (422)', s == 422 and ab_ac() == (100, 20), (s, r))
    refused('B\'s prior acknowledgment signed by another key is refused (invalid_signature)',
            transfer(dict(honest, from_recipient_prior_signature=z.sign(a, b, 100, t))), 400, 'invalid_signature',
            ab_ac, (100, 20))
    refused('B\'s prior acknowledgment over another total is refused (invalid_signature)',
            transfer(dict(honest, from_recipient_prior_signature=b.sign(a, b, 99, t), from_prior_total=None)),
            400, 'invalid_signature', ab_ac, (100, 20))
    refused('C\'s prior acknowledgment signed by the issuer is refused (invalid_signature)',
            transfer(dict(honest, to_recipient_prior_signature=a.sign(a, c, 20, t))), 400, 'invalid_signature',
            ab_ac, (100, 20))
    refused('a transfer without C\'s acceptance (signed by B) is refused (invalid_signature)',
            transfer(dict(honest, to_recipient_signature=b.sign(a, c, 50, t))), 400, 'invalid_signature',
            ab_ac, (100, 20))
    refused('a stale from_prior_total is refused (409 stale_prior)', transfer(dict(honest, from_prior_total=99)),
            409, 'stale_prior', ab_ac, (100, 20))
    refused('a stale to_prior_total is refused (409 stale_prior)', transfer(dict(honest, to_prior_total=21)),
            409, 'stale_prior', ab_ac, (100, 20))
    puppet = transfer_body(a, b, z, 100, 0, 30, t)
    forged = dict(puppet, from_recipient_signature=honest['from_recipient_signature'],
                  from_recipient_to_signature=honest['from_recipient_to_signature'],
                  from_recipient_prior_signature=honest['from_recipient_prior_signature'])
    refused('B\'s consent cannot be redirected to a puppet creditor (invalid_signature)', transfer(forged), 400,
            'invalid_signature', ab_ac, (100, 20))
    refused('transferring more than A owes B is refused (invalid_transfer)',
            transfer(transfer_body(a, b, c, 100, 20, 101, t)), 400, 'invalid_transfer', ab_ac, (100, 20))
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
    refused('...also without the diagnostic totals (past_timestamp)',
            transfer(dict(honest, from_prior_total=None, to_prior_total=None)), 400, 'past_timestamp', ab_ac, (70, 50))
    refused('A->B is bound-only now: an ordinary note is refused (bound_note_required)',
            note(a, b, 80, clk.at(ORD)), 400, 'bound_note_required', ab_ac, (70, 50))
    refused('A->C is bound-only now: an ordinary note is refused (bound_note_required)',
            note(a, c, 60, clk.at(ORD)), 400, 'bound_note_required', ab_ac, (70, 50))
    s, r = bound(a, b, 70, 80, clk.at(997))
    check('a bound note on the bound-only edge A->B is accepted (70 -> 80)', s == 201 and ab_ac() == (80, 50), (s, r))
    t2 = clk.at(999)
    s, r = transfer(transfer_body(a, c, d, 50, 0, 20, t2))
    check('a transfer to an absent edge (C pays D 20; D acknowledges 0) creates it',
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
    c_prior, c_accept = c.sign(a, c, 20, t), c.sign(a, c, 50, t)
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


def setoffs(clk):
    p, q, r_ = Key('P'), Key('Q'), Key('R')
    note(p, q, 50, clk.at(ORD))
    note(q, r_, 40, clk.at(ORD))
    note(r_, p, 30, clk.at(ORD))
    cycle = lambda: edges((p, q), (q, r_), (r_, p))
    check('setup: the cycle P->Q 50, Q->R 40, R->P 30', cycle() == (50, 40, 30), cycle())
    for ms in (999, 997, ORD):
        ts = clk.at(ms)
        refused(f'a set-off at a timestamp ending in {ms} ms is refused (invalid_setoff)',
                setoff(ts, [sedge(p, q, 50, 30, ts), sedge(q, r_, 40, 30, ts), sedge(r_, p, 30, 30, ts)]),
                400, 'invalid_setoff', cycle, (50, 40, 30))
    ts_a = clk.at(998)
    full = [sedge(p, q, 50, 30, ts_a), sedge(q, r_, 40, 30, ts_a), sedge(r_, p, 30, 30, ts_a)]
    refused('a subset of the cycle\'s signatures (two edges) is refused: it does not balance (invalid_setoff)',
            setoff(ts_a, full[:2]), 400, 'invalid_setoff', cycle, (50, 40, 30))
    refused('a set-off that is not net-neutral for Q is refused (invalid_setoff)',
            setoff(ts_a, [full[0], sedge(q, r_, 40, 20, ts_a), full[2]]), 400, 'invalid_setoff', cycle, (50, 40, 30))
    s, r = setoff(ts_a, full, memo='unknown field')
    check('a set-off with an unknown top-level field is refused (422)', s == 422 and cycle() == (50, 40, 30), (s, r))
    s, r = setoff(ts_a, [dict(full[0], memo='unknown field')] + full[1:])
    check('a set-off edge with an unknown field is refused (422)', s == 422 and cycle() == (50, 40, 30), (s, r))
    old = clk.expired(998)
    refused('a set-off edge older than one hour is refused (novation_expired)',
            setoff(ts_a, full[:2] + [sedge(r_, p, 30, 30, old, own=True)]), 400, 'novation_expired', cycle,
            (50, 40, 30))
    fut = clk.future(998)
    refused('a set-off edge in the future is refused (future_timestamp)',
            setoff(ts_a, full[:2] + [sedge(r_, p, 30, 30, fut, own=True)]), 400, 'future_timestamp', cycle,
            (50, 40, 30))
    refused('a set-off edge signed by a stranger is refused (invalid_signature)',
            setoff(ts_a, full[:2] + [dict(full[2], recipient_signature=q.sign(r_, p, 0, ts_a))]), 400,
            'invalid_signature', cycle, (50, 40, 30))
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
    digest0 = capabilities_and_state()
    a, b = residues(clk)
    bound_notes(clk, a, b)
    tr = transfers(clk)
    amplification(clk)
    colluding_payer(clk)
    two_attempts(clk)
    so = setoffs(clk)
    events(tr, so)
    s, r = call('GET', '/capabilities')
    d = r.get('data') if isinstance(r, dict) else {}
    check('afterwards: still no on-chain edges and novations still enabled',
          s == 200 and d.get('onchain_edges') == 0 and d.get('novations_disabled_reason') is None, (s, r))
    s, r = call('GET', '/tracker/state')
    digest1 = ((r.get('data') if isinstance(r, dict) else None) or {}).get('local_digest')
    check('the state digest moved', s == 200 and isinstance(digest1, str) and digest1 != digest0, (digest0, digest1))
    print(f'{PASSED[0]} passed, {len(FAILS)} failed')
    print(f'{len(FAILS)} failed' if FAILS else 'all checks passed')
    return 1 if FAILS else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--bin', help='start this v3 basis_server in a scratch run folder (else: PORT, NFT, TOKEN)')
    ap.add_argument('--port', type=int, default=3161)
    ap.add_argument('--workdir', default='/home/valun')
    ap.add_argument('--keep', action='store_true', help='keep the scratch run folder')
    a = ap.parse_args()
    if not a.bin:
        if not all(os.environ.get(k) for k in ('PORT', 'NFT', 'TOKEN')):
            ap.error('give --bin, or PORT, NFT and TOKEN of a running pure-credit v3 tracker')
        return run_checks(int(os.environ['PORT']), os.environ['NFT'], os.environ['TOKEN'])
    with open(a.bin, 'rb') as f:
        print(f'INFO binary {a.bin} sha256 {hashlib.sha256(f.read()).hexdigest()}')
    stamp = time.strftime('%Y%m%dT%H%M%SZ', time.gmtime())
    run = os.path.join(os.path.abspath(a.workdir), f'basis-v3-e2e-{stamp}-{os.getpid()}')
    os.makedirs(run)  # a new folder: never one another process uses
    token = hashlib.sha256(b'valun-pilot-credit/1').hexdigest()  # Valun's pilot credit unit (PILOT_TOKEN_ID)
    nft = tk.write_config(run, 'scanner', a.port, token)
    print(f'INFO run folder {run}, port {a.port}, tracker NFT {nft}, layout scanner, pure_credit = true')
    tr = tk.Tracker(a.bin, run, a.port)
    try:
        rc = run_checks(a.port, nft, token)
    finally:
        code_ = tr.stop()
        print(f'INFO tracker stopped (exit status {code_})')
        if FAILS:
            print('INFO last lines of the tracker log:\n' + tk._tail(tr.log, 40))
        if a.keep or FAILS:
            print(f'INFO kept {run}')
        else:
            shutil.rmtree(run)
            print(f'INFO removed {run}')
    return rc


if __name__ == '__main__':
    sys.exit(main())

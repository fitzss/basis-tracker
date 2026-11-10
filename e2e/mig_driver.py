"""Tracker data migration check, both ways: 3df7ed93 (the binary valun-app ships today, config layout [ergo.node])
and tracker v3.2 (layout [ergo.scanner] with `pure_credit = true` under [server]; GET /capabilities build
valun-circulating-credit/4, whose bound notes and transfers carry prior acknowledgments over basis/prior-ack/1) on
copies of one data folder. ("v3" below is the new binary; the storage format is the same since tracker v3.)

  python3 mig_driver.py run --old <3df7ed93 basis_server> --new <v3 basis_server> [--port 3161]
                            [--workdir /home/valun] [--keep]

runs every phase in a new scratch folder WORK under --workdir, one tracker process at a time (never two on one data
folder; each process is stopped with SIGTERM, as production does, so every restart is journal recovery):
  0.      each binary, on an empty probe folder, refuses the other's layout (exit 1 before opening anything), and only
          the v3 binary carries the [ergo.node] refusal text that valun-app's layout auto-detection looks for.
  1. old  WORK/old, node layout. `seed`: notes in both denominations (erg and the served token), out-of-order updates,
          notes whose timestamps end in 995-999 ms, first notes with a 0 total, two uploaded acceptance policies.
          Snapshot; stop; restart; snapshot again. The restarted snapshot is the reference: the old binary's digest
          is taken only after a restart (its live tree keeps first-insertion order, a restart rebuilds canonically).
  2. v3   WORK/v3, a copy of WORK/old with the scanner layout. `check`: the same note count and every field of every
          note, the same per-edge reads, per-issuer and per-recipient lists, policies, key status and
          data.local_digest as the reference. Then writes on top, all on migrated edges: refusals (reserved residue,
          decrease), ordinary notes, a bound note (997), a seven-signature transfer (999) and a set-off with
          per-edge timestamps (998), and the bound-only refusals they cause. Snapshot; stop; restart; snapshot:
          every note and the digest are unchanged (the last write rebuilt the tree canonically).
  3. old  WORK/rollback, a copy of the v3-written data with the node layout. `rollback`: the old binary reads the
          same notes (count and every field), per-edge reads, lists, policies, key status and digest as v3 did.
          It then accepts what v3 refuses (an unbound note on a bound-only edge, a 999 ms note): the documented
          reason a rollback must first drain every unapplied novation (design §3.9, §12).
WORK is removed at the end unless --keep or a check failed. Every snapshot is saved as WORK/snap-*.json.

The phases also run one at a time against a running tracker (env PORT, NFT, TOKEN, STATE; SIGNER_DIR optionally
points at another basis.py):
  python3 mig_driver.py seed                  (old binary)  writes the notes and the keys to STATE
  python3 mig_driver.py snapshot OUT.json     (either)      saves a snapshot
  python3 mig_driver.py check REF.json        (v3)          compares with REF, then writes on top
  python3 mig_driver.py rollback REF.json     (old binary)  compares with REF, then the documented hazards
  python3 mig_driver.py compare A.json B.json [--no-digest]
One line per check, then 'all checks passed' or 'N failed'; exit status 0 or 1. Keys are throwaway test keys.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True  # no __pycache__ in the worktree from the local imports below
sys.path.insert(0, HERE)
sys.path.insert(0, os.environ.get('SIGNER_DIR') or HERE)
import basis as vb  # Valun's Basis signer (checked against Basis's own test vectors)
import prior_ack as pa  # the tracker v3.2 prior-acknowledgment message (checked against the shared fixed vector)
import tracker as tk

FAILS = []
PASSED = [0]
CTX = {}  # port, nft (bytes), token (hex), keys {name: {sk, pk}}
ORD = 500
NAMES = 'ABCDEFGH'
OLD_SHA256_PREFIX = '2ab041f7'  # /home/valun/valun-app-bins-20261105T024815Z/t/release/basis_server (3df7ed93)

# (issuer, recipient, denomination tag, new total, millisecond part), in time order, one second apart.
SEED = [
    ('A', 'B', 'erg', 100, 123), ('A', 'C', 'erg', 40, 250), ('B', 'C', 'erg', 7, 377), ('C', 'A', 'erg', 5, 404),
    ('A', 'B', 'erg', 120, 501),  # out of order: A->B is updated after newer edges exist
    ('D', 'A', 'erg', 0, 602),  # a first note with a 0 total
    ('B', 'D', 'erg', 33, 999),  # residues v3 reserves: the old binary accepts them as ordinary notes
    ('E', 'F', 'erg', 10, 995), ('F', 'G', 'erg', 11, 996), ('G', 'H', 'erg', 12, 997), ('H', 'E', 'erg', 13, 998),
    ('C', 'A', 'erg', 9, 703),  # out of order
    ('D', 'A', 'erg', 4, 804),  # the zero edge grows
    ('E', 'A', 'erg', 1, 905), ('F', 'A', 'erg', 2, 6), ('G', 'A', 'erg', 3, 17), ('H', 'A', 'erg', 4, 28),
    ('B', 'E', 'erg', 50, 111), ('C', 'F', 'erg', 60, 222), ('D', 'G', 'erg', 70, 333),
    ('A', 'B', 'tok', 60, 139), ('B', 'C', 'tok', 25, 241), ('C', 'A', 'tok', 15, 343), ('A', 'C', 'tok', 30, 445),
    ('A', 'B', 'tok', 65, 547),  # out of order
    ('D', 'B', 'tok', 0, 649),  # a first note with a 0 total
    ('C', 'D', 'tok', 9, 999), ('E', 'F', 'tok', 5, 995), ('F', 'E', 'tok', 6, 996), ('G', 'H', 'tok', 7, 997),
    ('H', 'G', 'tok', 8, 998), ('B', 'A', 'tok', 3, 751), ('E', 'G', 'tok', 2, 853), ('F', 'H', 'tok', 1, 955),
    ('A', 'H', 'tok', 4, 444), ('H', 'B', 'tok', 5, 555),
    ('B', 'C', 'tok', 26, 57),  # out of order
]
POLICIES = {'D': '{"default":"accept","predicates":[]}', 'H': '{"default":"reject","predicates":[]}'}


def check(name, cond, detail=''):
    print(('PASS ' if cond else 'FAIL ') + name + ('' if cond else f'  -> {str(detail)[:600]}'), flush=True)
    if cond:
        PASSED[0] += 1
    else:
        FAILS.append(name)


def info(msg):
    print('INFO ' + msg, flush=True)


def call(method, path, body=None):
    return tk.call(CTX['port'], method, path, body)


def code(r):
    return r.get('code') if isinstance(r, dict) else None


def denom(tag):
    return 'erg' if tag == 'erg' else 'token:' + CTX['token']


def pk(n):
    return bytes.fromhex(CTX['keys'][n]['pk'])


def sign(signer, issuer, recipient, tag, total, ts):
    msg = vb.note_message(pk(issuer), pk(recipient), total, ts, CTX['nft'], denom(tag))
    return vb.sign(msg, bytes.fromhex(CTX['keys'][signer]['sk']), pk(signer)).hex()


def ack(signer, issuer, recipient, tag, prior_total, prior_ts, ts):
    """`signer`'s prior acknowledgment PA(issuer, recipient, prior_total, prior_ts, ts) (tracker v3.2)."""
    msg = pa.prior_ack_message(pk(issuer), pk(recipient), prior_total, prior_ts, ts, CTX['nft'], denom(tag))
    return vb.sign(msg, bytes.fromhex(CTX['keys'][signer]['sk']), pk(signer)).hex()


class Clock:
    def __init__(self, start_s):
        self.now_s = int(time.time())
        self.second = self.now_s - start_s

    def at(self, ms):
        self.second += 1
        if self.second > self.now_s - 2:
            raise RuntimeError('ran out of past timestamps')
        return self.second * 1000 + ms


def note(i, r, tag, total, ts, prior=None, prior_total=None):
    body = {'issuer_pubkey': CTX['keys'][i]['pk'], 'recipient_pubkey': CTX['keys'][r]['pk'], 'amount': total,
            'timestamp': ts, 'signature': sign(i, i, r, tag, total, ts), 'tracker_nft_id': CTX['nft'].hex(),
            'denomination': denom(tag)}
    if prior is not None:
        body.update(prior_signature=prior, prior_total=prior_total)
    return call('POST', '/notes', body)


def total(i, r, tag):
    s, body = call('GET', f"/notes/issuer/{CTX['keys'][i]['pk']}/recipient/{CTX['keys'][r]['pk']}"
                          f"?denomination={denom(tag)}")
    d = body.get('data') if s == 200 and isinstance(body, dict) else None
    return d.get('amount_collected') if isinstance(d, dict) else None


def stamp(i, r, tag):
    """The edge's stored timestamp (0 when it has no note): the prior timestamp a v3.2 acknowledgment covers."""
    s, body = call('GET', f"/notes/issuer/{CTX['keys'][i]['pk']}/recipient/{CTX['keys'][r]['pk']}"
                          f"?denomination={denom(tag)}")
    d = body.get('data') if s == 200 and isinstance(body, dict) else None
    return d.get('timestamp', 0) if isinstance(d, dict) else 0


def refused(name, resp, status, want_code, now_state, before):
    s, r = resp
    check(name, s == status and code(r) == want_code and now_state() == before, (s, r, now_state()))


# ---------------------------------------------------------------------------------------------------- snapshots
def _strip(n):
    return {k: v for k, v in n.items() if k != 'age_seconds'} if isinstance(n, dict) else n


def _sorted_notes(lst):
    if not isinstance(lst, list):
        return lst
    return sorted((_strip(n) for n in lst), key=lambda n: json.dumps(n, sort_keys=True))


def snapshot():
    """Everything the tracker serves about the run's keys: every note with every field (age_seconds, derived from
    the clock, is checked for consistency and left out), every per-edge read, the per-issuer and per-recipient
    lists, the policies, the key status and GET /tracker/state."""
    snap = {}
    t_ms = time.time() * 1000
    s, body = call('GET', '/notes')
    lst = body.get('data') if s == 200 and isinstance(body, dict) else None
    snap['notes_status'] = s
    snap['notes_count'] = len(lst) if isinstance(lst, list) else None
    notes, dup, age_bad = {}, [], []
    for n in lst or []:
        k = f"{n.get('issuer_pubkey')}>{n.get('recipient_pubkey')}>{n.get('denomination')}"
        if k in notes:
            dup.append(k)
        notes[k] = _strip(n)
        want_age = max(0, int(t_ms) - n.get('timestamp', 0)) // 1000
        if abs(n.get('age_seconds', -10 ** 9) - want_age) > 5:
            age_bad.append((k, n.get('age_seconds'), want_age))
    snap['notes'], snap['duplicates'], snap['age_mismatches'] = notes, dup, age_bad
    names = {v['pk']: n for n, v in CTX['keys'].items()}
    snap['foreign_notes'] = [k for k in notes if k.split('>')[0] not in names or k.split('>')[1] not in names]
    snap['edges'] = {}
    for i in NAMES:
        for r in NAMES:
            if i != r:
                for tag in ('erg', 'tok'):
                    s, body = call('GET', f"/notes/issuer/{CTX['keys'][i]['pk']}/recipient/{CTX['keys'][r]['pk']}"
                                          f"?denomination={denom(tag)}")
                    snap['edges'][f'{i}>{r}>{tag}'] = [s, body]
    snap['by_issuer'], snap['by_recipient'], snap['policies'], snap['key_status'] = {}, {}, {}, {}
    for n in NAMES:
        p = CTX['keys'][n]['pk']
        s, body = call('GET', f'/notes/issuer/{p}')
        snap['by_issuer'][n] = [s, _sorted_notes(body.get('data') if isinstance(body, dict) else body)]
        s, body = call('GET', f'/notes/recipient/{p}')
        snap['by_recipient'][n] = [s, _sorted_notes(body.get('data') if isinstance(body, dict) else body)]
        snap['policies'][n] = list(call('GET', f'/acceptance/policy/{p}'))
        snap['key_status'][n] = list(call('GET', f'/key-status/{p}'))
    s, body = call('GET', '/tracker/state')
    snap['state'] = body.get('data') if s == 200 and isinstance(body, dict) else [s, body]
    return snap


def digest_of(snap):
    return snap['state'].get('local_digest') if isinstance(snap['state'], dict) else None


def sanity(label, snap, want_count=None):
    check(f'{label}: GET /notes answers 200 with {snap["notes_count"]} notes, all between the run\'s keys, no '
          f'duplicates, consistent ages', snap['notes_status'] == 200 and not snap['duplicates']
          and not snap['age_mismatches'] and not snap['foreign_notes']
          and (want_count is None or snap['notes_count'] == want_count),
          (snap['notes_status'], snap['notes_count'], want_count, snap['duplicates'], snap['age_mismatches'][:3],
           snap['foreign_notes'][:3]))
    check(f'{label}: GET /tracker/state has data.local_digest', isinstance(digest_of(snap), str)
          and re.fullmatch(r'[0-9a-f]{2,}', digest_of(snap) or '') is not None, snap['state'])


def compare(label, ref, got, digest=True):
    """Every field the tracker serves must be identical; returns True when everything matched."""
    before = len(FAILS)
    check(f'{label}: same note count ({ref["notes_count"]})', ref['notes_count'] == got['notes_count'],
          (ref['notes_count'], got['notes_count']))
    keys = sorted(set(ref['notes']) | set(got['notes']))
    diffs = [(k, ref['notes'].get(k), got['notes'].get(k)) for k in keys if ref['notes'].get(k) != got['notes'].get(k)]
    fields = sorted({f for n in ref['notes'].values() for f in n})
    check(f'{label}: every note identical in every field ({", ".join(fields)})', not diffs, diffs[:2])
    ediffs = [k for k in ref['edges'] if ref['edges'][k] != got['edges'].get(k)]
    present = sum(1 for v in ref['edges'].values() if v[0] == 200)
    check(f'{label}: every per-edge read identical ({len(ref["edges"])} pairs, {present} present)', not ediffs,
          [(k, ref['edges'][k], got['edges'].get(k)) for k in ediffs[:2]])
    check(f'{label}: per-issuer and per-recipient note lists identical',
          ref['by_issuer'] == got['by_issuer'] and ref['by_recipient'] == got['by_recipient'],
          [n for n in NAMES if ref['by_issuer'][n] != got['by_issuer'][n] or ref['by_recipient'][n] != got['by_recipient'][n]])
    check(f'{label}: acceptance policies identical ({", ".join(POLICIES)} uploaded)', ref['policies'] == got['policies'],
          [(n, ref['policies'][n], got['policies'][n]) for n in NAMES if ref['policies'][n] != got['policies'][n]][:2])
    check(f'{label}: key status identical for all {len(NAMES)} keys', ref['key_status'] == got['key_status'],
          [(n, ref['key_status'][n], got['key_status'][n]) for n in NAMES if ref['key_status'][n] != got['key_status'][n]][:2])
    rs = dict(ref['state']) if isinstance(ref['state'], dict) else ref['state']
    gs = dict(got['state']) if isinstance(got['state'], dict) else got['state']
    if digest:
        check(f'{label}: data.local_digest identical ({digest_of(ref)})', digest_of(ref) == digest_of(got),
              (digest_of(ref), digest_of(got)))
    if isinstance(rs, dict) and isinstance(gs, dict):
        rs.pop('local_digest', None)
        gs.pop('local_digest', None)
    check(f'{label}: the rest of GET /tracker/state identical', rs == gs, (rs, gs))
    return len(FAILS) == before


# ---------------------------------------------------------------------------------------------------- phases
def seed():
    """Against the old binary: the notes in SEED, then the policies. Returns the number of edges."""
    clk = Clock(1200)
    for (i, r, tag, amount, ms) in SEED:
        ts = clk.at(ms)
        s, body = note(i, r, tag, amount, ts)
        check(f'old tracker accepts {tag} {i}->{r} {amount} at ...{ts % 100000:05d}', s == 201, (s, body))
    for n, policy in POLICIES.items():
        sig = vb.sign(policy.encode(), bytes.fromhex(CTX['keys'][n]['sk']), pk(n)).hex()
        s, body = call('POST', '/acceptance/policy', {'recipient_pubkey': CTX['keys'][n]['pk'],
                                                      'policy_json': policy, 'signature': sig})
        check(f'old tracker stores the signed acceptance policy of {n} ({policy})', s == 200, (s, body))
    want = {(i, r, tag): amount for (i, r, tag, amount, _) in SEED}
    got = {k: total(*k) for k in want}
    check(f'old tracker reads every seeded edge at its latest total ({len(want)} edges)', got == want,
          [(k, want[k], got[k]) for k in want if want[k] != got[k]][:3])
    return len(want)


def capabilities_ok(label):
    s, r = call('GET', '/capabilities')
    d = r.get('data') if isinstance(r, dict) else {}
    tr = ((d.get('novation') or {}).get('transfer') or {}) if isinstance(d, dict) else {}
    bn = (d.get('bound_notes') or {}) if isinstance(d, dict) else {}
    check(f'{label}: GET /capabilities: build valun-circulating-credit/4 (transfer version 4, bound notes version 3, '
          f'prior_ack basis/prior-ack/1), pure_credit, no on-chain edges, novations enabled',
          s == 200 and d.get('build') == 'valun-circulating-credit/4'
          and (tr.get('version'), tr.get('prior_ack')) == (4, 'basis/prior-ack/1')
          and (bn.get('version'), bn.get('prior_ack')) == (3, 'basis/prior-ack/1')
          and d.get('pure_credit') is True and d.get('onchain_edges') == 0
          and d.get('novations_disabled_reason') is None, (s, r))
    return d.get('commit')


def write_on_top():
    """Against v3 on migrated data: refusals, ordinary notes, a bound note, a transfer, a set-off (last)."""
    clk = Clock(300)
    erg, tok = 'erg', 'tok'
    refused('v3 refuses a note at 999 ms on a migrated edge (reserved_timestamp)',
            note('A', 'C', erg, 45, clk.at(999)), 400, 'reserved_timestamp', lambda: total('A', 'C', erg), 40)
    s, r = note('A', 'C', erg, 39, clk.at(ORD))
    check('v3 refuses a decrease on a migrated edge (erg A->C 40 -> 39)', s == 400 and total('A', 'C', erg) == 40, (s, r))
    s, r = note('A', 'B', erg, 130, clk.at(ORD))
    check('v3 accepts an ordinary increase on a migrated edge (erg A->B 120 -> 130)',
          s == 201 and total('A', 'B', erg) == 130, (s, r))
    s, r = note('B', 'D', erg, 40, clk.at(ORD))
    check('the migrated edge last written at 999 ms accepts a later ordinary note (erg B->D 33 -> 40)',
          s == 201 and total('B', 'D', erg) == 40, (s, r))
    s, r = note('G', 'H', erg, 15, clk.at(ORD))
    check('the migrated edge last written at 997 ms accepts a later ordinary note (erg G->H 12 -> 15)',
          s == 201 and total('G', 'H', erg) == 15, (s, r))
    ts = clk.at(997)
    p_ac = stamp('A', 'C', tok)  # the migrated edge's timestamp, written by the old binary
    s, r = note('A', 'C', tok, 45, ts, prior=ack('A', 'A', 'C', tok, 30, p_ac, ts), prior_total=30)
    check(f'a bound note on a migrated edge, with the issuer\'s prior acknowledgment of its migrated state (30, {p_ac}) '
          f'(token A->C 30 -> 45)', s == 201 and total('A', 'C', tok) == 45, (s, r))
    t = clk.at(999)
    x, y, a = 130, 40, 10
    px, py = stamp('A', 'B', erg), stamp('A', 'C', erg)  # A->B written by v3 above, A->C migrated
    body = {'issuer_pubkey': CTX['keys']['A']['pk'], 'from_recipient_pubkey': CTX['keys']['B']['pk'],
            'to_recipient_pubkey': CTX['keys']['C']['pk'], 'denomination': 'erg', 'amount': a, 'timestamp': t,
            'issuer_from_signature': sign('A', 'A', 'B', erg, x - a, t),
            'issuer_to_signature': sign('A', 'A', 'C', erg, y + a, t),
            'from_recipient_prior_signature': ack('B', 'A', 'B', erg, x, px, t),
            'from_recipient_signature': sign('B', 'A', 'B', erg, x - a, t),
            'from_recipient_to_signature': sign('B', 'A', 'C', erg, y + a, t),
            'to_recipient_prior_signature': ack('C', 'A', 'C', erg, y, py, t),
            'to_recipient_signature': sign('C', 'A', 'C', erg, y + a, t),
            'from_prior_total': x, 'to_prior_total': y, 'from_prior_timestamp': px, 'to_prior_timestamp': py}
    s, r = call('POST', '/notes/transfer', body)
    d = r.get('data') if isinstance(r, dict) else None
    check('a seven-signature transfer on migrated edges: B pays C 10 of A\'s debt (erg A->B 130 -> 120, '
          'A->C 40 -> 50)', s == 200 and isinstance(d, dict) and (d.get('from_new_total'), d.get('to_new_total'))
          == (120, 50) and (total('A', 'B', erg), total('A', 'C', erg)) == (120, 50), (s, r))
    ts_a, ts_b = clk.at(998), clk.at(998)

    def sedge(i, r_, before, dec, ts_, own=False):
        e = {'issuer_pubkey': CTX['keys'][i]['pk'], 'recipient_pubkey': CTX['keys'][r_]['pk'], 'decrease': dec,
             'issuer_signature': sign(i, i, r_, tok, before - dec, ts_),
             'recipient_signature': sign(r_, i, r_, tok, before - dec, ts_)}
        if own:
            e['timestamp'] = ts_
        return e
    cyc = lambda: (total('A', 'B', tok), total('B', 'C', tok), total('C', 'A', tok))
    s, r = call('POST', '/notes/setoff', {'denomination': denom(tok), 'timestamp': ts_a, 'edges': [
        sedge('A', 'B', 65, 10, ts_a), sedge('B', 'C', 26, 10, ts_a), sedge('C', 'A', 15, 10, ts_b, own=True)]})
    d = r.get('data') if isinstance(r, dict) else None
    check('a set-off on migrated edges with per-edge timestamps (token A->B 65 -> 55, B->C 26 -> 16, C->A 15 -> 5 '
          'at its own timestamp)', s == 200 and isinstance(d, dict) and d.get('total_cleared') == 30
          and [e.get('timestamp') for e in d.get('edges', [])] == [ts_a, ts_a, ts_b] and cyc() == (55, 16, 5), (s, r))
    refused('erg A->B is bound-only after the transfer: an ordinary note is refused (bound_note_required)',
            note('A', 'B', erg, 140, clk.at(ORD)), 400, 'bound_note_required', lambda: total('A', 'B', erg), 120)
    refused('token B->C is bound-only after the set-off: an ordinary note is refused (bound_note_required)',
            note('B', 'C', tok, 30, clk.at(ORD)), 400, 'bound_note_required', lambda: total('B', 'C', tok), 16)
    capabilities_ok('v3 after the writes')


def rollback_hazards():
    """Against the old binary on v3-written data: what it accepts that v3 refuses (design §3.9)."""
    clk = Clock(120)
    s, r = note('A', 'B', 'erg', 125, clk.at(ORD))
    check('as documented (design §3.9): the old binary accepts an unbound note on a v3 bound-only edge (erg A->B '
          '120 -> 125), so a rollback first drains every unapplied novation', s == 201
          and total('A', 'B', 'erg') == 125, (s, r))
    s, r = note('E', 'F', 'tok', 9, clk.at(999))
    check('...and a note at a residue v3 reserves (999 ms; token E->F 5 -> 9)', s == 201
          and total('E', 'F', 'tok') == 9, (s, r))


# ---------------------------------------------------------------------------------------------------- run
def sha256(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


LAYOUT_MARKER = b'rename it to [ergo.scanner]'  # v3's refusal of [ergo.node]; valun-app's layout auto-detection


def refuses_layout(label, binary, run, layout, port, token):
    """Start `binary` on an empty run folder with the other binary's layout: it must exit 1 before serving or
    opening any data (both binaries load the config first)."""
    tk.write_config(run, layout, port, token)
    if tk.port_open(port):
        raise RuntimeError(f'something already listens on 127.0.0.1:{port}')
    try:
        p = subprocess.run([binary], cwd=run, env={'HOME': run, 'PATH': '/usr/bin:/bin', 'RUST_LOG': 'info'},
                           stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=20)
        rc, out = p.returncode, p.stdout.decode(errors='replace')
    except subprocess.TimeoutExpired:  # subprocess.run kills the child
        rc, out = None, 'still running after 20 s'
    check(label, rc == 1 and os.listdir(os.path.join(run, 'data')) == [] and not tk.port_open(port), (rc, out[-300:]))


def layouts(old_bin, new_bin, work, port, token):
    with open(new_bin, 'rb') as f:
        new_marked = LAYOUT_MARKER in f.read()
    with open(old_bin, 'rb') as f:
        old_marked = LAYOUT_MARKER in f.read()
    check('only the v3 binary carries the [ergo.node] refusal text the layout auto-detection looks for',
          new_marked and not old_marked, (new_marked, old_marked))
    refuses_layout('the old binary refuses the v3 layout ([ergo.scanner]): exit 1, nothing opened or served',
                   old_bin, os.path.join(work, 'probe-old-scanner'), 'scanner', port, token)
    refuses_layout('v3 refuses the old layout ([ergo.node]): exit 1, nothing opened or served',
                   new_bin, os.path.join(work, 'probe-v3-node'), 'node', port, token)


def save(work, name, snap):
    path = os.path.join(work, f'snap-{name}.json')
    with open(path, 'w') as f:
        json.dump(snap, f, indent=1, sort_keys=True)
    return path


def run_all(a):
    old_bin, new_bin = os.path.abspath(a.old), os.path.abspath(a.new)
    sha_old, sha_new = sha256(old_bin), sha256(new_bin)
    info(f'old binary {old_bin} sha256 {sha_old}')
    info(f'new binary {new_bin} sha256 {sha_new}')
    check(f'the old binary is the 3df7ed93 build valun-app ships (sha256 {OLD_SHA256_PREFIX}...)',
          sha_old.startswith(OLD_SHA256_PREFIX), sha_old)
    stamp = time.strftime('%Y%m%dT%H%M%SZ', time.gmtime())
    work = os.path.join(os.path.abspath(a.workdir), f'basis-migration-v3-{stamp}-{os.getpid()}')
    os.makedirs(work)  # a new folder: no other process uses it
    info(f'scratch folder {work}, port {a.port}')
    token = hashlib.sha256(b'valun-pilot-credit/1').hexdigest()  # Valun's pilot credit unit (PILOT_TOKEN_ID)
    old_dir, v3_dir, rb_dir = (os.path.join(work, d) for d in ('old', 'v3', 'rollback'))
    nft = tk.write_config(old_dir, 'node', a.port, token)
    keys = {}
    for n in NAMES:
        sk = vb.generate_secret()
        keys[n] = {'sk': sk.hex(), 'pk': vb.public_key(sk).hex()}
    CTX.update(port=a.port, nft=bytes.fromhex(nft), token=token, keys=keys)
    with open(os.path.join(work, 'state.json'), 'w') as f:  # throwaway test keys
        json.dump({'nft': nft, 'token': token, 'keys': keys}, f)
    ok = False
    try:
        print('===== phase 0: each binary refuses the other\'s config layout')
        layouts(old_bin, new_bin, work, a.port, token)
        print('===== phase 1: old binary, node layout, seed and restart')
        t = tk.Tracker(old_bin, old_dir, a.port, log='server-old.log')
        try:
            n_edges = seed()
            live = snapshot()
        finally:
            info(f'old binary stopped (exit status {t.stop()})')
        save(work, '1-old-live', live)
        sanity('old binary, live', live, n_edges)
        t = tk.Tracker(old_bin, old_dir, a.port, log='server-old.log')
        try:
            ref = snapshot()
        finally:
            info(f'old binary stopped (exit status {t.stop()})')
        save(work, '2-old-restarted', ref)
        sanity('old binary, after restart', ref, n_edges)
        compare('old binary after SIGTERM and a restart vs before it (no data lost)', live, ref, digest=False)
        info(f'old binary live digest {digest_of(live)}; after restart {digest_of(ref)} '
             f'({"equal" if digest_of(live) == digest_of(ref) else "different: the live tree kept first-insertion order"}); '
             'the restarted digest is the reference')

        print('===== phase 2: v3 on a copy, scanner layout, pure_credit = true')
        subprocess.run(['cp', '-a', old_dir, v3_dir], check=True)
        tk.write_config(v3_dir, 'scanner', a.port, token)
        t = tk.Tracker(new_bin, v3_dir, a.port, log='server-v3.log')
        try:
            migrated = snapshot()
            sanity('v3 on the migrated copy', migrated, n_edges)
            compare('v3 on the migrated copy vs the old binary after restart', ref, migrated, digest=True)
            commit = capabilities_ok('v3 on the migrated copy')
            info(f'v3 capabilities commit {commit}')
            write_on_top()
            written = snapshot()
        finally:
            info(f'v3 stopped (exit status {t.stop()})')
        save(work, '3-v3-migrated', migrated)
        save(work, '4-v3-written', written)
        sanity('v3 after the writes', written)
        t = tk.Tracker(new_bin, v3_dir, a.port, log='server-v3.log')
        try:
            v3_restarted = snapshot()
            capabilities_ok('v3 after a restart')
        finally:
            info(f'v3 stopped (exit status {t.stop()})')
        save(work, '5-v3-restarted', v3_restarted)
        compare('v3 after a restart vs before it (digest stable)', written, v3_restarted, digest=True)

        print('===== phase 3: old binary on a copy of the v3-written data, node layout')
        subprocess.run(['cp', '-a', v3_dir, rb_dir], check=True)
        tk.write_config(rb_dir, 'node', a.port, token)
        t = tk.Tracker(old_bin, rb_dir, a.port, log='server-old-rollback.log')
        try:
            rolled = snapshot()
            sanity('old binary on the v3-written copy', rolled, v3_restarted['notes_count'])
            compare('old binary on a copy of the v3-written data vs v3', v3_restarted, rolled, digest=True)
            rollback_hazards()
        finally:
            info(f'old binary stopped (exit status {t.stop()})')
        save(work, '6-old-on-v3-data', rolled)
        ok = True
    finally:
        print(f'{PASSED[0]} passed, {len(FAILS)} failed')
        if a.keep or not ok or FAILS:
            info(f'kept {work}')
        else:
            shutil.rmtree(work)
            info(f'removed {work}')


def load_state():
    with open(os.environ['STATE']) as f:
        st = json.load(f)
    CTX.update(port=int(os.environ['PORT']), nft=bytes.fromhex(os.environ['NFT']), token=os.environ['TOKEN'],
               keys=st['keys'])


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('run')
    r.add_argument('--old', required=True)
    r.add_argument('--new', required=True)
    r.add_argument('--port', type=int, default=3161)
    r.add_argument('--workdir', default='/home/valun')
    r.add_argument('--keep', action='store_true')
    sub.add_parser('seed')
    for name in ('snapshot', 'check', 'rollback'):
        sub.add_parser(name).add_argument('file')
    c = sub.add_parser('compare')
    c.add_argument('a')
    c.add_argument('b')
    c.add_argument('--no-digest', action='store_true')
    a = ap.parse_args()
    if a.cmd == 'run':
        run_all(a)
    elif a.cmd == 'compare':
        with open(a.a) as fa, open(a.b) as fb:
            compare(f'{a.a} vs {a.b}', json.load(fa), json.load(fb), digest=not a.no_digest)
    elif a.cmd == 'seed':
        keys = {}
        for n in NAMES:
            sk = vb.generate_secret()
            keys[n] = {'sk': sk.hex(), 'pk': vb.public_key(sk).hex()}
        with open(os.environ['STATE'], 'w') as f:  # throwaway test keys
            json.dump({'keys': keys}, f)
        load_state()
        seed()
    else:
        load_state()
        if a.cmd == 'snapshot':
            with open(a.file, 'w') as f:
                json.dump(snapshot(), f, indent=1, sort_keys=True)
        else:
            with open(a.file) as f:
                ref = json.load(f)
            got = snapshot()
            compare(f'running tracker vs {a.file}', ref, got, digest=True)
            if a.cmd == 'check':
                capabilities_ok('v3')
                write_on_top()
            else:
                rollback_hazards()
        print(f'{PASSED[0]} passed, {len(FAILS)} failed')
    print(f'{len(FAILS)} failed' if FAILS else 'all checks passed')
    return 1 if FAILS else 0


if __name__ == '__main__':
    sys.exit(main())

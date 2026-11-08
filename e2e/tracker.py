"""Throwaway local Basis trackers for the e2e drivers: config writer, start, stop, HTTP calls.

Loopback only, no Ergo node, no reserves, a synthetic tracker identity: the NFT id in RUN/tracker-nft-id (random,
created once per run folder) and a NUMS public key nobody has the secret for, so nothing can be signed as the tracker.

write_config(run, layout, ...) writes RUN/config/basis.toml in one of two layouts:
  scanner  tracker v3 (Basis master + the Valun commits): an [ergo.scanner] section and, unless pure_credit=False,
           `pure_credit = true` under [server]. v3 refuses the old [ergo.node] section.
  node     3df7ed93 (the binary valun-app ships today): an [ergo.node] section and no pure_credit key. It refuses
           [ergo.scanner].
Both layouts always write start_height = 0 (v3 cannot parse its empty default) and node_url = http://127.0.0.1:9
(nothing listens there); they never rely on a node_url default.

start(bin, run, port) runs a binary with cwd = RUN (so config/ and data/ resolve there) and a clean environment (no
BASIS_* variables reach the config loader). It refuses to start while a process it recorded in RUN/tracker.pid is
alive, or while anything answers on the port, so two processes never share a data folder. stop() sends SIGTERM, as
production does (no graceful shutdown: a restart is journal recovery), waits for the exit and for the port to close.
"""
import json
import os
import signal
import socket
import subprocess
import time
import urllib.error
import urllib.request

# BIP-341 NUMS point: a valid public key nobody has the secret for (as basis/run-tracker.sh in valun-app).
NUMS_PUBLIC_KEY = '0250929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0'
# Nothing listens here: pure-credit mode, no chain.
NODE_URL = 'http://127.0.0.1:9'
# The server's default ERG reserve contract (copied from valun-app basis/run-tracker.sh); it only satisfies config
# validation here.
RESERVE_P2S = '2XoR96YVZfWybxeo7qdMkA1BRhxFivm8gTuLLuKREiW6833XWK4mA43DrJMDCvLqB9AwyduGgHBnGmmg2jrkUZAunRDu7t8718EkwiJTvp9rtEWEXMMJeMStjQB5BeuxsUc9ujW3aCMvxdS8VeYyZ14B8sSGu7CwJFmeaZDHiftsT3tUBqBfgau4wZTvhEtYEsFsqvpwsjcPAe4aGhFzJNSPhKqdSBrFKee3Dg4qFmGhb8Wu6DsdmhTrW6jnucnf17PDi2rQ9pgJvKrfs2KPbeZf9gV89vEga4kZk4u3bbSFTVk3s9EhuoUmfyhvC3ZaNv9DSPtzCcjvnL7x6smyLigsgb4QSEDnzX4HjJg5CfA6mh4Jn9hoL1412EVnY2xb8cYz76VEgU8J12n4DHrVsV9NzYAHxe6ogVNptUbAgykiru81pz3aZ6LfYySJt6ESVVGxm6i49ScGjawqsKCxjykCndh3MNQnRajZMgQMH2qFZhbd9KXCnLQkS6NAjtNfMVcx1KykdiSrLVTu3nphUZhT9MjhfxtZcojSZoQmGAy95zhAJpDMgUXBfuCSoUFUzPAuSMv2pBuEXiUR3wDQC7pDFYUDy68QCtTUTDtn9cYyNgc8EZWQSB76wsKhCNod1Q9RV85piLF5PJDMBXh4M8gjEzsq244xDdW6t2f4W4A2ZVDNw2gdSU3FHYxfB45c5cxkyR5qrXyoJT56c2STfFm3vK1ZfXzvckq48uAE1QRGpM9xALiXtdTx1iQaQjy2LkaURha6ewN5NDufyqntwBPk72NLadL8BDtLyReRtUWqbFZo94h4prjHVT25ABHbAqiJuTCHvmfTqi2V5gDwRW7oLk4gvBwswxJVvKmuKSG6sH5HAzQGoF6Kwcwdvq8Lbv5RbuAnm3N7hLnS1rBUWKXfaJCJjptMkeKxzMPhjfjnZTkMXwW3jSBxhpLeuWxrBrfjTFaVR93erQFVTvF9C1FsULgqUPjzPmcHn5Drp4cp4Y2pjv793k6KdykbugL6M6wt75hmKG5jsmrfsSL6AN13j3'
LAYOUTS = ('scanner', 'node')


def _hex(value, nbytes, what):
    if not (isinstance(value, str) and len(value) == 2 * nbytes and all(c in '0123456789abcdef' for c in value)):
        raise ValueError(f'{what} must be {2 * nbytes} lowercase hex characters')
    return value


def tracker_nft(run):
    """The run folder's tracker NFT id (hex), created once at random, so copies of a folder keep it."""
    path = os.path.join(run, 'tracker-nft-id')
    if not os.path.exists(path):
        os.makedirs(run, exist_ok=True)
        with open(path, 'x') as f:
            f.write(os.urandom(32).hex())
    with open(path) as f:
        return _hex(f.read().strip(), 32, 'tracker-nft-id')


def config_text(layout, port, nft, served_token=None, symbol='PC', pure_credit=True):
    if layout not in LAYOUTS:
        raise ValueError(f'layout must be one of {LAYOUTS}')
    if not 0 < int(port) < 65536:
        raise ValueError('bad port')
    _hex(nft, 32, 'tracker NFT id')
    lines = ['[server]', 'host = "127.0.0.1"', f'port = {int(port)}', 'data_dir = "data"']
    if layout == 'scanner' and pure_credit:
        lines.append('pure_credit = true')
    lines += ['', '[ergo]', f'basis_reserve_contract_p2s = "{RESERVE_P2S}"', f'tracker_nft_id = "{nft}"',
              '# BIP-341 NUMS point: a valid public key nobody has the secret for.',
              f'tracker_public_key = "{NUMS_PUBLIC_KEY}"', '',
              f'[ergo.{layout}]', 'start_height = 0', '# Nothing listens here: pure-credit mode, no chain.',
              f'node_url = "{NODE_URL}"']
    if served_token is not None:
        _hex(served_token, 32, 'served token id')
        if not (symbol.isalnum() and symbol.isascii()):
            raise ValueError('symbol must be ASCII letters and digits')
        lines += ['', f'[ergo.reserve_tokens."{served_token}"]', f'symbol = "{symbol}"', 'decimals = 0']
    return '\n'.join(lines) + '\n'


def write_config(run, layout, port, served_token=None, symbol='PC', pure_credit=True):
    """Write RUN/config/basis.toml (replacing any earlier one) and return the run folder's NFT id."""
    nft = tracker_nft(run)
    text = config_text(layout, port, nft, served_token, symbol, pure_credit)
    os.makedirs(os.path.join(run, 'config'), exist_ok=True)
    os.makedirs(os.path.join(run, 'data'), exist_ok=True)
    path = os.path.join(run, 'config', 'basis.toml')
    with open(path + '.tmp', 'w') as f:
        f.write(text)
    os.replace(path + '.tmp', path)
    return nft


def port_open(port):
    with socket.socket() as s:
        s.settimeout(0.5)
        return s.connect_ex(('127.0.0.1', int(port))) == 0


def _alive(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def _tail(path, n=30):
    try:
        with open(path, errors='replace') as f:
            return ''.join(f.readlines()[-n:])
    except OSError:
        return ''


class Tracker:
    """One running basis_server process on one run folder."""

    def __init__(self, binary, run, port, log='server.log', rust_log='info', timeout=30):
        self.binary, self.run, self.port = os.path.abspath(binary), os.path.abspath(run), int(port)
        self.log = os.path.join(self.run, log)
        self.pidfile = os.path.join(self.run, 'tracker.pid')
        if os.path.exists(self.pidfile):
            with open(self.pidfile) as f:
                old = f.read().strip()
            if old.isdigit() and _alive(int(old)):
                raise RuntimeError(f'a tracker (pid {old}) is still running on {self.run}')
        if port_open(self.port):
            raise RuntimeError(f'something already listens on 127.0.0.1:{self.port}')
        env = {'HOME': self.run, 'PATH': '/usr/bin:/bin', 'RUST_LOG': rust_log}
        with open(self.log, 'a') as logf:
            logf.write(f'===== start {self.binary} at {time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}\n')
            logf.flush()
            self.proc = subprocess.Popen([self.binary], cwd=self.run, env=env, stdin=subprocess.DEVNULL,
                                         stdout=logf, stderr=subprocess.STDOUT, start_new_session=True)
        with open(self.pidfile, 'w') as f:
            f.write(str(self.proc.pid))
        deadline = time.time() + timeout
        while time.time() < deadline:
            if self.proc.poll() is not None:
                self._forget()
                raise RuntimeError(f'tracker exited with {self.proc.returncode} during startup:\n{_tail(self.log)}')
            try:
                with urllib.request.urlopen(f'http://127.0.0.1:{self.port}/', timeout=2) as r:
                    if r.status == 200:
                        return
            except (urllib.error.URLError, OSError):
                pass
            time.sleep(0.2)
        self.stop()
        raise RuntimeError(f'tracker did not answer on port {self.port} within {timeout} s:\n{_tail(self.log)}')

    def _forget(self):
        try:
            os.remove(self.pidfile)
        except FileNotFoundError:
            pass

    def stop(self, timeout=15):
        """SIGTERM (SIGKILL after `timeout` s), then wait until the port is closed."""
        if self.proc.poll() is None:
            self.proc.send_signal(signal.SIGTERM)
            try:
                self.proc.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait(timeout=timeout)
        self._forget()
        deadline = time.time() + 10
        while port_open(self.port) and time.time() < deadline:
            time.sleep(0.1)
        if port_open(self.port):
            raise RuntimeError(f'port {self.port} still open after the tracker exited')
        return self.proc.returncode


def call(port, method, path, body=None, raw=None, timeout=15):
    """One HTTP request to the tracker: (status, parsed JSON or text). `raw` sends bytes as they are."""
    data = raw if raw is not None else (None if body is None else json.dumps(body).encode())
    req = urllib.request.Request(f'http://127.0.0.1:{int(port)}{path}', data=data, method=method,
                                 headers={'Content-Type': 'application/json'})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            payload = r.read()
            status = r.status
    except urllib.error.HTTPError as e:
        payload = e.read()
        status = e.code
    try:
        return status, json.loads(payload or b'null')
    except ValueError:
        return status, payload.decode(errors='replace')


if __name__ == '__main__':
    # python3 tracker.py config RUN --layout scanner|node --port P [--token HEX] [--symbol PC] [--no-pure-credit]
    import argparse
    ap = argparse.ArgumentParser(description='write a throwaway tracker config')
    sub = ap.add_subparsers(dest='cmd', required=True)
    c = sub.add_parser('config')
    c.add_argument('run')
    c.add_argument('--layout', choices=LAYOUTS, required=True)
    c.add_argument('--port', type=int, required=True)
    c.add_argument('--token')
    c.add_argument('--symbol', default='PC')
    c.add_argument('--no-pure-credit', action='store_true')
    a = ap.parse_args()
    print('TRACKER_NFT_ID=' + write_config(a.run, a.layout, a.port, a.token, a.symbol, not a.no_pure_credit))

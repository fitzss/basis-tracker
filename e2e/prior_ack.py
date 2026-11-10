"""The tracker v3.2 prior-acknowledgment message for the e2e drivers (basis.py stays an unchanged copy of valun-open's
python/src/valun/basis.py, which has no such message yet):

  PA(I, R, X, p, T) = b"basis/prior-ack/1" || debtKey(I, R, denomination) || X || p || T || trackerNftId

X the edge's stored total, p its stored timestamp (0 and 0 for an absent edge), T the operation's timestamp, each a
u64 big-endian; 17 + 32 + 8 + 8 + 8 + 32 = 105 bytes. debtKey and trackerNftId as in basis.note_message.
"""
import basis as vb

TAG = b'basis/prior-ack/1'

# The shared fixed vector (tracker v3.2 design section 7): A and B are the public keys of the secrets 0x01 x 32 and
# 0x02 x 32, denomination erg, tracker NFT 0xab x 32, X = 1000, p = 1762650000123, T = 1762650060999.
VECTOR = {
    'secrets': (bytes([1]) * 32, bytes([2]) * 32),
    'issuer': '031b84c5567b126440995d3ed5aaba0565d71e1834604819ff9c17f5e9d5dd078f',
    'recipient': '024d4b6cd1361032ca9bd2aeb9d900aa4d45d9ead80ac9423374c451a7254d0766',
    'prior_total': 1000, 'prior_timestamp': 1762650000123, 'timestamp': 1762650060999, 'nft': bytes([0xab]) * 32,
    'message': '62617369732f7072696f722d61636b2f318655e13a7d5c621d55abe7b76cd86399fee984d67ecc48a72f2f8aea80fd94e1'
               '00000000000003e80000019a66208afb0000019a662178c7'
               'abababababababababababababababababababababababababababababababab',
}


def prior_ack_message(issuer_pk: bytes, recipient_pk: bytes, prior_total: int, prior_timestamp: int, timestamp: int,
                      tracker_nft_id: bytes, denomination: str = 'erg') -> bytes:
    for v in (prior_total, prior_timestamp, timestamp):
        if not 0 <= v < 2**64:
            raise ValueError('bad prior-acknowledgment fields')
    if len(tracker_nft_id) != 32:
        raise ValueError('bad tracker NFT id')
    return (TAG + vb.debt_key(issuer_pk, recipient_pk, denomination) + prior_total.to_bytes(8, 'big')
            + prior_timestamp.to_bytes(8, 'big') + timestamp.to_bytes(8, 'big') + tracker_nft_id)


def vector_ok():
    """True when this module reproduces the shared fixed vector (keys, length and every byte)."""
    a, b = (vb.public_key(s) for s in VECTOR['secrets'])
    m = prior_ack_message(a, b, VECTOR['prior_total'], VECTOR['prior_timestamp'], VECTOR['timestamp'], VECTOR['nft'])
    return a.hex() == VECTOR['issuer'] and b.hex() == VECTOR['recipient'] and len(m) == 105 and m.hex() == VECTOR['message']

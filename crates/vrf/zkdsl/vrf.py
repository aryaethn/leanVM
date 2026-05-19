from snark_lib import *

# Public input layout (31 KoalaBear field elements) — Construction II:
#   mem[0,8)    = pk_vrf                          (8 elements)
#   mem[8,23)   = encode_vrf_input(slot, randao_mix)  (15 elements)
#   mem[23,31)  = y                               (8 elements)
#
# Private witness (zkVM hint): vrf_sk (8 field elements, one row).
# Ranges use half-open notation [i,j): positions i, i+1, ..., j-1.

DOMAIN_VRF_PK_CONST   = 2130706431  # p - 2 = 0x7effffff
DOMAIN_VRF_EVAL_CONST = 2130706429  # p - 4 = 0x7efffffd


def main():
    # ── Private witness: vrf_sk (8 field elements) ──────────────────────────
    vrf_sk_buf = Array(8)
    hint_witness("vrf_sk", vrf_sk_buf)

    # ── Check 1: pk_vrf = Compress([vrf_sk[0..8], D_PK, 0^7]) ──────────────
    # Poseidon state width = 16:
    #   Left  half [0..8): vrf_sk[0..8]
    #   Right half [8..16): [D_PK, 0, 0, 0, 0, 0, 0, 0]
    pk_left = Array(8)
    for i in unroll(0, 8):
        pk_left[i] = vrf_sk_buf[i]
    pk_right = Array(8)
    pk_right[0] = DOMAIN_VRF_PK_CONST
    for i in unroll(1, 8):
        pk_right[i] = 0
    pk_out = Array(8)
    poseidon16_compress(pk_left, pk_right, pk_out)

    # Constrain pk_out against public_input[0..8].
    pub = 0
    for i in unroll(0, 8):
        pub[i] = pk_out[i]

    # ── Check 2: m = Compress([encode_vrf_input[0..15], D_EVAL]) ────────────
    # encode_vrf_input occupies public addresses mem[8..23) (15 elements).
    # Poseidon state width = 16:
    #   Left  half [0..8): encode_vrf_input[0..8]  (public mem[8..16))
    #   Right half [8..16): encode_vrf_input[8..15], D_EVAL
    #                       (public mem[16..23) at indices 0..7, constant at index 7)
    m_left = Array(8)
    for i in unroll(0, 8):
        m_left[i] = pub[8 + i]
    m_right = Array(8)
    for i in unroll(0, 7):
        m_right[i] = pub[16 + i]
    m_right[7] = DOMAIN_VRF_EVAL_CONST
    m_out = Array(8)
    poseidon16_compress(m_left, m_right, m_out)
    # m_out is a private intermediate value; not constrained to public memory.

    # ── Check 3: y = Compress([vrf_sk[0..8], m[0..8]]) ─────────────────────
    # Poseidon state width = 16:
    #   Left  half [0..8): vrf_sk[0..8]
    #   Right half [8..16): m[0..8]
    y_left = Array(8)
    for i in unroll(0, 8):
        y_left[i] = vrf_sk_buf[i]
    y_right = Array(8)
    for i in unroll(0, 8):
        y_right[i] = m_out[i]
    y_out = Array(8)
    poseidon16_compress(y_left, y_right, y_out)

    # Constrain y_out against public_input[23..31).
    for i in unroll(0, 8):
        pub[23 + i] = y_out[i]
    return

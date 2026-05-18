from snark_lib import *

# Public input layout (17 base-field KoalaBear elements):
#
#   mem[0]      = pk_vrf
#   mem[1..16]  = encode_vrf_input(slot, randao_mix)  (15 field elements)
#   mem[16]     = y
#
# The private witness is a single field element: vrf_sk.

# DOMAIN_VRF_PK = p - 2 = 0x7effffff = 2130706431
DOMAIN_VRF_PK_CONST = 2130706431


def main():
    # ── Private witness ────────────────────────────────────────────────────────
    vrf_sk_buf = Array(1)
    hint_witness("vrf_sk", vrf_sk_buf)

    # ── Check 1: pk_vrf ────────────────────────────────────────────────────────
    # pk_vrf = poseidon16_compress([vrf_sk, DOMAIN_VRF_PK, 0*14])[0]
    #
    # Poseidon1 state width = 16:
    #   Left  half (8 FEs): [vrf_sk, DOMAIN_VRF_PK, 0, 0, 0, 0, 0, 0]
    #   Right half (8 FEs): [0, 0, 0, 0, 0, 0, 0, 0]
    pk_left = Array(8)
    pk_left[0] = vrf_sk_buf[0]
    pk_left[1] = DOMAIN_VRF_PK_CONST
    for i in unroll(2, 8):
        pk_left[i] = 0
    pk_right = Array(8)
    for i in unroll(0, 8):
        pk_right[i] = 0
    pk_out = Array(8)
    poseidon16_compress(pk_left, pk_right, pk_out)

    # Write computed pk_vrf to public address 0.
    # The VM enforces memory[0] == public_input[0], creating the constraint
    # pk_out[0] == pk_vrf.
    pub = 0
    pub[0] = pk_out[0]

    # ── Check 2: y ────────────────────────────────────────────────────────────
    # y = poseidon16_compress([vrf_sk, vrf_input[0..15]])[0]
    #
    # vrf_input occupies public addresses 1..16 (15 elements).
    # Poseidon1 state width = 16:
    #   Left  half (8 FEs): [vrf_sk, vrf_input[0..7]]  (addresses 1..8)
    #   Right half (8 FEs): vrf_input[7..15]            (addresses 8..16)
    y_left = Array(8)
    y_left[0] = vrf_sk_buf[0]
    for i in unroll(0, 7):
        y_left[1 + i] = pub[1 + i]   # reads vrf_input[i] from public memory[1+i]
    y_out = Array(8)
    poseidon16_compress(y_left, 8, y_out)   # right half: public addresses 8..16

    # Write computed y to public address 16.
    pub[16] = y_out[0]
    return

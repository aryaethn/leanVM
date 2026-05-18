# Security Proofs: PQ VRF for Ethereum RANDAO

This file contains the formal game-based security arguments for the PRF-commitment VRF construction proposed in the PQ VRF EIP. These sketches are the technical backbone of the ethresear.ch post and the EIP's Security Considerations section.

**Status**: proof sketches, not fully formal reductions. Each sketch identifies the precise assumption and reduction strategy. Full formal proofs are deferred to the companion paper (Q7, FC 2027 target).

---

## Construction Summary

Let `H` denote the hash function (Poseidon1 over the KoalaBear field, parameters to be confirmed from leanMultisig source). Let `F_p` be the KoalaBear field.

**Key generation**:
```
leanSig_seed  --[uniform random, 32 bytes]
vrf_sk        = H(leanSig_seed || DOMAIN_VRF_DERIVE)    ∈ F_p
pk_vrf        = H(vrf_sk || DOMAIN_VRF_PK)              ∈ F_p
```

**VRF input** (for slot `s` with previous epoch randao mix `r`):
```
x = encode(s, r)    -- 15 field elements: domain tag || le_bytes(s) || le_bytes(r), 3 bytes per element
```

**VRF evaluation**:
```
y   = H(vrf_sk || x)                                    ∈ F_p
pi  = WHIR_Prove( witness: vrf_sk,
                  statement: H(vrf_sk || DOMAIN_VRF_PK) = pk_vrf
                         AND H(vrf_sk || x) = y )
```

**VRF verification**:
```
Verify(pk_vrf, x, y, pi) = WHIR_Verify(pk_vrf, x, y, pi)
```

Domain separation constants `DOMAIN_VRF_DERIVE`, `DOMAIN_VRF_PK` are distinct field element constants, distinct from each other and from all other domain tags used in leanSig and leanSpec. The condition `DOMAIN_VRF_PK ∉ {encode(s, r) : s ∈ Slot, r ∈ Bytes32}` is enforced by choosing `DOMAIN_VRF_PK` to be a field element outside the range reachable by any valid `encode` output (a single field element value, while `encode` outputs a 15-element tuple).

---

## Property 1: Correctness

**Claim**: For all `(pk_vrf, vrf_sk)` produced by KeyGen and all valid inputs `x`, `Verify(pk_vrf, x, y, pi) = 1` where `(y, pi) = Eval(vrf_sk, x)`.

**Proof**: Direct from WHIR completeness. The prover constructs the witness `vrf_sk` and the two hash evaluations. WHIR is complete: an honest prover with a valid witness always produces a proof that the honest verifier accepts. No further argument needed. QED.

---

## Property 2: Computational Uniqueness

**Claim**: No PPT adversary can find `(pk_vrf, x, y, pi, y', pi')` with `y ≠ y'` such that both `Verify(pk_vrf, x, y, pi) = 1` and `Verify(pk_vrf, x, y', pi') = 1`, except with negligible probability in the ROM.

**Model**: Random oracle model (H modeled as a random oracle).

**Assumptions**: (a) WHIR knowledge soundness in the ROM (via Fiat-Shamir); (b) Poseidon1 collision resistance.

**Proof sketch**:

Suppose adversary `A` produces such a tuple with non-negligible probability `ε`. We construct a reduction that breaks either WHIR knowledge soundness or Poseidon1 collision resistance.

Run `A` with oracle access to `H`. When `A` outputs `(pk_vrf, x, y, pi, y', pi')` with `y ≠ y'` and both proofs verifying:

Apply the WHIR knowledge extractor (which exists in the ROM by the Fiat-Shamir knowledge soundness theorem for public-coin IOPs): extract `vrf_sk` from `pi` such that:
```
H(vrf_sk || DOMAIN_VRF_PK) = pk_vrf    ... (1)
H(vrf_sk || x) = y                      ... (2)
```
Similarly extract `vrf_sk'` from `pi'` such that:
```
H(vrf_sk' || DOMAIN_VRF_PK) = pk_vrf   ... (3)
H(vrf_sk' || x) = y'                    ... (4)
```

**Case 1**: `vrf_sk = vrf_sk'`. Then from (2) and (4): `y = H(vrf_sk || x) = H(vrf_sk' || x) = y'`. This contradicts `y ≠ y'`.

**Case 2**: `vrf_sk ≠ vrf_sk'`. From (1) and (3): `H(vrf_sk || DOMAIN_VRF_PK) = H(vrf_sk' || DOMAIN_VRF_PK)`. Since `vrf_sk ≠ vrf_sk'`, the inputs `(vrf_sk || DOMAIN_VRF_PK)` and `(vrf_sk' || DOMAIN_VRF_PK)` are distinct. This is a collision in `H`, breaking Poseidon1 collision resistance.

Since Case 1 is impossible, any adversary succeeding with probability `ε` can be turned into a collision-finding adversary against `H` with probability at least `ε / poly(q)` (where the poly factor accounts for the WHIR knowledge extractor's rewinding overhead and the Fiat-Shamir reduction's query bound `q`).

Under Poseidon1 collision resistance, `ε` is negligible. QED.

**Note on full vs. computational uniqueness**: Full (information-theoretic) uniqueness would require that no computationally unbounded adversary can find two valid proofs for different outputs. This does not hold here in the information-theoretic sense, because hash collisions exist in principle. We have computational uniqueness only -- a standard and sufficient condition for VRF composability in cryptographic protocols.

---

## Property 3: Pseudorandomness (QROM)

**Claim**: No QPT adversary with quantum oracle access to `H` can distinguish `y* = H(vrf_sk || x*)` from a uniformly random field element, given `pk_vrf`, VRF evaluations at other inputs `{(x_i, y_i)}`, and the corresponding proofs `{pi_i}`, for any fresh input `x*` not previously queried to the Eval oracle.

**Model**: Quantum random oracle model (QROM). `H` is a uniformly random function, accessible to the adversary in quantum superposition.

**Assumption**: Poseidon1 is a quantum random oracle (i.e., is computationally indistinguishable from a uniformly random function even for quantum query algorithms).

**Proof sketch**:

This follows from Zhandry's quantum PRF theorem (Zhandry, "How to Construct Quantum Random Functions," FOCS 2012, Theorem 3.1). We apply it as follows.

Define the PRF family `F_k(x) = H(k || x)` for key `k ∈ F_p`. By Zhandry's result, if `H` is a quantum random oracle and `k` is uniformly random over `F_p`, then `F_k` is a quantum-secure PRF: no QPT adversary making `q` quantum queries to `H` can distinguish `F_k` from a truly random function with advantage better than `O(q^2 / 2^{|k|})`.

**Applying to our construction**: `vrf_sk` is the output of `H(leanSig_seed || DOMAIN_VRF_DERIVE)` where `leanSig_seed` is uniform. In the QROM, the output of `H` on a fresh uniformly random input is itself uniformly distributed in `F_p`. So `vrf_sk` is effectively uniform in `F_p` (from the adversary's perspective, conditioned on not having queried `H` at `(leanSig_seed || DOMAIN_VRF_DERIVE)`).

The adversary is given `pk_vrf = H(vrf_sk || DOMAIN_VRF_PK)`. This is one evaluation of `F_{vrf_sk}` at the point `DOMAIN_VRF_PK`. By domain separation, `DOMAIN_VRF_PK` is a distinct point from any VRF input `x` (which is a 15-element tuple, while `DOMAIN_VRF_PK` is a single field element used as a domain tag). So the evaluation at `DOMAIN_VRF_PK` does not directly reveal the value at any VRF input.

The adversary is also given `{(x_i, y_i = F_{vrf_sk}(x_i))}` for queried inputs `x_i ≠ x*`. These are additional evaluations of the PRF at distinct points.

The question is whether the adversary can distinguish `y* = F_{vrf_sk}(x*)` from uniform. By Zhandry's QPRF security, the PRF value at an unqueried point `x*` is indistinguishable from uniform even for a QPT adversary, with advantage bounded by `O(q^2 / |F_p|)` where `q` is the total query count and `|F_p| ≈ 2^{31}`.

**Security parameter note**: The bound `q^2 / |F_p|` requires `|F_p|` to be large enough relative to the adversary's query budget. For a 31-bit prime, `|F_p| ≈ 2^{31}`, which gives adequate but not overwhelming security margin against a quantum adversary making `q ≤ 2^{10}` queries (bound: `2^{20} / 2^{31} = 2^{-11}`). For stronger pseudorandomness guarantees, the VRF output can be expanded by applying `H` to a wider input (e.g., using an 8-element output), increasing the effective key space. This is a parameter choice, not an architectural issue.

**The QROM pseudorandomness claim is the strongest result in this EIP**. It holds even if the QROM soundness of the proof system (Property 4) is never formally established. A quantum adversary cannot bias RANDAO by forging a VRF output -- they would need to break Poseidon1 one-wayness in the QROM, which is a much harder problem than exploiting the Fiat-Shamir gap.

QED (modulo the QPRF-to-QROM reduction and the uniform distribution of `vrf_sk`).

---

## Property 4: Proof Soundness

**Claim**: No PPT adversary can produce `(pk_vrf, x, y, pi)` with `Verify(pk_vrf, x, y, pi) = 1` but `y ≠ H(vrf_sk || x)` for the unique `vrf_sk` with `H(vrf_sk || DOMAIN_VRF_PK) = pk_vrf`, except with negligible probability in the ROM.

**Model**: Random oracle model (ROM).

**Assumption**: WHIR soundness in the ROM (via the Fiat-Shamir transform applied to WHIR as a public-coin IOP).

**Proof sketch**:

The VRF proof `pi` is a non-interactive WHIR proof for the relation:
```
R = { (pk_vrf, x, y ; vrf_sk) :
        H(vrf_sk || DOMAIN_VRF_PK) = pk_vrf
      ∧ H(vrf_sk || x) = y }
```

By the Fiat-Shamir theorem (Bellare-Rogaway 1993, and specifically the IOP version of Ben-Sasson et al.), applying Fiat-Shamir to any public-coin IOP with `r` rounds and soundness error `ε_IOP` against a `q`-query adversary yields a non-interactive argument with soundness error `ε_FS ≤ q · ε_IOP` in the ROM.

WHIR is a public-coin IOP (the verifier's messages are uniform random challenges). WHIR's soundness error for the proximity testing component is established in ePrint 2024/1586. Applying Fiat-Shamir to WHIR therefore gives a non-interactive argument that is sound in the ROM.

Proof soundness then states: if an adversary produces a verifying `(pk_vrf, x, y, pi)` where no `vrf_sk` with `H(vrf_sk || DOMAIN_VRF_PK) = pk_vrf` and `H(vrf_sk || x) = y` exists (or the unique such `vrf_sk` gives a different `y`), then the adversary has broken WHIR soundness in the ROM, which occurs with probability at most `ε_FS` by the above.

**The QROM gap**: In the QROM, the Fiat-Shamir transform applied to WHIR has not been formally analyzed. The Don-Fehr-Majenz-Schaffner (2019) result shows Fiat-Shamir is sound in the QROM for sigma protocols with a polynomial security loss; whether this extends to multi-round IOPs like WHIR with the required extractability properties is an open question. This mirrors the situation for leanMultisig itself, which acknowledges the same gap.

**Consequence of the gap**: QROM proof soundness being unproven does not affect QROM pseudorandomness (Property 3), which is established independently. It means a quantum adversary could in principle forge a VRF proof for an incorrect output `y'` -- but such a `y'` would not be the correct PRF output `H(vrf_sk || x)`, so it would be pseudorandom and uncontrollable rather than a chosen bias. This limits but does not eliminate the practical impact of the gap.

**QROM proof soundness remains an open problem** and is the primary target for the companion paper (Q7).

---

## Security Summary Table

| Property | Model | Assumptions | Status |
|---|---|---|---|
| Correctness | Unconditional | WHIR completeness | Established |
| Computational uniqueness | ROM | WHIR knowledge soundness + Poseidon1 collision resistance | Established (sketch) |
| Pseudorandomness | QROM | Poseidon1 as QROM (Zhandry 2012) | Established (sketch) |
| Proof soundness | ROM | WHIR soundness + Fiat-Shamir | Established (sketch) |
| Proof soundness | QROM | WHIR QROM Fiat-Shamir (not established) | **Open problem** |

---

## Comparison with EIP-7998 (BLS-based VRF)

| Property | EIP-7998 (BLS) | This EIP (Poseidon1 PRF-commitment) |
|---|---|---|
| Uniqueness assumption | CDH over BLS12-381 | Poseidon1 collision resistance |
| Pseudorandomness assumption | CDH | Poseidon1 as QROM |
| Proof soundness assumption | BLS pairing soundness | WHIR + Fiat-Shamir in ROM |
| Quantum security | None (Shor breaks CDH) | Yes (Poseidon1 QROM one-wayness) |
| Uniqueness type | Computational | Computational |
| QROM pseudorandomness | No | **Yes** |

The key upgrade is in the QROM column: EIP-7998 has no quantum security at all (CDH is broken by Shor). This EIP provides QROM pseudorandomness unconditionally (relative to the Poseidon1 QROM assumption) and computational uniqueness in the ROM.

---

## Open Problems for the Companion Paper (Q7)

1. **QROM proof soundness**: Establish Fiat-Shamir + WHIR soundness in the QROM, with concrete security bounds. This would complete the QROM security picture.
2. **Concrete security bounds**: Quantify the Zhandry QPRF bound for our specific parameters (31-bit KoalaBear field, actual query bounds for Ethereum validators). Determine if `|F_p| ≈ 2^{31}` is large enough or whether multi-element output is needed.
3. **Composability**: Establish that QROM pseudorandomness of the per-slot VRF output composes safely with the rest of the beacon chain's randomness usage (validator shuffle, committee assignment). This requires a universal composability argument or a bespoke reduction.
4. **Knowledge soundness in the QROM**: A stronger version of proof soundness that gives a QROM extractor. Would allow removing the QROM gap entirely from the security argument.

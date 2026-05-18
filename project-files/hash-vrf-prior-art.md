# Hash-Based VRF Prior Art

This file documents all relevant prior work on hash-based and symmetric-key VRFs,
with specific attention to what is broken, what is insufficient, and what techniques
carry forward to the PQ VRF EIP construction.

---

## What a VRF requires (formal definitions)

A Verifiable Random Function (VRF) is a tuple of algorithms `(KeyGen, Eval, Prove, Verify)` satisfying:

**Uniqueness**: For any public key `pk` and input `x`, there exists at most one value `y` such that `Verify(pk, x, y, pi) = 1` for some proof `pi`. (Full uniqueness: this holds for all `pk`, including adversarially chosen ones.)

**Pseudorandomness**: For any PPT adversary that does not know `sk`, the output `y = Eval(sk, x)` is computationally indistinguishable from a uniformly random value, even after seeing VRF outputs on other inputs.

**Provability** (Completeness): The honest prover can always produce a valid proof. `Verify(pk, x, Eval(sk, x), Prove(sk, x)) = 1` always.

**Soundness of proof**: No adversary can produce a valid proof for an incorrect output. Formally: it is infeasible to find `(x, y, pi)` where `Verify(pk, x, y, pi) = 1` but `y != Eval(sk, x)`.

**Key distinction -- full vs. computational uniqueness**:
- Full uniqueness: no `(pk, x, y1, pi1, y2, pi2)` with `y1 != y2` and both proofs valid, regardless of adversarial power.
- Computational uniqueness: no PPT adversary can find such a pair. Allows for negligible failure probability.
- Hash-based PRF-commitment VRFs achieve computational uniqueness (bounded by collision resistance of the hash). Full uniqueness is not achievable from a hash function without additional structure, because hash functions are not injections.

---

## Prior work: what exists and its status

### X-VRF (ESORICS 2022)

**Paper**: "Post-Quantum Verifiable Random Function from Symmetric Primitives in PoS Blockchain"
Buser, Liu, Steinfeld, Sakzad (ESORICS 2022). ePrint 2021/302.

**Construction**: Uses the XMSS signature scheme as the core primitive.
- VRF output: `y = H(XMSS.sigma, x)` where `XMSS.sigma` is the XMSS signature on input `x`.
- VRF proof: `pi = XMSS.sigma` (the signature itself is the proof).
- Uniqueness claim: relies on XMSS being a unique signature scheme.
- Blockchain-empowered statefulness: uses blockchain state to manage the stateful XMSS index.

**Status**: CRYPTOGRAPHICALLY BROKEN for its uniqueness claim.

**The break (FC 2024)**: "Short Paper: Breaking X-VRF, A Post-quantum Verifiable Random Function" (Financial Cryptography 2024).

The break exploits the non-uniqueness of WOTS+ (the one-time signature scheme inside XMSS):
- WOTS+ signing maps a message to a vector of positions `(b_1, ..., b_l)` in hash chains.
- A signature is the hash chain values at those positions.
- An adversary who sees a signature at position `b_i` can extend the hash chain to compute the value at any position `b_j > b_i` (by applying the hash function `b_j - b_i` more times).
- This allows construction of valid WOTS+ signatures for different messages from a single observed signature.
- Therefore XMSS is not a unique signature scheme.
- Therefore X-VRF does not satisfy the uniqueness property.

**Practical vs. theoretical severity**: The break is at the level of the security proof. In practice, breaking uniqueness requires finding a hash collision in the underlying hash function (because the chain extension produces a valid signature for a different message hash). This is computationally infeasible for SHA3-256. However, the formal security proof is invalidated, and relying on X-VRF for protocol security is unjustifiable.

**Key lesson**: Any VRF construction that derives uniqueness from WOTS+ or XMSS being a unique signature scheme is formally broken. This rules out a large class of straightforward XMSS-based VRF constructions.

---

### XM-VRF / Key Updatable Hash-Based VRF (ePrint 2026/052)

**Paper**: "Key Updatable Hash Based VRF" by Ghosh, Dutta, Mukhopadhyay (ePrint 2026/052, February 2026).

**Construction**: Multi-layer XMSS (HyperTree-style) to reduce key generation time and enable multiple VRF evaluations per key.
- Uses the multi-layer XMSS (MT-XMSS) structure where the top-level tree signs the roots of lower-level trees.
- The top-level root is the long-term public key.
- VRF output: derived from the multi-layer XMSS signature on the input.
- Key updatability: allows updating the key (generating a new bottom-level tree) while keeping the same long-term public key.

**Status**: Recent work, technically improved over X-VRF. Does not explicitly address the X-VRF uniqueness break.

**Insufficiency for the PQ VRF EIP**:
1. Not designed for leanSig/leanMultisig infrastructure. Uses standard XMSS, not incomparable encodings, not Poseidon2.
2. Does not produce a STARK proof of VRF evaluation. The "proof" is still the XMSS signature, not a succinct STARK.
3. The uniqueness argument is still implicitly tied to XMSS signature uniqueness, which is broken at the proof level.
4. Not benchmarked for Ethereum slot timing constraints.

---

### SL-VRF via MPC-in-the-head (Li et al., 2021)

**Paper**: "Post-Quantum VRF and its Applications in Future-Proof Blockchain System" (Li, Tan, Szalachowski, Sharma, Zhou, 2021).

**Construction**: Uses ZKBoo and ZKB++ (MPC-in-the-head ZK systems) to prove correct evaluation of a symmetric-key PRF.
- VRF output: `y = H2(sk, h)` where `h = H1(m)`.
- Proof: ZKBoo/ZKB++ proof of knowledge of `sk` such that the above holds.

**Status**: Proof-of-concept. Historically significant as first attempt.

**Insufficiency**:
1. Non-succinct: ZKBoo proofs are linear in circuit size (hundreds of KB to MB range for a PRF evaluation).
2. Not STARK-compatible. ZKBoo is MPC-in-the-head, not a STARK. Not aggregatable by leanMultisig.
3. Outdated toolchain. leanMultisig supersedes this approach entirely.

---

## The correct construction for the PQ VRF EIP

### PRF-commitment VRF

This is the approach chosen for this project (see decision-log.md, Decision 003).

**Core idea**: Derive the VRF output directly from a keyed hash function evaluation. Uniqueness comes from the determinism of the hash, not from signature uniqueness.

**Construction**:
```
KeyGen:     vrf_sk <- uniform random secret
            pk_vrf = Poseidon2(vrf_sk || DOMAIN_VRF_PK)

Eval(sk, x): y = Poseidon2(vrf_sk || x)

Prove(sk, x): pi = STARK proof of:
              (1) y = Poseidon2(vrf_sk || x)
              (2) Poseidon2(vrf_sk || DOMAIN_VRF_PK) = pk_vrf
              (Where pk_vrf is a registered public value)

Verify(pk_vrf, x, y, pi): check pi
```

**Why this is correct**:
- **Uniqueness**: `y = Poseidon2(vrf_sk || x)` is a deterministic function. For fixed `vrf_sk` and `x`, there is exactly one `y`. An adversary cannot produce two valid outputs without breaking Poseidon2 collision resistance. This is independent of WOTS+ or XMSS -- there is no signature involved in the output at all.
- **Pseudorandomness**: From Poseidon2 PRF security. Any adversary that distinguishes `y` from random must break the PRF assumption on Poseidon2.
- **Provability**: The STARK circuit is a simple two-statement claim over Poseidon2 evaluations. leanMultisig already proves Poseidon2 evaluations; this is a minor extension.

**What is NOT resolved** (see open-questions.md):
- How `vrf_sk` is committed: derived from leanSig seed, or registered as a separate key at I*.
- Exact domain separation tags and input encoding (byte-to-field-element decomposition).
- Whether the STARK is standalone or integrated into the leanMultisig aggregate proof per slot.

---

## SNARK-friendly signatures (adjacent work, not directly applicable)

### Loquat (CRYPTO 2024)

**Paper**: "Loquat: A SNARK-Friendly Post-Quantum Signature based on the Legendre PRF with Applications in Ring and Aggregate Signatures" (Zhang, Steinfeld, Esgin, Liu, Liu, Ruj -- CRYPTO 2024).

**Relevance**: Uses the Legendre PRF `f_k(x) = Legendre((x + k) mod p)` as the core primitive. SNARK-friendly because the Legendre symbol is efficiently computable in algebraic proof systems. Achieves very fast verification.

**Not applicable to this project because**:
- The Legendre PRF is not a hash function; its PQ security is conjectural (no known quantum speedup but less mature analysis than SHA3 or Poseidon2).
- It is not compatible with leanSig/leanMultisig, which use Poseidon2 over KoalaBear.
- Signature size is 46-57 KB (Python prototype numbers). Not suitable for validators.

**Note for future reference**: If the EIP paper track evolves into a more ambitious academic contribution, the Loquat/Plum line of work (Legendre PRF based VRF) could be the basis for a separate lattice-agnostic PQ VRF comparison paper. Not in scope for the current project.

---

## Summary of what carries forward

| Construction | Uniqueness mechanism | STARK-compatible | leanSig-compatible | Status |
|---|---|---|---|---|
| X-VRF (ESORICS 2022) | XMSS signature uniqueness | No | No | Broken (FC 2024) |
| XM-VRF (ePrint 2026/052) | Multi-layer XMSS signature uniqueness | No | No | Formally suspect |
| Li et al. SL-VRF (2021) | PRF determinism + ZKBoo | No | No | Non-succinct |
| PRF-commitment VRF (this project) | PRF determinism (hash collision resistance) | Yes (Poseidon2) | Yes | Chosen approach |

The lesson from the prior art is sharp: the only correct way to achieve VRF uniqueness from hash-based primitives is to use the PRF's determinism directly, not to rely on the underlying signature scheme being unique.

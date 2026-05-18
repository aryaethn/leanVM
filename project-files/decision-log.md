# Decision Log

This file records every architectural decision that has been made and closed.
Decisions are listed in chronological order.
Do not re-open a decision without a strong technical reason.
If a decision must be revisited, add a "Revisited" entry below the original.

---

## Decision 001 -- Direction: hash-based, not lattice-based

**Date**: May 2026 (initial project session)

**Decision**: The PQ VRF will be hash-based, using the leanXMSS/leanSig infrastructure, not lattice-based.

**Rationale**: The EF PQ roadmap is definitively hash-based. leanSig (ePrint 2025/055) is the chosen consensus-layer signature scheme, deployed on Devnet-4 with 10+ client teams. A lattice-based VRF would require a separate precompile, separate key infrastructure, and is misaligned with the EF's engineering direction. Vitalik's statement ("hash-based was the original proposal") confirms this is the expected direction. Alignment with leanSig is both technically correct and maximizes the probability of the EIP being adopted.

**Implications**:
- Construction must use Poseidon2 as the hash function.
- The VRF proof must be a STARK, not a lattice-based SNARK.
- The KoalaBear prime field is the natural choice for STARK arithmetic.
- Security reduces to hash function properties (one-wayness, collision resistance, PRF security), not lattice hardness.

---

## Decision 002 -- Target milestone: L*

**Date**: May 2026 (initial project session)

**Decision**: The EIP targets activation at the L* milestone (PQ attestations, real-time CL proofs, leanVM deployment).

**Rationale**: At I*, validators register PQ keys but still use BLS for attestations. EIP-7998 can continue operating at I*. At L*, BLS attestations are replaced with leanSig attestations, and BLS keys are phased out. This is the point at which EIP-7998 becomes broken. The PQ VRF EIP must activate no later than L*. Targeting L* directly keeps the migration clean.

**Implications**:
- The EIP should define behaviour in the hybrid I*-to-L* window, during which both BLS and leanSig keys are registered.
- The EIP may activate EIP-7998 in parallel until L* and supersede it at L*.

---

## Decision 003 -- VRF output derivation: PRF-commitment construction

**Date**: May 2026 (initial project session)

**Decision**: The VRF is a PRF-commitment VRF of the form `y = Poseidon2(vrf_sk || x)`, where `vrf_sk` is a secret key committed in the validator's registered public key, and `x` is the VRF input. Uniqueness holds from PRF determinism, not from XMSS or WOTS+ signature uniqueness.

**Rationale**: The X-VRF uniqueness break (FC 2024) shows that any construction that derives VRF uniqueness from WOTS+ being a unique signature scheme is cryptographically broken. The PRF-commitment approach avoids this entirely: `y = Poseidon2(vrf_sk || x)` is a deterministic function and admits exactly one valid output per (key, input) pair by definition. Uniqueness holds under collision resistance of Poseidon2. This is the simplest correct construction and is fully STARK-provable with the existing leanMultisig infrastructure.

**Implications**:
- VRF evaluation is a single Poseidon2 call (or a short hash chain, TBD based on domain separation needs).
- The VRF proof is a STARK proving knowledge of `vrf_sk` such that `commit(vrf_sk) = pk_vrf` and `y = Poseidon2(vrf_sk || x)`.
- The construction avoids any dependence on the XMSS Merkle tree structure for uniqueness.

---

## Decision 004 -- Proof system: leanMultisig STARK

**Date**: May 2026 (initial project session)

**Decision**: The VRF proof is a STARK produced by extending the leanMultisig circuit, not a separate proof system.

**Rationale**: leanMultisig already proves leanSig signature validity in a STARK over the KoalaBear field using Poseidon2. A VRF proof over the same primitive (Poseidon2) can be added as additional circuit statements within the same STARK. This avoids introducing a new proof system, a new precompile, or a new trusted setup. It also means the VRF proof can be aggregated alongside attestation signatures in the same leanVM execution, preserving the 250x compression ratio.

**Implications**:
- No new cryptographic proof system is needed.
- The EIP does not introduce a new precompile (uses the leanVM precompile already planned for L*).
- The VRF proof is not a standalone artifact; it is an additional statement in the leanMultisig aggregate proof per slot.
- This means the VRF output is verified as part of the block validity check, not as a separate transaction.

---

## Decision 005 -- Key management: derived VRF key (Option A)

**Date**: May 2026 (Session 002)

**Decision**: `vrf_sk` is derived from the leanSig seed via domain-separated Poseidon2: `vrf_sk = Poseidon2(leanSig_seed || "VRF-DOMAIN")`. No separate VRF key is registered at milestone I*.

**Rationale**: Option B's key isolation argument is weaker than it appears. In leanSig, WOTS+ keys are already derived from the same seed via ShakePRF, so the seed is already the single root of trust -- adding a separately registered `vrf_sk` would not eliminate this dependency, only introduce additional validator key management burden and a required modification to the I* key registry spec. Option A's security argument holds under standard Poseidon2 assumptions: recovering `leanSig_seed` from VRF outputs requires two sequential preimage attacks (invert `y = Poseidon2(vrf_sk || x)` to recover `vrf_sk`, then invert `vrf_sk = Poseidon2(seed || "VRF-DOMAIN")` to recover `seed`), both computationally infeasible. The STARK proof reveals no information about `vrf_sk` beyond the key commitment. Option A also keeps the EIP self-contained and avoids requiring a leanSpec key registry modification as a prerequisite.

**Verification required**: Confirm that the "VRF-DOMAIN" domain tag does not collide with any domain tag used internally in leanSig's ShakePRF or Poseidon2 calls. This must be checked against the leanEthereum/leanSig source (specifically `src/signature/generalized_xmss`) before the EIP is finalized.

**Implications**:
- The `pk_vrf` registered per validator is `Poseidon2(vrf_sk || DOMAIN_VRF_PK)` where `vrf_sk = Poseidon2(leanSig_seed || "VRF-DOMAIN")`. No new field in the validator record is needed beyond `pk_vrf` itself.
- The STARK circuit step 7 (`vrf_sk_commitment = Poseidon2(vrf_sk || DOMAIN_VRF_PK)`) gains a preceding step: the circuit also proves `vrf_sk = Poseidon2(seed || "VRF-DOMAIN")` where `seed` is the leanSig seed (which the circuit already has access to, as it derives WOTS+ keys from it).
- The VRF key registration at I* adds exactly one field to the validator record: `pk_vrf` (the key commitment). The seed itself is never registered.
- The formal security argument for uniqueness is: for a given `pk_vrf`, any valid VRF output `y` for input `x` requires knowledge of `vrf_sk` with `Poseidon2(vrf_sk || DOMAIN_VRF_PK) = pk_vrf`, and the output is uniquely determined as `Poseidon2(vrf_sk || x)` by collision resistance of Poseidon2.

---

## Decision 006 -- Hash primitive: Poseidon1 (current leanSig), with Poseidon2 as future work

**Date**: May 2026 (Session 002)

**Decision**: The VRF construction `y = Poseidon1(vrf_sk || x)` uses Poseidon1, the hash function currently implemented in leanSig (ePrint 2025/055, Rust implementation). The EIP will note that if leanSig migrates to Poseidon2 in a future version, the VRF construction carries over unchanged -- only the hash primitive is swapped, the security argument is identical, and no re-specification of the VRF protocol is required.

**Rationale**: leanSig's Rust implementation explicitly uses Poseidon1 ("using Poseidon1" per the leanSig README). The leanMultisig circuit references "degree 5 extension of KoalaBear," consistent with a Poseidon variant with alpha=5 over the KoalaBear field. Specifying Poseidon1 now ensures the EIP matches the actual implementation deployed on Devnet-4. Naming Poseidon2 as a future upgrade is forward-looking and honest: Poseidon2 has better round efficiency and is likely to be adopted, but the EIP should not get ahead of what leanSig has actually shipped. Pinning to the deployed primitive reduces friction from the EF implementation team during review.

**Pending verification (does not re-open this decision)**:
- Confirm the exact KoalaBear prime p from leanMultisig's Plonky3 field configuration. Both 2,130,706,433 (standard Plonky3) and 4,194,967,297 (prior project notes) are candidates.
- Confirm S-box exponent alpha (5 per leanMultisig README, 7 per prior project notes).
- Confirm that leanSpec's `subspecs/poseidon2/` is a distinct usage (e.g., for the Merkle tree in leanSpec state hashing) and does not contradict leanSig's Poseidon1 usage in the signing circuit.

**Implications**:
- All VRF construction formulas in the EIP spec section reference Poseidon1.
- The security considerations section notes Poseidon2 as a planned future primitive and states that migration requires no protocol change beyond updating the hash function constant.
- The domain tag `DOMAIN_VRF_INPUT` must be defined as a Poseidon1 field element constant.

---

## Decision 007 -- VRF proof architecture: standalone proof in BeaconBlockBody (Architecture A)

**Date**: May 2026 (Session 002)

**Decision**: The VRF proof is a standalone WHIR proof produced by the block proposer and included in the `BeaconBlockBody`. It is verified synchronously during `process_randao` by every node processing the block. It is NOT embedded in or deferred to the per-slot leanMultisig attestation aggregate proof.

**Rationale**: The leanMultisig aggregate proof is produced post-slot by the aggregator. Deferring VRF verification to that proof (Architecture B) would require accepting the VRF output `y` into the RANDAO mix optimistically, before correctness is established. If the proposer submits an invalid `y`, the RANDAO mix is already corrupted before the aggregate proof catches the fraud -- a security regression relative to EIP-7998's synchronous BLS verification. Architecture A preserves synchronous verification: `y` is only accepted into the RANDAO mix after the proof checks out, identical in timing to the current protocol. The VRF circuit is minimal (2 Poseidon1 calls, one field element witness), so the standalone proof is small and fast to verify. No changes to the leanMultisig aggregation circuit are required.

**Implications**:
- A new, dedicated VRF circuit must be specified and implemented, using the same Poseidon1 and KoalaBear primitives as leanMultisig. The circuit proves: knowledge of `vrf_sk` such that `Poseidon1(vrf_sk || DOMAIN_VRF_PK) = pk_vrf` and `Poseidon1(vrf_sk || x) = y`.
- The `BeaconBlockBody` gains two new fields: `vrf_output: Bytes32` (the field element `y`, serialized) and `vrf_proof: VRFProof` (the standalone WHIR proof).
- `process_randao` is modified to verify `vrf_proof` against `(pk_vrf, x, vrf_output)` before accepting `vrf_output` into the RANDAO mix.
- The block proposer runs the VRF prover locally. Proving time is expected to be well under 1 second given the minimal circuit size, but must be benchmarked on real hardware (M2 MacBook as the reference device) before the ethresear.ch post is written.
- Proof size is expected in the 10-50 KB range (versus 130-355 KB for the full XMSS aggregate). Must be benchmarked concretely.
- The leanMultisig attestation aggregation circuit is unchanged by this EIP.

**Benchmarking required before ethresear.ch post**:
- Implement the VRF circuit in Rust using leanMultisig's Plonky3/WHIR infrastructure.
- Measure: proving time on M2 MacBook (proposer cost), proof size (BeaconBlockBody overhead), and verification time (node cost per block).
- These numbers are essential for the EIP's security considerations section and for the ethresear.ch post to be credible.

---

## Decision 008 -- Security model: QROM pseudorandomness, ROM uniqueness and soundness, QROM soundness as conjecture

**Date**: May 2026 (Session 002)

**Decision**: The EIP claims the following security properties, in the stated models, under the stated assumptions:

| Property | Model | Assumptions |
|---|---|---|
| Correctness | Unconditional | WHIR completeness |
| Computational uniqueness | ROM | WHIR knowledge soundness (Fiat-Shamir + WHIR) + Poseidon1 collision resistance |
| Pseudorandomness | QROM | Poseidon1 as a quantum random oracle (Zhandry 2012 QPRF) |
| Proof soundness | ROM | WHIR soundness (Fiat-Shamir + WHIR) |
| Proof soundness | QROM | Open problem -- stated as a conjecture, consistent with leanMultisig's own position |

**Rationale**: The prior Q4 recommendation was to claim pseudorandomness in the ROM only and treat all QROM properties as conjectures. This is overly conservative in one specific place. The QROM gap is not uniform across all VRF properties -- it lives only in proof soundness (Fiat-Shamir + WHIR in the QROM). Pseudorandomness is achievable in the QROM via Zhandry's 2012 quantum PRF result: `H(vrf_sk || x)` is a quantum-secure PRF when `vrf_sk` is effectively uniform and `H` is a quantum random oracle, which is precisely our construction. This distinction matters: it means the VRF output is quantum-secure regardless of whether the QROM soundness of WHIR + Fiat-Shamir is ever established. A quantum adversary cannot bias RANDAO by exploiting the Fiat-Shamir gap -- they would need to break Poseidon1 one-wayness in the QROM instead.

**Implications**:
- The EIP Security Considerations section explicitly separates the four properties and their models.
- The QROM pseudorandomness claim is the EIP's strongest result and should be highlighted in the ethresear.ch post.
- The QROM proof soundness gap is noted as an open problem and flagged as the companion paper's primary theoretical contribution (if Q7 is pursued).
- The full game-based security argument sketches are in `security-proofs.md`.

---

## Decision 009 -- Transition mechanics: activate at I* in parallel with EIP-7998 (Option B), three-phase state machine

**Date**: May 2026 (Session 002)

**Decision**: The PQ VRF EIP activates at milestone I* in parallel with EIP-7998, not at L* alone (Option A is rejected). The `process_randao` function operates in three distinct phases defined by milestone activation epochs.

**Rationale**: Option A (L*-only activation) would leave RANDAO quantum-vulnerable until L*, contradicting the fourth value proposition committed to in Q6's ethresear.ch framing ("quantum threat mitigation earlier than L*"). Option B delivers quantum-resistant RANDAO from I* onwards while BLS attestations are still running, because the PQ VRF output is mixed into RANDAO from I*. Additionally, Option B gives the PQ VRF live mainnet exercise during the hybrid phase, so any implementation bugs surface while the BLS path still provides a valid fallback. The L* cut then becomes a simple removal of the BLS leg rather than a trust-the-new-system-or-nothing hard switch. The additional spec complexity is modest: one extra field in `BeaconBlockBody` from I* onwards and a three-branch `process_randao`.

**The three-phase state machine**:

*Phase 0 -- Before I*:*
EIP-7998 behavior unchanged.

*Phase 1 -- I* to L* (hybrid):*
`BeaconBlockBody` contains both `randao_reveal: BLSSignature` (EIP-7998) and `pq_vrf_output: Bytes32`, `pq_vrf_proof: VRFProof` (this EIP).

```python
def process_randao(state, body):
    epoch = get_current_epoch(state)
    proposer = state.validators[get_beacon_proposer_index(state)]

    # BLS path (EIP-7998, runs until L*)
    randao_data = RandaoRevealData(
        slot=state.slot,
        prev_epoch_randao_mix=get_randao_mix(state, epoch - 1)
    )
    assert bls.Verify(
        proposer.bls_pubkey,
        compute_signing_root(randao_data, DOMAIN_RANDAO),
        body.randao_reveal
    )
    bls_contribution = hash(body.randao_reveal)           # Bytes32

    # PQ VRF path (this EIP, active from I*)
    x = encode_vrf_input(state.slot, get_randao_mix(state, epoch - 1))
    assert pq_vrf_verify(proposer.pk_vrf, x, body.pq_vrf_output, body.pq_vrf_proof)
    pq_contribution = serialize_field_element(body.pq_vrf_output)  # Bytes32

    # XOR both contributions into the mix
    mix = xor(get_randao_mix(state, epoch),
              xor(bls_contribution, pq_contribution))
    state.randao_mixes[epoch % EPOCHS_PER_HISTORICAL_VECTOR] = mix
```

*Phase 2 -- L* onwards:*
`randao_reveal` removed from `BeaconBlockBody`. BLS path removed from `process_randao`.

```python
def process_randao(state, body):
    epoch = get_current_epoch(state)
    proposer = state.validators[get_beacon_proposer_index(state)]

    x = encode_vrf_input(state.slot, get_randao_mix(state, epoch - 1))
    assert pq_vrf_verify(proposer.pk_vrf, x, body.pq_vrf_output, body.pq_vrf_proof)

    mix = xor(get_randao_mix(state, epoch),
              serialize_field_element(body.pq_vrf_output))
    state.randao_mixes[epoch % EPOCHS_PER_HISTORICAL_VECTOR] = mix
```

**Serialization of `pq_vrf_output`**: The VRF output `y ∈ F_p` is serialized as a `Bytes32` little-endian integer (zero-padded in the high bytes, since `p < 2^32`). No additional SHA2 hashing is applied -- `y` is already the output of a cryptographic hash function (Poseidon1) and is pseudorandom by construction.

**`pk_vrf` registration at I***: Validators compute `pk_vrf = Poseidon1(vrf_sk || DOMAIN_VRF_PK)` at I* registration time (no additional ceremony, derived from the leanSig seed already being registered). The I* validator record gains one field: `pk_vrf: Bytes32`.

**Block validity**: The PQ VRF fields (`pq_vrf_output`, `pq_vrf_proof`) are mandatory from I* with no grace period. A block missing either field in Phase 1 or Phase 2 is invalid. Clients must upgrade before the I* activation epoch.

**Relationship to EIP-7998**: This EIP does not break EIP-7998. EIP-7998 runs unmodified from its activation until I*. From I* to L*, both EIPs operate in parallel. At L*, this EIP supersedes EIP-7998. The EIP header will declare: "Supersedes EIP-7998 at milestone L*. Compatible with EIP-7998 from I* to L*."

**Implications**:
- `BeaconBlockBody` changes: add `pq_vrf_output: Bytes32` and `pq_vrf_proof: VRFProof` from I*; remove `randao_reveal` at L*.
- Validator record changes: add `pk_vrf: Bytes32` at I*.
- `process_randao` has three branches: pre-I* (EIP-7998), I*-to-L* (hybrid XOR), post-L* (PQ only).
- The security argument for the hybrid phase: if either VRF is secure, the combined RANDAO mix is pseudorandom. A quantum adversary who breaks BLS can bias the BLS contribution but not the PQ contribution. The XOR of a pseudorandom value with any other value is pseudorandom. RANDAO is therefore quantum-resistant from I* onwards.

---

## Decision 010 -- Implementation parameters: confirmed from leanMultisig source

**Date**: 2026-05-18 (Session 003)

**Decision**: The following parameters are confirmed from direct source inspection of `leanMultisig` at commit `5a5e10dd` and recorded in `vrf/FINDINGS.md`. They are now locked for the EIP specification.

| Parameter | Confirmed value |
|-----------|----------------|
| KoalaBear prime `p` | `2^31 - 2^24 + 1 = 2,130,706,433 = 0x7f000001` |
| Poseidon S-box alpha | `3` (not 5 or 7) — `InjectiveMonomial<3>`, `gcd(3, p-1) = 1` ✓ |
| Poseidon width | 16 |
| Full rounds `Rf` | 8 |
| Partial rounds `Rp` | 20 |
| `poseidon16_compress` output | `[KoalaBear; 8]` — Davies-Meyer, first 8 elements |
| `DOMAIN_VRF_INPUT` | `p - 1 = 2,130,706,432 = 0x7f000000` |
| `DOMAIN_VRF_PK` | `p - 2 = 2,130,706,431 = 0x7effffff` |
| `DOMAIN_VRF_DERIVE` | `p - 3 = 2,130,706,430 = 0x7efffffe` |
| Minimum Rust toolchain | `1.88.0` (required for `let_chains` stabilisation used in `lean_vm`) |

**Rationale**: Direct source read of `crates/backend/koala-bear/src/poseidon1_koalabear_16.rs` and `crates/lean_vm/src/core/types.rs`. Prior project notes had `p = 4,194,967,297` and `alpha = 7` — both were wrong. The corrected values are now in `FINDINGS.md` and all VRF source files use them.

**Note on Zeroize**: `KoalaBear` does not implement the `zeroize::Zeroize` trait, so `VrfSecretKey` cannot use `#[derive(Zeroize, ZeroizeOnDrop)]`. The implementation uses a manual `impl Zeroize` via unsafe byte-slice volatile writes and a manual `impl Drop`. See `vrf/src/key.rs`.

**Implications**:
- The EIP spec section must reference `p = 2^31 - 2^24 + 1` explicitly.
- The EIP must specify `poseidon16_compress` as Davies-Meyer with S-box degree 3.
- The domain tags `p-1`, `p-2`, `p-3` are safe: they exceed `2^24 - 1` (max 3-byte pack value) and do not collide with any leanSig or leanMultisig internal constant. Full collision analysis in `vrf/FINDINGS.md §0e`.

---

*Decisions 001-010 are closed. Open questions Q6-Q7 remain (EIP numbering, companion paper). See `open-questions.md`.*

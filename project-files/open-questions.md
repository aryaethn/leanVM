# Open Questions

Questions are listed in the order they should be resolved.
Each question has context explaining why it matters and what considerations are in play.
When a question is resolved, move it to `decision-log.md` and mark it here as CLOSED with a pointer.

---

## Q1 -- Key management: derived vs. separate VRF key -- CLOSED

**Resolved**: Session 002, May 2026. See Decision 005 in `decision-log.md`.

**Decision**: Option A. `vrf_sk = Poseidon2(leanSig_seed || "VRF-DOMAIN")`. Derived key, no separate registration.

**Pending verification**: Confirm "VRF-DOMAIN" tag does not collide with leanSig internal domain tags (check leanEthereum/leanSig source).

---

## Q2 -- VRF input encoding -- CLOSED

**Resolved**: Session 003, 2026-05-18. See Decision 010 in `decision-log.md`.

**Full resolution**: Both blocking items are confirmed from leanMultisig source (`vrf/FINDINGS.md`):
- KoalaBear prime: `p = 2^31 - 2^24 + 1 = 2,130,706,433` (standard Plonky3).
- Domain tags: `DOMAIN_VRF_INPUT = p-1`, `DOMAIN_VRF_PK = p-2`, `DOMAIN_VRF_DERIVE = p-3`. No collision with leanSig tweaks (0x00/0x01/0x02) or leanMultisig SNARK domain sep (max 2,063,844,858 < p-3).

**Summary of what was decided**: The VRF input is `(slot, prev_epoch_randao_mix)` encoded as 15 KoalaBear field elements using 3-bytes-per-FE little-endian packing: `[DOMAIN_VRF_INPUT, slot_e0, slot_e1, slot_e2, mix_e0, ..., mix_e10]`. The encoding is injective and safe because the max 3-byte value `2^24 - 1 = 16,777,215 < p-3`, so no packed byte value can equal any domain tag.

**Implemented in**: `vrf/src/input.rs` (`pack_bytes_3`, `encode_vrf_input`).

---

## Q-Poseidon -- Hash function variant, field prime, and S-box exponent -- RESOLVED

**Resolved**: Session 002, May 2026. See Decision 006 in `decision-log.md`.

**Decision**: The EIP specifies Poseidon1 (as currently used in leanSig) as the hash function for the VRF construction. Poseidon2 is noted as a future upgrade path if leanSig migrates to it. The exact KoalaBear prime and alpha must be read from leanMultisig source before the EIP is finalized, but the Poseidon variant choice is closed.

---

---

## Q3 -- VRF proof scope and aggregation -- CLOSED

**Resolved**: Session 002, May 2026. See Decision 007 in `decision-log.md`.

**Decision**: Architecture A. Standalone WHIR proof in `BeaconBlockBody`, produced by the block proposer, verified synchronously during `process_randao`. No changes to leanMultisig's attestation aggregation circuit.

**Pending (benchmarking, does not re-open this decision)**:
- VRF circuit proof size (expected 10-50 KB).
- Proving time on M2 MacBook (proposer cost).
- Verification time per block (node cost).
- These must be measured before the ethresear.ch post is written.

---

## Q4 -- Security model and properties to claim -- CLOSED

**Resolved**: Session 002, May 2026. See Decision 008 in `decision-log.md`.

**Summary**: Correctness unconditional; computational uniqueness in the ROM; pseudorandomness in the QROM (Zhandry 2012 QPRF); proof soundness in the ROM; QROM proof soundness is an open problem. The QROM gap lives only in proof soundness, not in pseudorandomness -- this is the key correction to the prior recommendation.

**Full proof sketches**: see `security-proofs.md`.

---

## Q5 -- Transition mechanics and backwards compatibility with EIP-7998 -- CLOSED

**Resolved**: Session 002, May 2026. See Decision 009 in `decision-log.md`.

**Decision**: Option B. Activate at I* in parallel with EIP-7998. Three-phase `process_randao`: pre-I* (EIP-7998 only), I*-to-L* (hybrid XOR of both VRF outputs), L*-onwards (PQ VRF only). The `pk_vrf` field is added to the I* validator record. Both `pq_vrf_output` and `pq_vrf_proof` are mandatory in `BeaconBlockBody` from I*. This EIP supersedes EIP-7998 at L* and is compatible with it from I* to L*.

---

## Q6 -- EIP numbering and ethresear.ch post strategy

**Priority**: Resolve last, after construction is finalized.

**The question**: What is the EIP title, number, and what is the structure of the ethresear.ch post?

**On numbering**: EIP numbers are assigned when a PR is opened to ethereum/EIPs. The number is not chosen in advance. Tentative working title: "Post-Quantum RANDAO VRF using leanSig-derived key."

**On the ethresear.ch post**:
- Should be posted before the EIP PR is opened, to gather feedback.
- Must be tagged to the EIP-7998 discussion thread.
- Should explicitly reference the EF PQ roadmap and leanSig, to make the alignment clear.
- Should propose the construction at a level of detail sufficient for a cryptographer to evaluate it, without being a full spec.
- Should invite the EF PQ team (Justin Drake, Dmitry Khovratovich, Benedikt Wagner, Will Corcoran) to comment.
- Should note that the author is co-author of EIP-7998.

**Framing decided (Session 002)**: The post should NOT open with "here is a new VRF." It should open with "RANDAO breaks at L* -- here is the minimal fix that also preserves and strengthens the EIP-7998 VRF property, at near-zero cost." The four concrete claims to lead with, in order:

1. **Necessary**: At L*, BLS keys are retired. The current `randao_reveal` mechanism fails entirely. This EIP is not an optional enhancement -- it is a required migration.
2. **Cheap**: The construction adds 2-3 Poseidon calls to the existing leanMultisig circuit. No new precompile, no new proof system, no additional validator key management burden. The proposer's marginal cost is one hash call (sub-millisecond).
3. **Stronger than the BLS status quo**: PRF-commitment uniqueness (from Poseidon collision resistance) is a cleaner and more direct argument than BLS uniqueness (from CDH). The construction avoids the X-VRF uniqueness flaw (FC 2024) by design.
4. **Quantum threat mitigation earlier than L***: BLS public keys are already on-chain. A CRQC can recover any validator's BLS key today, enabling full RANDAO manipulation. The PQ VRF migrates RANDAO's security to hash-based security from the moment I* activates -- not just at L*.

The post should close by inviting review of the security argument (pseudorandomness from PRF security of Poseidon; uniqueness from collision resistance) and the leanMultisig circuit extension, before the EIP is formally submitted.

---

## Q7 -- Companion academic paper (optional)

**Priority**: Decide after ethresear.ch post is received and the EIP is in good shape.

**The question**: Is a companion academic paper the right next step after the EIP, and if so, what is the venue and what additional contribution does the paper make beyond the EIP?

**Current thinking**: The EIP is the primary deliverable. A paper formalizing the QROM security proof and providing benchmarks on M2 hardware would be a natural extension, targeting FC 2027 or IEEE S&P 2027. The paper's novel contribution beyond the EIP would be the formal security reduction and the concrete performance numbers for leanMultisig with the VRF extension.

**This question does not block EIP progress.**

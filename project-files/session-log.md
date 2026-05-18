# Session Log

Each session entry records: date, what was discussed, what was decided, and the next steps.

---

## Session 001 -- Project genesis and direction setting

**Date**: May 2026
**Context**: This was a long exploratory session that surveyed the entire landscape before the project was scoped. The session covered:
- Initial idea: lattice-based VRF with succinct ZK proof (ePrint 2026/721 direction)
- Novelty assessment: the combination of MLWE VRF + publicly-verifiable succinct proof + on-chain optimization is genuinely novel, but LUNA (CCS 2024) is DV only, and lattice verification is ~10x slower than hash-based (Orthus, ePrint 2026/398)
- EF PQ roadmap deep dive: confirmed that the EF direction is definitively hash-based (leanXMSS), not lattice-based
- Hash-based VRF landscape: X-VRF (ESORICS 2022) was broken at FC 2024; XM-VRF (2026/052) is XMSS-based and not leanSig-compatible; PRF-commitment VRF is the correct approach
- EIP-7998 confirmed as real (August 2025 draft by Alberto La Rocca and Aryaethn); uses BLS; becomes obsolete at L*
- Vitalik's statement: "hash-based was the original proposal"

**Decisions made**:
- Decision 001: hash-based, not lattice-based
- Decision 002: target milestone L*
- Decision 003: PRF-commitment VRF (Poseidon2-based)
- Decision 004: leanMultisig STARK as the proof system

**Contribution strategy decided**:
1. Primary: Draft the PQ successor EIP to EIP-7998
2. Secondary: Resolve one or two leanSpec open issues to establish community presence
3. Stretch: Academic paper formalizing security proof (FC 2027 target)

**Action items from this session**:
- [ ] Clone leanSpec and read the 7 open "help wanted" issues
- [ ] Read ePrint 2025/055 (leanSig) in full, especially the key derivation section
- [ ] Read leanMultisig README and circuit description
- [ ] Benchmark leanMultisig on M2 MacBook
- [ ] Resolve Q1 (key management: derived vs. separate VRF key) -- this is the first unblocking question

**Files created in this session**:
- SYSTEM_PROMPT.md
- project-charter.md
- decision-log.md
- open-questions.md
- eip-7998.md
- ef-pq-roadmap.md
- hash-vrf-prior-art.md
- technical-background.md
- session-log.md (this file)

---

## Session 002 -- Key management decision; Q1 closed

**Date**: May 2026

**What was done**:
- Reviewed full project state: 4 closed decisions, 7 open questions.
- Analyzed Q1 (derived vs. separate VRF key) on the basis of existing leanSig key derivation documentation and the security argument for Option A.
- Closed Q1: derived key selected (Decision 005).

**Decisions made**:
- Decision 005: `vrf_sk = Poseidon2(leanSig_seed || "VRF-DOMAIN")`. No separate key registration required at I*.

**Decisions made**:
- Decision 005: derived VRF key (Poseidon1(seed || "VRF-DOMAIN"))
- Decision 006: Poseidon1 as hash primitive, Poseidon2 noted as future upgrade
- Decision 007: Architecture A -- standalone WHIR proof in BeaconBlockBody, synchronous verification in process_randao

**Questions closed this session**: Q1, Q3, Q-Poseidon. Q2 partially resolved.

**Decisions made this session (full list)**:
- Decision 005: derived VRF key -- Poseidon1(seed || "VRF-DOMAIN")
- Decision 006: Poseidon1 as hash primitive, Poseidon2 as future upgrade
- Decision 007: Architecture A -- standalone WHIR proof in BeaconBlockBody, synchronous verification
- Decision 008: QROM pseudorandomness (Zhandry 2012); ROM uniqueness and soundness; QROM soundness open
- Decision 009: Option B transition -- activate at I*, three-phase process_randao, supersede EIP-7998 at L*

**Questions closed this session**: Q1, Q3, Q4, Q5, Q-Poseidon. Q2 partially resolved.

**Files created**: `security-proofs.md` (formal game-based sketches for all four VRF properties).

**Action items -- immediate (required before ethresear.ch post)**:
- [ ] Confirm KoalaBear prime p and S-box exponent alpha from leanMultisig Plonky3 source (unblocks Q2 full closure and EIP spec)
- [ ] Confirm "VRF-DOMAIN", "DOMAIN_VRF_PK", "DOMAIN_VRF_DERIVE" tags do not collide with leanSig internal domain tags
- [ ] Implement VRF circuit in Rust using leanMultisig's Plonky3/WHIR infrastructure
- [ ] Benchmark on M2 MacBook: proving time (proposer cost), proof size (BeaconBlockBody overhead), verification time (node cost per block)

**Action items -- before EIP PR is opened**:
- [ ] Write ethresear.ch post draft (framing decided in Q6; content now fully specified)
- [ ] Decide on Q7: companion academic paper (FC 2027 target; QROM soundness of WHIR+Fiat-Shamir as primary contribution)

**Also discussed in this session (leanSpec issues)**:
- Read all 8 open leanSpec issues. All previously targeted issues (per Session 001 action item) had been closed by other contributors before we got to them.
- Pivoted to EIP work: Q2 (VRF input encoding) and technical background corrections.

**Research findings (leanMultisig/leanSig source)**:
- Proof system is WHIR/SuperSpartan/Logup (multilinear), NOT FRI-based STARK. technical-background.md corrected.
- leanSig uses Poseidon1 per README, not Poseidon2. Discrepancy flagged as Q-Poseidon. EIP cryptographic specification is blocked on resolving this.
- S-box exponent appears to be alpha=5, not alpha=7. Needs source confirmation.
- Proven security is 123 bits, not 128.
- KoalaBear prime in our notes (p = 4,194,967,297) may be wrong; standard Plonky3 KoalaBear is p = 2,130,706,433.
- Performance benchmarks are from M4 Max (CPU), not M2.

**Q2 partially resolved**: VRF input = (slot, prev_epoch_randao_mix) as 15 field elements using 3-byte/24-bit packing, little-endian. No hash_tree_root. Full closure blocked on Q-Poseidon.

**New open question added**: Q-Poseidon (hash variant, prime, S-box exponent). See open-questions.md.

**Q4 resolved (Session 002, continued)**:
- Decision 008: QROM pseudorandomness established via Zhandry 2012 QPRF; ROM uniqueness and soundness; QROM soundness is open problem.
- Key correction to prior Q4 framing: the QROM gap lives only in proof soundness, not in pseudorandomness. These are independent.
- `security-proofs.md` created with formal game-based sketches for all four properties, a comparison table vs. EIP-7998, and a list of open problems for the companion paper.

**Q5 resolved (Session 002, continued)**:
- Decision 009: Option B transition -- activate at I* alongside EIP-7998, three-phase process_randao (pre-I*, hybrid I*-to-L*, post-L*), supersede at L*.
- Hybrid phase XORs both BLS and PQ VRF contributions: `mix = xor(prev_mix, xor(bls_contribution, pq_contribution))`.
- This delivers quantum-resistant RANDAO entropy from I* rather than waiting until L*.
- process_randao pseudocode written and recorded in decision-log.md.

**Implementation prompt completed (Session 002, final)**:
- `claude-code-impl-prompt.md` written at `/Users/aria/Desktop/PQ VRF EIP/claude-code-impl-prompt.md`.
- 8-step thorough guide for Claude Code: Step 0 (preliminary source investigation) → Steps 1-5 (VRF modules: key, input encoding, eval, circuit, proof/verify) → Step 6 (tests: correctness, uniqueness, known-answer vectors) → Step 7 (benchmarks) → Step 8 (crate structure).
- Circuit relation: `R_VRF = {(pk_vrf, slot, randao_mix, y ; vrf_sk) : Poseidon1(vrf_sk || DOMAIN_VRF_PK) = pk_vrf AND Poseidon1(vrf_sk || encode_vrf_input(slot, randao_mix)) = y}`.
- Prompt instructs Claude Code to first produce FINDINGS.md (confirms prime, alpha, variant, domain tags, circuit interface) before writing any code, then produce BENCHMARK_RESULTS.md after implementation.

---

## Session 003 -- Full VRF implementation

**Date**: 2026-05-18

**What was done**:
- Answered architectural question: leanMultisig is required (it is the entire crypto backend — KoalaBear, Poseidon, WHIR, zkVM, prover).
- Ran Step 0 investigation and produced `vrf/FINDINGS.md` confirming all implementation parameters.
- Implemented all VRF source files:
  - `vrf/src/key.rs` — `VrfSecretKey`, `VrfPublicKey`, domain constants (`DOMAIN_VRF_INPUT = p-1`, `DOMAIN_VRF_PK = p-2`, `DOMAIN_VRF_DERIVE = p-3`)
  - `vrf/src/input.rs` — `pack_bytes_3`, `encode_vrf_input`
  - `vrf/src/eval.rs` — `vrf_eval`, `VrfOutput`
  - `vrf/src/circuit.rs` — `get_vrf_bytecode()` (OnceLock + include_dir)
  - `vrf/zkdsl/vrf.py` — two-Poseidon16 zkDSL circuit
  - `vrf/src/proof.rs` — `vrf_prove`, `vrf_verify`
  - `vrf/src/error.rs` — `VrfError`
  - `vrf/src/lib.rs` — public re-exports
  - `vrf/tests/{correctness,uniqueness,kat}.rs` — integration tests
  - `vrf/benches/vrf_bench.rs` — Criterion benchmarks
- Created `leanMultisig/rust-toolchain.toml` pinning Rust `1.88.0` (required for `let_chains` which is used in `lean_vm`).
- Cloned fork `https://github.com/aryaethn/leanEthereumPostQuantumVRF` and pushed all new files.

**Key technical findings from source investigation (`vrf/FINDINGS.md`)**:
- KoalaBear prime: `p = 2^31 - 2^24 + 1 = 0x7f000001` (prior notes had wrong value `4,194,967,297`)
- Poseidon S-box: alpha = **3** (not 5 or 7 as prior notes said)
- `poseidon16_compress` returns `[KoalaBear; 8]` via Davies-Meyer
- leanSig domain tags (0x00, 0x01, 0x02) do not collide with our `p-1`, `p-2`, `p-3` constants
- `KoalaBear` does not implement `Zeroize` — `VrfSecretKey` uses a manual `impl Zeroize` with unsafe volatile byte writes

**Decisions made**: Decision 010 (confirmed implementation parameters from source).

**Questions closed**: Q2 fully (prime and domain tags now confirmed). Q2 was previously only partially resolved.

**Files written this session**:
- `leanMultisig/vrf/FINDINGS.md`
- `leanMultisig/vrf/src/{key,input,eval,circuit,proof,error,lib}.rs`
- `leanMultisig/vrf/zkdsl/vrf.py`
- `leanMultisig/vrf/tests/{correctness,uniqueness,kat}.rs`
- `leanMultisig/vrf/benches/vrf_bench.rs`
- `leanMultisig/rust-toolchain.toml`
- Updated `leanMultisig/vrf/Cargo.toml` (added `include_dir`, `lean_compiler`, `lean_vm`, `lean_prover` deps)

**Pending (required before ethresear.ch post)**:
- [ ] Run `cargo test -p vrf` (requires 1.88.0 toolchain download, may need retries due to network timeouts)
- [ ] Fill in KAT hardcoded values in `tests/kat.rs` after first successful test run
- [ ] Run benchmarks and fill in `vrf/BENCHMARK_RESULTS.md`
- [ ] Run `cargo clippy -p vrf -- -D warnings`

---

*Future sessions to be logged here.*

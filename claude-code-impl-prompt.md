# Implementation Prompt: Post-Quantum VRF for Ethereum RANDAO

You are implementing a post-quantum Verifiable Random Function (VRF) for Ethereum's RANDAO mechanism. This implementation is the reference code for a real EIP (Ethereum Improvement Proposal) that will be submitted to the ethereum/EIPs repository and proposed on ethresear.ch. The code must be production-quality. It must not be a toy or a prototype.

Read this entire prompt before writing a single line of code.

---

## What you are building

The Ethereum Foundation's post-quantum roadmap replaces BLS validator signatures with leanXMSS (hash-based) signatures at milestone L*. This breaks the existing RANDAO VRF (EIP-7998), which depends on BLS keys. This implementation provides the replacement: a PRF-commitment VRF built on top of leanSig's infrastructure, provable in a WHIR-based proof system.

The construction is:

```
vrf_sk  = Poseidon1(leanSig_seed || DOMAIN_VRF_DERIVE)
pk_vrf  = Poseidon1(vrf_sk || DOMAIN_VRF_PK)
y       = Poseidon1(vrf_sk || encode(slot, randao_mix))   // VRF output
pi      = WHIR_Prove(witness: vrf_sk,
                     statement: Poseidon1(vrf_sk || DOMAIN_VRF_PK) = pk_vrf
                             AND Poseidon1(vrf_sk || encode(slot, randao_mix)) = y)
```

Uniqueness: from Poseidon1 collision resistance (no chain extension attack, unlike XMSS-based constructions).
Pseudorandomness: in the QROM via Zhandry 2012 quantum PRF.
Proof soundness: from WHIR + Fiat-Shamir in the ROM.

---

## Repository setup

The primary reference implementation is [leanEthereum/leanMultisig](https://github.com/leanEthereum/leanMultisig). Your implementation must live inside this repository (as a new crate or module), reusing its existing Poseidon1 and WHIR infrastructure. Do not introduce new cryptographic dependencies.

Secondary reference: [leanEthereum/leanSig](https://github.com/leanEthereum/leanSig) for the key derivation conventions and domain separation tags used internally.

```bash
git clone https://github.com/leanEthereum/leanMultisig
cd leanMultisig
cargo build --release
cargo test
```

Confirm the build passes before writing any new code. Rust nightly is required (check `.cargo/config.toml` or `rust-toolchain.toml` in the repo).

---

## Step 0: Preliminary investigation (do this first, report findings before implementing)

Before writing any VRF code, read the existing source and answer all of the following questions precisely. Record your findings in a file named `vrf/FINDINGS.md` in the repository root.

### 0a. KoalaBear prime

Locate the field definition used in leanMultisig's Plonky3 configuration. The prime is either:
- `p = 2^31 - 2^24 + 1 = 2_130_706_433` (standard Plonky3 KoalaBear)
- `p = 125 * 2^25 + 1 = 4_194_967_297` (alternative)

Find the actual constant in the Plonky3 crate used by leanMultisig. Search for `KoalaBear`, `BabyBear`, `MOD`, or `P` in the field definition files. Record the exact prime and its type alias.

### 0b. Poseidon S-box exponent (alpha)

Find the Poseidon permutation configuration. The exponent is either alpha=5 or alpha=7. Search for `alpha`, `sbox`, `d`, or `DEGREE` in the Poseidon configuration. Confirm `gcd(alpha, p-1) = 1` for the prime you found in 0a. Record the exact exponent.

### 0c. Poseidon variant: Poseidon1 vs Poseidon2

Confirm which variant leanMultisig uses internally. Key differences:
- Poseidon1: full S-box applied to all state elements in partial rounds
- Poseidon2: S-box applied to only the first state element in partial rounds, with a different MDS structure

Record the exact round structure (number of full rounds `Rf`, number of partial rounds `Rp`, state width `t`) used in leanMultisig's XMSS verification circuit.

### 0d. Message encoding convention

Find how leanMultisig encodes external byte inputs into field elements. Look in the circuit code for any existing encoding of `Slot`, `Bytes32`, or external data into `F_p` elements. If such an encoding exists, record it. If it does not exist (no external byte input is currently encoded), record that too.

### 0e. Domain separation convention

Clone leanEthereum/leanSig and search for `DOMAIN`, `domain`, `tag`, or hardcoded field element constants used to distinguish different hash calls (WOTS+ chains, tree nodes, key derivation, etc.). List every domain tag you find. Your VRF domain tags must not collide with any of these.

Proposed VRF domain tags (verify no collision):
- `DOMAIN_VRF_DERIVE` -- for deriving `vrf_sk` from the leanSig seed
- `DOMAIN_VRF_PK` -- for the key commitment `pk_vrf`
- `DOMAIN_VRF_INPUT` -- as the first element of the encoded VRF input

If any proposed tag collides, propose alternatives and document the choice.

### 0f. Existing circuit interface

Find how new circuit statements are added to leanMultisig. Look at how the XMSS verification is structured (as an AIR, as a Plonky3 constraint system, or as a SuperSpartan relation). Identify the interface your VRF circuit must implement to be provable with WHIR. Record the trait or struct you must implement.

---

## Step 1: VRF key derivation module

Create `vrf/src/key.rs`.

```rust
use crate::field::KoalaBearField;  // use whatever the actual field type is

/// Domain separation constants. Values to be finalized after Step 0e.
/// Each is a field element distinct from all leanSig internal domain tags.
pub const DOMAIN_VRF_DERIVE: KoalaBearField = /* TBD after Step 0e */;
pub const DOMAIN_VRF_PK: KoalaBearField     = /* TBD after Step 0e */;
pub const DOMAIN_VRF_INPUT: KoalaBearField  = /* TBD after Step 0e */;

/// A VRF secret key. One field element derived from the leanSig seed.
#[derive(Clone, Zeroize, ZeroizeOnDrop)]
pub struct VrfSecretKey(KoalaBearField);

/// A VRF public key commitment. One field element: Poseidon1(vrf_sk || DOMAIN_VRF_PK).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VrfPublicKey(KoalaBearField);

impl VrfSecretKey {
    /// Derive vrf_sk from a 32-byte leanSig seed.
    /// vrf_sk = Poseidon1(seed_as_field_elements || DOMAIN_VRF_DERIVE)
    /// The seed bytes are encoded using the 3-bytes-per-field-element convention (see encode_bytes).
    pub fn from_leansig_seed(seed: &[u8; 32]) -> Self { ... }

    /// Compute the public key commitment.
    /// pk_vrf = Poseidon1(vrf_sk || DOMAIN_VRF_PK)
    pub fn public_key(&self) -> VrfPublicKey { ... }
}
```

Requirements:
- Use `Zeroize` and `ZeroizeOnDrop` on `VrfSecretKey`. The secret key must not linger in memory.
- The derivation must use the same Poseidon1 instance as the rest of leanMultisig. Do not instantiate a separate Poseidon.
- `DOMAIN_VRF_DERIVE` and `DOMAIN_VRF_PK` must be distinct field element constants. Choose values that are clearly out of range for any encoded byte input (e.g., use the field element `p - 1`, `p - 2`, `p - 3` for distinct tags if no collision with leanSig tags at those positions).

---

## Step 2: VRF input encoding module

Create `vrf/src/input.rs`.

The VRF input is `(slot: u64, prev_epoch_randao_mix: [u8; 32])`. It must be encoded injectively as a tuple of field elements for use as a Poseidon1 input.

**Encoding specification:**
- Pack bytes little-endian, 3 bytes per field element.
- `2^24 = 16_777_216 < p` for any plausible KoalaBear prime, so 3-byte packing is always safe (no range check needed in the circuit).
- Layout:
  - Element 0: `DOMAIN_VRF_INPUT` (domain separation tag)
  - Elements 1-3: `slot` as 8 bytes, packed as three field elements (bytes 0-2, 3-5, 6-7 zero-padded to 3 bytes)
  - Elements 4-14: `randao_mix` as 32 bytes, packed as eleven field elements (10 groups of 3 bytes + 1 group of 2 bytes zero-padded)
  - Total: 15 field elements

```rust
/// Encode a (slot, randao_mix) pair as a tuple of field elements for Poseidon1 input.
/// Returns exactly 15 field elements. Encoding is injective.
pub fn encode_vrf_input(
    slot: u64,
    randao_mix: &[u8; 32],
) -> [KoalaBearField; 15] { ... }

/// Pack `bytes` (little-endian) into field elements, 3 bytes per element.
/// Panics if bytes.len() is not compatible with the output length.
fn pack_bytes_3(bytes: &[u8]) -> Vec<KoalaBearField> { ... }
```

Requirements:
- The encoding must be deterministic, injective, and consistent with Ethereum's little-endian integer convention.
- Write a property test: for all `(s1, r1) != (s2, r2)`, `encode_vrf_input(s1, r1) != encode_vrf_input(s2, r2)`. Use `proptest` or `quickcheck`.
- Write a round-trip test: verify that the encoding of a known `(slot, randao_mix)` matches a hardcoded expected output (prevents silent regressions if field parameters change).

---

## Step 3: VRF evaluation (prover side, no proof)

Create `vrf/src/eval.rs`.

```rust
/// The raw VRF output: a single field element y = Poseidon1(vrf_sk || encode_vrf_input(slot, mix)).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VrfOutput(KoalaBearField);

impl VrfOutput {
    /// Serialize to Bytes32 (little-endian, zero-padded) for inclusion in BeaconBlockBody.
    pub fn to_bytes32(&self) -> [u8; 32] { ... }

    /// Deserialize from Bytes32. Fails if the value is >= p (out of field).
    pub fn from_bytes32(bytes: &[u8; 32]) -> Result<Self, VrfError> { ... }
}

/// Evaluate the VRF. Returns the output y.
/// This is the proposer's cheap operation: one Poseidon1 call.
pub fn vrf_eval(sk: &VrfSecretKey, slot: u64, randao_mix: &[u8; 32]) -> VrfOutput { ... }
```

Requirements:
- `vrf_eval` must be deterministic. Same inputs always produce the same output.
- The Poseidon1 call must use the same instantiation as the rest of leanMultisig -- import and reuse, do not reimplement.
- Test: for a fixed `(sk, slot, randao_mix)`, the output must match the expected value computed by hand (or by an independent Python reference using leanSpec's Poseidon2 subspec, adjusted for the correct variant).

---

## Step 4: VRF circuit

Create `vrf/src/circuit.rs`.

This is the core of the implementation. The circuit proves the NP relation:

```
R_VRF = {
  (pk_vrf, slot, randao_mix, y  ;  vrf_sk) :
    Poseidon1(vrf_sk || DOMAIN_VRF_PK)            = pk_vrf
  AND
    Poseidon1(vrf_sk || encode_vrf_input(slot, randao_mix)) = y
}
```

The circuit witness is `vrf_sk` (one field element). The public inputs are `(pk_vrf, slot, randao_mix, y)`.

**Implementation approach**: follow the exact pattern used by the existing XMSS verification circuit in leanMultisig. If that circuit is expressed as an AIR with Plonky3, express the VRF circuit the same way. If it uses SuperSpartan or a different arithmetization, match that. Do not introduce a new arithmetization.

```rust
/// The VRF circuit: two Poseidon1 calls with a shared secret input.
pub struct VrfCircuit {
    /// Public inputs
    pub pk_vrf: KoalaBearField,
    pub vrf_input: [KoalaBearField; 15],   // encode_vrf_input(slot, randao_mix)
    pub vrf_output: KoalaBearField,
    /// Private witness
    pub vrf_sk: Option<KoalaBearField>,    // None in verifier mode
}

impl VrfCircuit {
    pub fn new_prover(
        sk: &VrfSecretKey,
        pk: VrfPublicKey,
        slot: u64,
        randao_mix: &[u8; 32],
        output: VrfOutput,
    ) -> Self { ... }

    pub fn new_verifier(
        pk: VrfPublicKey,
        slot: u64,
        randao_mix: &[u8; 32],
        output: VrfOutput,
    ) -> Self { ... }
}

// Implement whatever trait leanMultisig requires for a provable circuit.
// Find this trait in the leanMultisig codebase (Step 0f).
impl <...> for VrfCircuit { ... }
```

Requirements:
- The circuit must constrain both Poseidon1 calls using the same `vrf_sk` wire. A cheating prover who uses two different `vrf_sk` values for the two calls must be rejected.
- Reuse leanMultisig's existing Poseidon1 gadget. Do not reimplement the Poseidon permutation.
- The constraint count should be approximately 2x the Poseidon1 constraint count in the existing circuit (two hash calls, one shared witness wire). Measure and record the actual constraint count.
- The circuit must not constrain the encoding function `encode_vrf_input` itself -- the encoding is applied outside the circuit, and the result is passed in as public input. This keeps the circuit minimal.

---

## Step 5: Proof generation and verification

Create `vrf/src/proof.rs`.

```rust
/// A serialized VRF proof (WHIR proof bytes).
#[derive(Clone, Debug)]
pub struct VrfProof(Vec<u8>);

impl VrfProof {
    pub fn size_bytes(&self) -> usize { self.0.len() }

    /// Serialize for inclusion in BeaconBlockBody SSZ.
    pub fn to_bytes(&self) -> &[u8] { &self.0 }

    pub fn from_bytes(bytes: Vec<u8>) -> Self { Self(bytes) }
}

/// Generate a VRF proof. Called by the block proposer.
/// Returns (output, proof). The proposer includes both in BeaconBlockBody.
pub fn vrf_prove(
    sk: &VrfSecretKey,
    pk: VrfPublicKey,
    slot: u64,
    randao_mix: &[u8; 32],
) -> Result<(VrfOutput, VrfProof), VrfError> { ... }

/// Verify a VRF proof. Called by every node in process_randao.
pub fn vrf_verify(
    pk: VrfPublicKey,
    slot: u64,
    randao_mix: &[u8; 32],
    output: &VrfOutput,
    proof: &VrfProof,
) -> Result<(), VrfError> { ... }
```

Requirements:
- Use leanMultisig's existing WHIR prover and verifier. Instantiate them with the VRF circuit from Step 4.
- `vrf_prove` and `vrf_verify` must be self-contained: a verifier does not need any state beyond `(pk, slot, randao_mix, output, proof)`.
- `vrf_verify` must return `Err` on any invalid proof, malformed input, or output mismatch. It must never panic.
- The WHIR security parameter (rate, number of rounds) must match whatever leanMultisig uses for its XMSS aggregation proofs. Do not use weaker parameters.

---

## Step 6: Tests

Create `vrf/tests/`.

### Correctness tests (`tests/correctness.rs`)

```rust
#[test]
fn test_eval_deterministic() {
    // Same (sk, slot, mix) -> same y, always.
}

#[test]
fn test_eval_distinct_inputs() {
    // Different slot -> different y (with overwhelming probability).
    // Different randao_mix -> different y.
    // Different sk -> different y.
}

#[test]
fn test_prove_verify_roundtrip() {
    // vrf_prove followed by vrf_verify succeeds.
}

#[test]
fn test_verify_rejects_wrong_output() {
    // vrf_verify with y' != y (same proof) returns Err.
}

#[test]
fn test_verify_rejects_wrong_pk() {
    // vrf_verify with a different pk_vrf returns Err.
}

#[test]
fn test_verify_rejects_wrong_input() {
    // vrf_verify with a different slot or randao_mix returns Err.
}

#[test]
fn test_verify_rejects_mutated_proof() {
    // vrf_verify with a single byte of the proof flipped returns Err.
}

#[test]
fn test_key_derivation_domain_separation() {
    // VrfSecretKey::from_leansig_seed with the same seed gives the same vrf_sk.
    // pk_vrf is deterministic.
    // vrf_sk != pk_vrf (they are different hash outputs).
}

#[test]
fn test_domain_tags_distinct() {
    // DOMAIN_VRF_DERIVE, DOMAIN_VRF_PK, DOMAIN_VRF_INPUT are all distinct field elements.
    // None of them appears in the list of leanSig internal domain tags (hardcode that list
    // from the findings in Step 0e).
}
```

### Uniqueness property test (`tests/uniqueness.rs`)

```rust
// For a fixed pk_vrf, no adversary holding only pk_vrf can produce two valid
// (y, pi) pairs with y != y' for the same input x.
// This is structural: the circuit forces vrf_sk to be consistent across both
// Poseidon calls, so we test that the circuit rejects inconsistent witnesses.
#[test]
fn test_circuit_rejects_inconsistent_witness() {
    // Manually construct a VrfCircuit with two different vrf_sk values
    // for the two Poseidon calls (if the circuit API allows this).
    // Verify that proof generation fails or produces an invalid proof.
}
```

### Known-answer tests (`tests/kat.rs`)

Generate at least 5 hardcoded test vectors at the start of your implementation and lock them in. Each vector contains:
```
seed:        [u8; 32]
slot:        u64
randao_mix:  [u8; 32]
vrf_sk:      field element (hex)
pk_vrf:      field element (hex)
vrf_input:   [field element x 15] (hex)
vrf_output:  field element (hex)
```

These vectors tie the implementation to specific values. If the vectors break, someone changed the hash function, the encoding, or the domain tags. Known-answer test failures are hard blockers, not soft failures.

---

## Step 7: Benchmarks

Create `vrf/benches/vrf_bench.rs` using `criterion`.

Measure and report all of the following on the build machine (record the machine specs at the top of `FINDINGS.md`):

```rust
use criterion::{criterion_group, criterion_main, Criterion};

fn bench_vrf_eval(c: &mut Criterion) {
    // Benchmark: time to compute y = Poseidon1(vrf_sk || x). No proof.
    // This is the proposer's minimum cost per slot.
}

fn bench_vrf_prove(c: &mut Criterion) {
    // Benchmark: time to generate the full WHIR proof.
    // This is the proposer's total per-slot cost.
    // Run with --release. Report mean and std deviation.
}

fn bench_vrf_verify(c: &mut Criterion) {
    // Benchmark: time to verify the WHIR proof.
    // This is every full node's per-block cost.
    // This is the most latency-sensitive number.
}

fn bench_proof_size(c: &mut Criterion) {
    // Not a time benchmark -- call vrf_prove once and print proof.size_bytes().
    // Report separately.
}
```

Run with:
```bash
cargo bench --release -p vrf 2>&1 | tee vrf/BENCHMARK_RESULTS.md
```

Record the proof size in bytes separately (it does not fit in a Criterion benchmark naturally -- just print it and capture it).

The benchmark numbers are required for the EIP's Security Considerations section and for the ethresear.ch post. They will be published. Make sure they are run on the actual M2 MacBook, not a cloud machine, since the M2 is the reference proposer hardware.

**Required output format for `BENCHMARK_RESULTS.md`**:
```
Machine: Apple M2 [model], [RAM]GB RAM, macOS [version]
Rust: [nightly version]
leanMultisig commit: [git hash]
KoalaBear prime: [p]
Poseidon alpha: [alpha]
WHIR rate: [rate used]
Security regime: [proven / conjectured]

vrf_eval:   [mean] ± [std] (no proof)
vrf_prove:  [mean] ± [std]
vrf_verify: [mean] ± [std]
proof_size: [N] bytes

Notes: [any anomalies, warm-up effects, or caveats]
```

---

## Step 8: Crate structure

Organize as a new crate `vrf/` at the leanMultisig workspace root. Add it to `Cargo.toml`'s `[workspace]` members.

```
vrf/
  Cargo.toml
  FINDINGS.md          -- Step 0 results (prime, alpha, domain tags, circuit interface)
  BENCHMARK_RESULTS.md -- Step 7 results
  src/
    lib.rs
    key.rs             -- VrfSecretKey, VrfPublicKey, domain constants
    input.rs           -- encode_vrf_input
    eval.rs            -- vrf_eval, VrfOutput
    circuit.rs         -- VrfCircuit (the WHIR-provable relation)
    proof.rs           -- vrf_prove, vrf_verify, VrfProof
    error.rs           -- VrfError enum
  tests/
    correctness.rs
    uniqueness.rs
    kat.rs
  benches/
    vrf_bench.rs
```

---

## Code quality requirements

These are non-negotiable because this code will be cited in a published EIP.

1. **No unsafe code** unless leanMultisig itself uses it in a specific crate you must call into.
2. **No panics in production paths**. `vrf_prove` and `vrf_verify` return `Result`, never panic. `encode_vrf_input` and key derivation are pure functions and may panic only on programmer error (wrong-length input, which should be type-checked at compile time where possible).
3. **No cryptographic dependencies beyond leanMultisig**. Do not add `sha2`, `blake3`, `aes`, or any external hash library. Use only the Poseidon1 and field arithmetic already in leanMultisig.
4. **Zeroize secrets**. `VrfSecretKey` and any intermediate `vrf_sk` field element value must be zeroized on drop.
5. **Document every public item** with a doc comment explaining what it does, what model its security lives in, and what assumption it requires. For example:
   ```rust
   /// Evaluate the VRF. Returns y = Poseidon1(vrf_sk || encode_vrf_input(slot, randao_mix)).
   ///
   /// Security: pseudorandomness holds in the QROM under Poseidon1 being a quantum random oracle
   /// (Zhandry 2012). The output is indistinguishable from uniform by any QPT adversary who does
   /// not know vrf_sk, even given pk_vrf and evaluations at other inputs.
   pub fn vrf_eval(...) -> VrfOutput { ... }
   ```
6. **Lint clean**. The crate must pass `cargo clippy -- -D warnings` with no suppressions beyond any that already exist in leanMultisig's workspace config.
7. **Consistent field type**. Use exactly one field element type throughout. If leanMultisig uses a type alias, use that alias. Do not mix `u32`, `BabyBear`, `KoalaBear`, and the Plonky3 field type interchangeably.

---

## What to do if you encounter ambiguity

**If the leanMultisig circuit interface is unclear**: read the existing XMSS circuit code end-to-end before starting Step 4. Implement the VRF circuit to match its exact structure. If you find multiple possible interfaces, choose the one used by the XMSS verification (not a test or example).

**If the Poseidon parameter confirmation (Step 0) yields a different prime or alpha than expected**: record the actual values in `FINDINGS.md`, update the domain tag choices accordingly, and proceed with the actual parameters. Do not assume parameters from documentation -- trust only the source code.

**If adding the VRF as a new crate conflicts with the workspace**: check whether leanMultisig's workspace uses path dependencies or published crates. Adjust the `Cargo.toml` to match the workspace's pattern.

**If proving the VRF circuit requires a different API than expected** (e.g., if the WHIR prover does not accept arbitrary AIRs but only specific ones): document the constraint in `FINDINGS.md` and propose a workaround, but do not change the VRF construction. The proof system adapts to the construction, not the other way around.

---

## Deliverables

When complete, the following must exist and pass:

```bash
cargo build --release -p vrf
cargo test -p vrf
cargo clippy -p vrf -- -D warnings
cargo bench --release -p vrf
```

And the following files must be present and complete:
- `vrf/FINDINGS.md` -- Step 0 results
- `vrf/BENCHMARK_RESULTS.md` -- Step 7 results with machine specs
- `vrf/src/` -- all source files
- `vrf/tests/` -- all test files including known-answer vectors
- `vrf/benches/vrf_bench.rs` -- benchmark suite

The benchmark results file and the findings file are as important as the code itself. They will be cited in the ethresear.ch post and the EIP. Make them precise and complete.

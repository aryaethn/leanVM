# VRF Preliminary Investigation Findings (Step 0)

Repository: leanEthereum/leanMultisig  
leanMultisig commit: `5a5e10dd0252b9c663b3620d27c2d91afb01cea3`  
leanSig commit: `c08a3bae74b0d85379cab72dcbefa4091546ecbb`  
Investigation date: 2026-05-18  

---

## 0a. KoalaBear Prime

**Prime:** `p = 2^31 - 2^24 + 1 = 0x7f000001 = 2,130,706,433`

This is the standard Plonky3 KoalaBear prime, confirmed in:
- `crates/backend/koala-bear/src/koala_bear.rs`, `KoalaBearParameters::PRIME = 0x7f000001`
- Comment: "The KoalaBear prime: 2^31 - 2^24 + 1"

**Type alias:**
```rust
// crates/lean_vm/src/core/types.rs
pub type F = KoalaBear;  // = MontyField31<KoalaBearParameters>
```

**Two-adicity:** 24 (i.e. `p - 1 = 2^24 * 127`).

---

## 0b. Poseidon S-box Exponent (Alpha)

**Alpha = 3** (not 5 or 7 as the prompt anticipated).

Source: `crates/backend/koala-bear/src/poseidon1_koalabear_16.rs`
```rust
pub const POSEIDON1_SBOX_DEGREE: u64 = 3;
```

The permutation uses `InjectiveMonomial<3>` throughout. In the circuit, the S-box is applied as `.cube()`.

**Verification of bijectivity:** `gcd(3, p-1) = gcd(3, 2^24 * 127)`.
- `gcd(3, 2^24) = 1` (3 is odd).
- `gcd(3, 127)`: since `127 = 42 * 3 + 1`, so `gcd(3, 127) = gcd(3, 1) = 1`.
- Therefore `gcd(3, p-1) = 1`. ✓ The cube map is an automorphism of `F*`.

**Inverse:** `a^{1/3} = a^{1420470955}` (since `3 * 1420470955 ≡ 1 mod (p-1)`).

---

## 0c. Poseidon Variant and Round Structure

**Variant:** The codebase calls it "Poseidon1KoalaBear16" but the partial-round structure
applies the S-box to **only `state[0]`**, which is the Poseidon2 internal-round convention.
Full rounds apply the S-box to all 16 state elements. The naming in this codebase
("Poseidon1") refers to the first Plonky3-Poseidon parameterisation, not to the original
Poseidon paper's full/partial round distinction.

**Round structure:**
| Parameter         | Value |
|-------------------|-------|
| State width `t`   | 16    |
| Full rounds `Rf`  | 8     |
| Partial rounds `Rp` | 20  |
| Total rounds      | 28    |

Constants (from `crates/backend/koala-bear/src/poseidon1_koalabear_16.rs`):
```rust
pub const POSEIDON1_WIDTH: usize = 16;
pub const POSEIDON1_HALF_FULL_ROUNDS: usize = 4;   // => Rf = 8
pub const POSEIDON1_PARTIAL_ROUNDS: usize = 20;
```

**Compression mode (`poseidon16_compress`):**
- Input: 16 field elements
- `compress_in_place(state)` = `permute(state) + state` (Davies-Meyer)
- Output: first 8 elements of the compressed state

**Utility functions** (`crates/utils/src/poseidon.rs`):
```rust
pub fn poseidon16_compress(input: [KoalaBear; 16]) -> [KoalaBear; 8]
pub fn poseidon16_permute(input: [KoalaBear; 16]) -> [KoalaBear; 16]
pub fn poseidon16_compress_pair(left: &[KoalaBear; 8], right: &[KoalaBear; 8]) -> [KoalaBear; 8]
```

---

## 0d. Message Encoding Convention

**leanMultisig** has no external byte-to-field encoding: it is a zkVM that operates
entirely on field elements. All data (memory, bytecode) is field-element-valued.

**leanSig** uses base-p (little-endian) decomposition for 32-byte messages:
```rust
// src/symmetric/message_hash/poseidon.rs
fn encode_message<const MSG_LEN_FE: usize>(message: &[u8; 32]) -> [F; MSG_LEN_FE] {
    let mut acc = BigUint::from_bytes_le(message);
    std::array::from_fn(|_| { let d = &acc % ORDER; acc /= ORDER; F::from(d) })
}
// 9 field elements for a 256-bit message (9 × 31 bits ≥ 256 bits)
```

**VRF encoding decision:** We use **3-bytes-per-field-element packing** (little-endian),
as specified in the EIP design. This is simpler (no BigUint arithmetic), injective, and
safe because `2^24 = 16,777,216 < p = 2,130,706,433`, so 3-byte packs never exceed `p`.

The encoding function (see `vrf/src/input.rs`) produces 15 field elements for `(slot, randao_mix)`:
- Element 0: `DOMAIN_VRF_INPUT`
- Elements 1–3: `slot` (8 bytes little-endian), 3 field elements (bytes [0:3], [3:6], [6:8]·0-padded)
- Elements 4–14: `randao_mix` (32 bytes), 11 field elements (bytes [0:3], …, [27:30], [30:32]·0-padded)
- Total: 1 + 3 + 11 = **15 elements**

In Construction II, `encode_vrf_input` is used as the left 15 elements of the inner-hash
state, with `DOMAIN_VRF_EVAL` as the 16th element, filling the state exactly.

---

## 0e. Domain Separation Tags

### leanSig domain tags (must not collide with):

| Name | Value | Usage |
|------|-------|-------|
| `TWEAK_SEPARATOR_FOR_CHAIN_HASH` | `0x00` | Low 8 bits of chain tweak (packed 56-bit value) |
| `TWEAK_SEPARATOR_FOR_TREE_HASH` | `0x01` | Low 8 bits of tree tweak (packed 48-bit value) |
| `TWEAK_SEPARATOR_FOR_MESSAGE_HASH` | `0x02` | Low 8 bits of message tweak (packed 40-bit value) |

These are **not standalone field elements**; they are the low 8 bits of packed multi-component
values. They do not occupy canonical field-element slots that our domain tags would.

### leanMultisig domain constants:

| Name | Values (canonical) |
|------|--------------------|
| `SNARK_DOMAIN_SEP: [F; 8]` | `[130704175, 1303721200, 493664240, 1035493700, 2063844858, 1410214009, 1938905908, 1696767928]` |
| `LOGUP_MEMORY_DOMAINSEP` | `0` |
| `LOGUP_PRECOMPILE_DOMAINSEP` | `1` |
| `LOGUP_BYTECODE_DOMAINSEP` | `2` |

### Proposed VRF domain tags (no collision):

| Constant | Canonical value | Field element |
|----------|-----------------|---------------|
| `DOMAIN_VRF_INPUT` | `p - 1 = 2,130,706,432` | `KoalaBear::new(0x7f000000)` |
| `DOMAIN_VRF_PK` | `p - 2 = 2,130,706,431` | `KoalaBear::new(0x7effffff)` |
| `DOMAIN_VRF_DERIVE` | `p - 3 = 2,130,706,430` | `KoalaBear::new(0x7efffffe)` |
| `DOMAIN_VRF_EVAL` | `p - 4 = 2,130,706,429` | `KoalaBear::new(0x7efffffd)` |

`DOMAIN_VRF_EVAL` is used as the final element of the inner-hash Poseidon state in
Construction II: `m = compress([encode_vrf_input[0..15], DOMAIN_VRF_EVAL])`.

**Collision check:**
- All four values exceed `2^24 = 16,777,216`, so they cannot appear in any 3-byte packing of external bytes.
- Max value in `SNARK_DOMAIN_SEP` is `2,063,844,858 < 2,130,706,429`. No collision. ✓
- `LOGUP_*` constants are `{0, 1, 2}`. No collision. ✓
- leanSig tweaks are sub-field packed values; the 8-bit separators `{0, 1, 2}` do not
  conflict with large near-prime values. ✓

---

## 0f. Circuit Interface

leanMultisig is a **zkVM**. The circuit interface has two layers:

### Layer 1: `Air` trait (`crates/backend/air/src/lib.rs`)
Each VM table implements `Air`. The VRF crate defines a struct that implements `Air`
to document the constraint structure, but the actual proof goes through Layer 2.

```rust
pub trait Air: Send + Sync + 'static {
    type ExtraData: Send + Sync + 'static;
    fn degree_air(&self) -> usize;
    fn n_columns(&self) -> usize;
    fn n_constraints(&self) -> usize;
    fn n_shift_columns(&self) -> usize;
    fn eval<AB: AirBuilder>(&self, builder: &mut AB, extra_data: &Self::ExtraData);
    fn low_degree_air(&self) -> Option<(usize, usize)> { None }
}
```

### Layer 2: zkDSL + `prove_execution` (`crates/lean_prover`)

XMSS aggregation (the reference circuit) is expressed as a Python-like zkDSL program
(`crates/rec_aggregation/zkdsl_implem/`), compiled by `lean_compiler::compile_program`,
and proved via `lean_prover::prove_execution`:

```rust
pub fn prove_execution(
    bytecode: &Bytecode,
    public_input: &[F],
    witness: &ExecutionWitness,  // contains hints: HashMap<String, Vec<Vec<F>>>
    whir_config: &WhirConfigBuilder,
    vm_profiler: bool,
) -> Result<ExecutionProof, ProverError>

pub fn verify_execution(
    bytecode: &Bytecode,
    public_input: &[F],
    proof: Proof<F>,
) -> Result<(ProofVerificationDetails, RawProof<F>), ProofError>
```

**The VRF circuit is expressed as a zkDSL program** (three `poseidon16_compress` calls —
pk check, inner hash `m`, and outer hash `y` — sharing the private witness `vrf_sk`, an
8-element hint row), compiled to `Bytecode` and proved with `prove_execution`. This matches
exactly how XMSS verification is done.

### Proof system parameters

From `crates/lean_prover/src/lib.rs`:
```
Security: 124 bits (TODO: 128)
Grinding bits: 16
WHIR initial folding factor: 7
WHIR subsequent folding factor: 5
WHIR rate (log_inv_rate): 1..=4
```

The VRF uses the same `default_whir_config(starting_log_inv_rate)` with the same
security parameters as XMSS aggregation.

---

## Machine Info (for benchmarks)

To be filled in during Step 7. Run:
```bash
system_profiler SPHardwareDataType | grep -E "Model|Chip|Memory"
rustc --version
```

---

## Summary of Key Parameters for VRF Implementation (Construction II)

| Parameter | Value |
|-----------|-------|
| KoalaBear prime `p` | `2^31 - 2^24 + 1 = 2,130,706,433` |
| Poseidon1 alpha (S-box) | `3` |
| Poseidon1 width | `16` |
| Full rounds `Rf` | `8` |
| Partial rounds `Rp` | `20` |
| Compress output | `[KoalaBear; 8]` (first 8 of Davies-Meyer) |
| VRF sk derivation | `poseidon16_compress([seed_fe(11), DOMAIN_VRF_DERIVE, 0^4])` → full 8-element output |
| VRF pk computation | `poseidon16_compress([vrf_sk[8], DOMAIN_VRF_PK, 0^7])` → full 8-element output |
| VRF inner hash `m` | `poseidon16_compress([encode_vrf_input[15], DOMAIN_VRF_EVAL])` → 8 elements |
| VRF output `y` | `poseidon16_compress([vrf_sk[8], m[8]])` → full 8-element output |
| Encoding | 3 bytes per field element, little-endian |
| `DOMAIN_VRF_INPUT` | `p - 1 = 2,130,706,432` |
| `DOMAIN_VRF_PK` | `p - 2 = 2,130,706,431` |
| `DOMAIN_VRF_DERIVE` | `p - 3 = 2,130,706,430` |
| `DOMAIN_VRF_EVAL` | `p - 4 = 2,130,706,429` |
| Proof system | WHIR + zkVM (lean_prover::prove_execution) |
| Circuit | 3 `poseidon16_compress` calls (pk check, inner hash m, outer hash y) |
| VRF public input | `[pk_vrf(8), vrf_input(15), y(8)]` = **31 field elements** |
| VRF private witness | `vrf_sk` (**8 field elements**, one hint row) via `ExecutionWitness::hints` |
| Quantum security | ~124 bits (8-element key × ~31 bits/element) |

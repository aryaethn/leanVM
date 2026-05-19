use std::collections::HashMap;

use backend::{Proof, ProofError};
use lean_prover::{
    default_whir_config,
    prove_execution::prove_execution,
    verify_execution::verify_execution,
};
use lean_vm::{ExecutionWitness, F};
use serde::{Deserialize, Serialize};

use crate::circuit::get_vrf_bytecode;
use crate::error::VrfError;
use crate::eval::{VrfOutput, vrf_eval};
use crate::input::encode_vrf_input;
use crate::key::{VrfPublicKey, VrfSecretKey};

/// The WHIR proof rate used for VRF proofs: rate = 1/4 (log_inv_rate = 2).
///
/// Balances proof size (~115 KB) against security (≈124 bits) for the VRF's
/// small two-hash circuit. Increase to 3 or 4 for smaller proofs at higher prover cost.
const VRF_LOG_INV_RATE: usize = 2;

/// A serialised VRF proof.
///
/// Wraps the raw `postcard`-serialised `Proof<F>` bytes. Treat as an opaque
/// blob; use `vrf_verify` to check it.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VrfProof(pub(crate) Vec<u8>);

impl VrfProof {
    /// Return the proof's raw bytes.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    /// Construct from raw bytes (no validity check; use `vrf_verify` to validate).
    pub fn from_bytes(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }
}

/// Build the 17-element public input vector: `[pk_vrf, vrf_input[0..15], y]`.
fn build_public_input(
    pk: VrfPublicKey,
    vrf_input: &[F; 15],
    y: VrfOutput,
) -> Vec<F> {
    let mut pub_input = Vec::with_capacity(17);
    pub_input.push(pk.0);
    pub_input.extend_from_slice(vrf_input);
    pub_input.push(y.0);
    pub_input
}

/// Prove that `y = VRF(vrf_sk, slot, randao_mix)` without revealing `vrf_sk`.
///
/// Returns `(VrfOutput, VrfProof)`.
///
/// # Errors
/// Returns `VrfError::ProverError` if the zkVM trace generation or WHIR proof
/// fails. This should not happen for valid inputs.
pub fn vrf_prove(
    sk: &VrfSecretKey,
    pk: VrfPublicKey,
    slot: u64,
    randao_mix: &[u8; 32],
) -> Result<(VrfOutput, VrfProof), VrfError> {
    let vrf_input = encode_vrf_input(slot, randao_mix);
    let y = vrf_eval(sk, slot, randao_mix);
    let public_input = build_public_input(pk, &vrf_input, y);

    let mut hints: HashMap<String, Vec<Vec<F>>> = HashMap::new();
    hints.insert("vrf_sk".to_string(), vec![vec![sk.0]]);

    let witness = ExecutionWitness {
        preamble_memory_len: 0,
        hints,
    };

    let bytecode = get_vrf_bytecode();
    let whir_config = default_whir_config(VRF_LOG_INV_RATE);

    let exec_proof =
        prove_execution(bytecode, &public_input, &witness, &whir_config, false)
            .map_err(|e| VrfError::ProverError(e.to_string()))?;

    let proof_bytes = postcard::to_allocvec(&exec_proof.proof)
        .map_err(|e| VrfError::ProverError(format!("proof serialisation: {e}")))?;

    Ok((y, VrfProof(proof_bytes)))
}

/// Verify a VRF proof.
///
/// Returns `Ok(())` if the proof is valid; otherwise returns one of:
/// - `VrfError::MalformedProof` — the proof bytes cannot be deserialised
/// - `VrfError::VerificationFailed` — the proof is structurally valid but does
///   not check out (wrong key, wrong input, wrong output, or tampered)
pub fn vrf_verify(
    pk: VrfPublicKey,
    slot: u64,
    randao_mix: &[u8; 32],
    output: &VrfOutput,
    proof: &VrfProof,
) -> Result<(), VrfError> {
    let vrf_input = encode_vrf_input(slot, randao_mix);
    let public_input = build_public_input(pk, &vrf_input, *output);

    let proof_obj: Proof<F> = postcard::from_bytes(&proof.0)
        .map_err(|_| VrfError::MalformedProof)?;

    let bytecode = get_vrf_bytecode();

    verify_execution(bytecode, &public_input, proof_obj)
        .map_err(|e: ProofError| match e {
            ProofError::InvalidProof => VrfError::VerificationFailed,
            _ => VrfError::VerificationFailed,
        })?;

    Ok(())
}

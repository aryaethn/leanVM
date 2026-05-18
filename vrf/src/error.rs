/// All errors that can be returned by the VRF crate's public API.
///
/// Security: None of these variants reveal information about the secret key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VrfError {
    /// The provided proof bytes could not be deserialised.
    MalformedProof,
    /// The VRF output field element is >= p (not a valid KoalaBear element).
    InvalidOutput,
    /// Proof verification failed (wrong public key, wrong input, wrong output, or tampered proof).
    VerificationFailed,
    /// An internal prover error occurred (e.g. trace generation failure).
    ProverError(String),
}

impl core::fmt::Display for VrfError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::MalformedProof => write!(f, "VRF proof is malformed or cannot be deserialised"),
            Self::InvalidOutput => write!(f, "VRF output value is not a valid field element"),
            Self::VerificationFailed => write!(f, "VRF proof verification failed"),
            Self::ProverError(msg) => write!(f, "VRF prover error: {msg}"),
        }
    }
}

impl std::error::Error for VrfError {}

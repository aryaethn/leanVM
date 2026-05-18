use lean_compiler::{CompilationFlags, ProgramSource, compile_program_with_flags};
use lean_vm::Bytecode;
use std::sync::OnceLock;

static VRF_BYTECODE: OnceLock<Bytecode> = OnceLock::new();

static EMBEDDED_ZKDSL: include_dir::Dir<'_> =
    include_dir::include_dir!("$CARGO_MANIFEST_DIR/zkdsl");

/// Get (or lazily compile) the VRF circuit bytecode.
pub fn get_vrf_bytecode() -> &'static Bytecode {
    VRF_BYTECODE.get_or_init(|| {
        let source = ProgramSource::Embedded {
            entry: "vrf.py".to_string(),
            dir: &EMBEDDED_ZKDSL,
        };
        compile_program_with_flags(&source, CompilationFlags::default())
    })
}

/// Eagerly compile and cache the VRF bytecode. Call this once at startup to
/// avoid the compilation latency on the first prove/verify call.
pub fn init_vrf_bytecode() {
    get_vrf_bytecode();
}

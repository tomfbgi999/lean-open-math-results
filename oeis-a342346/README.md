# OEIS A342346 audit packet

`A342346.disproof` refutes Max Alekseyev's conjecture about the multiplicity-counted palindromic multiple sequence. `Proof.md` gives the certificate and its exact correspondence with the source. `A342346.step_spec` verifies that the formal sequence is defined at every positive index and uses the least admissible multiple.

Use Lean `leanprover/lean4:v4.33.1` (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and a built Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`. Mathlib's pinned transitive dependencies are in that checkout's `lake-manifest.json`.

```bash
sha256sum -c SHA256SUMS
./verify.sh /path/to/mathlib
```

The script verifies the exact dependency and compiler versions, compiles the source with warnings treated as errors and implicit declaration switches disabled, and replays the resulting module through `leanchecker`. The accompanying log records the axiom lists.

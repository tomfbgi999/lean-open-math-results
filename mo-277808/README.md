# MO 277808 audit packet

This packet resolves the integer threshold: a uniform positive fraction exists exactly when k ≥ 3, and at k = 3 at least half the vertices qualify. See [Threshold.md](Threshold.md) for the proof and [Proof.md](Proof.md) for the original k = 2 counterexamples and prior-work check.

- `MO277808.lean` defines the family and proves both refutations.
- `Threshold.lean` proves the positive bound and the exact integer cutoff.
- `UpstreamTypeCheck.lean` checks definitional agreement with the exact upstream statement type.
- `lean-toolchain` pins `leanprover/lean4:v4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib is pinned to commit `0df444a360eaa60ab8c11dca51a86af692955474`. Use that commit's `lake-manifest.json` for transitive dependencies.
- `logs/verify-threshold.log` records the full updated strict compilation, axiom audits and kernel replay; `logs/verify.log` records the earlier counterexample-only run.

With the pinned Lean toolchain available to `lake` and a built or cache-populated checkout of the pinned Mathlib, run

```bash
sha256sum -c SHA256SUMS
./verify.sh /path/to/mathlib
```

The script compiles from source with strict flags and uses the toolchain's `leanchecker` to replay all three output modules. All audited theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

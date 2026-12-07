# MO 432337 audit packet

The theorem `MO432337.monomial_formula` gives an explicit expansion of the polynomial in MathOverflow 432337 in the monomial symmetric basis, for every number of variables. The full Lean source and its correspondence with the question are in `MO432337.lean` and `Proof.md`.

## Reproduction

Use Lean `leanprover/lean4:v4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Check out Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and build it or populate its cache with `lake exe cache get`. Its checked-in `lake-manifest.json` pins its dependencies.

```bash
sha256sum -c SHA256SUMS
./verify.sh /path/to/mathlib
```

The script compiles from source with implicit declaration switches disabled and warnings treated as errors, verifies three axiom prints and kernel-replays the resulting module with `leanchecker`. The replay and axiom output are in `logs/verify.log`. The only reported axioms are `propext`, `Classical.choice` (printed as `choice`), and `Quot.sound`.

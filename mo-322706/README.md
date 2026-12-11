# MO 322706: Cartesian transformations on absolute limit cones

This dossier answers the [MathOverflow question](https://mathoverflow.net/questions/322706/does-a-cartesian-transformation-induce-a-cartesian-transformation-on-absolute-li).
The ordinary categorical theorem is fully formalized in Lean.
The infinity-categorical proof is written out in [Proof.md](Proof.md), not formalized.
No claim of priority is made.

- `AbsoluteCartesian.pullback_of_preservesInTypes`: full ordinary assertion; only the source cone needs preservation under the Set-valued test functors.
- `RegisteredAtTypeUniverse.main`: the registry statement specialized to the appropriate target universes. This is **not** a proof of the unspecialized registered statement and is not being submitted as one.
- Both compiled with automatic implicits off and warnings as errors, and were separately replayed by `leanchecker`. See [independent.log](independent.log) and [codex-verification.log](codex-verification.log). The only axioms printed are `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduce

Use Lean v4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and
a built Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474` with the needed modules available.

```sh
sha256sum -c SHA256SUMS
bash verify.sh /path/to/mathlib
```

## Registry statement diagnostic

`PinnedTarget.pinned_type_at_small_universe_false` gives a checked
countermodel to the registered type at one concrete choice of its
independent target universes. [Proof.md](Proof.md#checked-countermodel-for-the-registry-specialization-at-small-universes)
explains why this does not refute the original MathOverflow statement.
It is recorded as a statement discrepancy, not as a solution of a
faithfully registered problem.

# MO 283819 reversible irrational exponent

The [original question](https://mathoverflow.net/questions/283819/at-what-rates-can-creatures-in-a-conservative-cellular-automata-expand) asks whether the power exponents are exactly the rationals, also with a reversibility requirement. `Mo283819.reversible_irrational_exponent` in `WitnessFacts.lean` proves a counterexample for the two displayed comparison inequalities, satisfying reversibility, conservation, continuity for the product of discrete topologies, and shift equivariance. Its finite initial configuration has weight five. The alphabet is the finite powerset of the 20 particle states in `ReversibleRule.lean`; cell weight is subset cardinality. The exponent is `Real.log 3 / Real.log 6`, and the two comparison constants both equal 36.

The post's literal domain restriction to strictly increasing functions would exclude its own target at every exponent in `[0,1)`. In fact `f_r(1) = f_r(2) = 2`; see `floor_power_not_strictMono`. Exponent 1 is eligible and realizable by an anchor and a freely streaming independent track, initially a unit apart. The construction here uses exactly the two displayed comparison inequalities. The general classification of growth functions is a separate question.

## Proof chain

- `ReversibleRule.lean` defines the exact local permutation and streaming rule, and proves its inverse, translation invariance, locality and conservation on every configuration.
- `OrbitBridge.lean` proves the no-collision iteration lemma and defines the exact initial layout.
- `StageEngine.lean` checks a collision at the messenger's site, lifts collision-free streaming to bounded segments, and composes them.
- `StageFlights.lean` proves one complete decrement cycle and the ten segments that double the count and triple the radius. Finite collision checks use Lean's ordinary `decide`; position and time reasoning is symbolic.
- `ActualOrbit.lean` proves `actual_stage` and `actual_width_bounds` for the actual iterates, proves that the width is the maximum signed separation of occupied sites, and derives `actual_growth_comparisons`.
- `GrowthBounds.lean` proves the irrationality and the power comparisons. `WitnessFacts.lean` assembles the existence statement.

## Reproduce

Use the Lean compiler and the Mathlib checkout pinned below. From this directory, either set `MATHLIB_DIR` to an existing checkout of the pinned commit with its dependencies, or initialize the local default checkout.

```sh
git clone https://github.com/leanprover-community/mathlib4.git .deps/mathlib
git -C .deps/mathlib checkout --detach 0df444a360eaa60ab8c11dca51a86af692955474
(cd .deps/mathlib && lake exe cache get)
sha256sum -c SHA256SUMS
./verify.sh
```

The script uses `lean-toolchain` with Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Set `LEAN_BIN` to override the directory containing Lean and Lake. The script writes all object files to a fresh temporary directory. `verify.log` records the clean build and the final theorem's axiom audit.

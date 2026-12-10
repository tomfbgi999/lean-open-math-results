# Lean open mathematics results

- [MO 278606: torus plane sections](#mo-278606-lean-audit).
- [MO 283819: a reversible cellular automaton with an irrational growth exponent](mo-283819/README.md). This refutes the easier conjecture under its two displayed growth-comparison inequalities, not the general classification.

- [MO 277808: the chordal-graph threshold is exactly k = 3](mo-277808/README.md).
- [MO 432337: explicit monomial symmetric expansion for every n](mo-432337/README.md).

- [OEIS A342346: digit-multiplicity palindrome conjecture refuted](oeis-a342346/README.md).
- [OEIS A342347: digit-multiplicity palindrome conjecture refuted](oeis-a342347/README.md).

- [OEIS A356187: the separate minus-one conjecture fails at n = 13](oeis-a356187-minus/README.md).

## MO 278606 Lean audit

The final theorem is `TorusSections.no_torus_of_revolution_section_map`
in `TorusSections.lean`. Its model and specialization to the question are
explained in `Proof.md`.

The exact dependency is
[mathlib4 at 0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
Use Lean 4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`)
as pinned in `lean-toolchain`.

Use an existing checkout of that exact Mathlib commit with its dependencies and
corresponding Mathlib objects installed, or initialize one by running the
following from this archive's top-level directory:

```sh
git clone https://github.com/leanprover-community/mathlib4.git .deps/mathlib
git -C .deps/mathlib checkout --detach 0df444a360eaa60ab8c11dca51a86af692955474
(cd .deps/mathlib && lake exe cache get)
```

Audit and recompile from this directory:

```sh
sha256sum -c SHA256SUMS
./verify.sh
```

`MATHLIB_DIR` may point to an existing checkout and `LEAN_BIN` to the directory
containing Lean and Lake. The script checks both pinned revisions and builds the
three exact source files using `lake env lean` in a fresh temporary output
directory. The retained run appears in `logs/verify.log`.

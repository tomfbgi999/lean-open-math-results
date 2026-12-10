# A356187: refutation of the minus-one conjecture

The second conjecture in [OEIS A356187](https://oeis.org/A356187) asks for
every integer $n>5$ for a permutation $f$ of $1,\ldots,n$ with $f(1)=3$
for which the numbers $i f(i)-1$ are distinct primes. At $n=13$ no such
permutation exists, even without the restriction on $f(1)$.

The only prime among $13j-1$ for $1\le j\le13$ is $103$, at $j=8$.
The other twelve values have proper divisors
$2,5,2,3,2,7,2,2,3,2,5,2$ in order. Hence $f(13)=8$.
By surjectivity some $i$ has $f(i)=13$; the same primality test
forces $i=8$. The two indices 8 and 13 both produce 103, violating
distinctness.

`A356187Minus.minusDisproof` refutes the second conjecture in Lean.
`A356187Minus.noPerm13` is the stronger assertion without the initial
value restriction. The primality row is decided in the kernel; the
permutation argument does not enumerate permutations.

**Scope:** The [Left to Solve Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a356187.lean) (statement blob `385f8470001687352902358c5f2dd27497909e24`) registers the plus-one assertion only; this proof does not address that assertion or refute A321597.

For replay use Lean 4.33.1 and a built Mathlib checkout at
`0df444a360eaa60ab8c11dca51a86af692955474`:

```sh
sha256sum -c SHA256SUMS
./verify.sh /path/to/mathlib
```

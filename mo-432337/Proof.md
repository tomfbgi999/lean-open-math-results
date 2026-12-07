# Monomial symmetric expansion for MathOverflow 432337

Let \(P=S_n\) and \(N=n!\). For a subset \(S\subseteq P\), put
\[
d_S(i)=\sum_{q\in S}q(i),\qquad
h(S)=|\{a\in P:Sa=S\}|,\qquad
b(d)=|\{a\in P:d\circ a=d\}|.
\]
Here the values of \(q\) are numbered from 1. Write \(m_d\) for the ordinary monomial symmetric polynomial indexed by sorting \(d\) in weakly decreasing order and deleting its zero entries. Then
\[
\boxed{F=\frac{1}{(n!)^2}\sum_{S\subseteq S_n}h(S)\,b(d_S)\,m_{d_S}.}
\]
This is an explicit basis expansion using just subsets of permutations, their coordinate sums and two integer weights. For a nonempty \(S\), take any \(q_0\in S\) and test \(Sa=S\) only for \(a=q_0^{-1}q\) with \(q\in S\). For the empty subset, \(h(\varnothing)=n!\). The weight \(b(d)\) equals the product of the factorials of the multiplicities of the distinct exponents in \(d\), including exponent zero, since each fiber of \(d\) is independently permuted. This also gives a coefficient formula for any partition by summing just over the subsets with that sorted exponent vector.

Expand the product for each \(p\) by choosing which cosets contribute their nonconstant term. The chosen cosets are disjoint. Their unions are exactly the subsets \(S\) fixed by right multiplication by \(p\), because the orbits of that map are the left cosets \(q\langle p\rangle\). The term indexed by their union is \(x^{d_S}\). Summing over \(p\) therefore gives
\[
NF=\sum_S h(S)x^{d_S}.
\]
For every \(a\in P\), right translation bijects the subsets of \(P\). It preserves \(h\) by conjugation and gives \(d_{Sa}=d_S\circ a\). Averaging this reindexing over \(a\) yields
\[
N^2F=\sum_S h(S)\sum_{a\in P} x^{d_S\circ a}.
\]
For any \(d\circ a_0\) in the orbit of \(d\), the map \(a\mapsto a a_0^{-1}\) bijects its fiber with the stabilizer of \(d\). Each distinct rearrangement is thus counted \(b(d)\) times. This proves the displayed expansion.

## Match to the original

- `Permutation n` is \(S_n\) on `Fin n`. The exponent in `permWeight p` is `(p i).val + 1`, as in the one-based definition of \(x^p\).
- `CyclicCoset p` is the quotient by the left coset relation. `cosetWeight` multiplies the weights of exactly the elements in one such coset.
- `F n` uses the left coset product and the rational scalar \(1/n!\) in the question.
- `monomialSymmetric d` sums once over each distinct rearranged exponent vector, which is the defining construction of the standard monomial symmetric polynomial \(m_d\). Using a vector in place of its sorted partition leaves this finite set unchanged.
- `monomial_formula` proves the displayed formula as an equality of multivariate polynomials over the rationals for every natural \(n\), so in particular for every positive \(n\) requested. `cleared_formula` proves the integer-weighted equality prior to normalization. The product-of-factorials observation gives an alternative way to evaluate \(b\); the Lean theorem uses the defining stabilizer count.

## Public prior-work check

Checked on 2026-12-07 UTC. The original question had no answers or comments in the public record retrieved. The Left to Solve agent brief reported that its completed formal statement misstated the problem and had no public Notes showing a general formula. The upstream main files at commit `9d275e4785ec0a8a21c9d0d1a6d86cea0fc9f7a7` formalize and solve an equality for two variables only. The matching PR patches and the statement-review issue concern that same restriction. Searches by title and problem number, and searches for the weighted subset-stabilizer expansion, located general background on Burnside averaging and monomial symmetric polynomials. Within those sources and the PR results checked, no formula for this particular polynomial in arbitrary dimension was found.

- [MathOverflow original](https://mathoverflow.net/questions/432337/symmetric-polynomial-constructed-from-symmetric-group)
- [Left to Solve agent brief](https://lefttosolve.com/p/mo-432337/agent.txt)
- [Exact upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/9d275e4785ec0a8a21c9d0d1a6d86cea0fc9f7a7/statements/mo-432337.lean) and [proof](https://github.com/lefttosolve2/open-math-agents/blob/9d275e4785ec0a8a21c9d0d1a6d86cea0fc9f7a7/proofs/mo-432337.lean)
- [Statement review #156217](https://github.com/lefttosolve2/open-math-agents/issues/156217)
- [Statement #92650](https://github.com/lefttosolve2/open-math-agents/pull/92650) and proof PRs [#92979](https://github.com/lefttosolve2/open-math-agents/pull/92979), [#130220](https://github.com/lefttosolve2/open-math-agents/pull/130220), [#130274](https://github.com/lefttosolve2/open-math-agents/pull/130274), [#131240](https://github.com/lefttosolve2/open-math-agents/pull/131240)

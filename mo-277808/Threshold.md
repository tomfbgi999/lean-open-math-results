# MO 277808: the threshold is exactly 3

[Original question](https://mathoverflow.net/questions/277808/special-vertices-in-chordal-graphs).
For an integer $k\ge 0$, let $g_k(G)$ count the vertices $v$ with
$\deg(v)\le k c(v)$, where $c(v)=\omega(G[N(v)])$.
There is a uniform positive lower bound on $g_k(G)/|V(G)|$ over nonempty chordal
graphs **if and only if $k\ge 3$**. At $k=3$, at least half the vertices qualify.

## Counting proof

Orient edges forward in a perfect elimination order, with out-degree $d^+(v)$
and in-degree $d^-(v)$. A vertex $u$ and its later neighbors form a clique
of size $d^+(u)+1$. Every member $v$ of that clique therefore has
$c(v)\ge d^+(u)$. In particular, $d^+(v)\le c(v)$ for every $v$.

Give each oriented edge $u\to v$ weight $1/\max(1,c(v))$. If $u$ has
positive out-degree, the sum of weights of its outgoing edges is at most
$d^+(u)/d^+(u)=1$; otherwise the sum is zero. Summing by the heads of the
edges gives
$$
\sum_v \frac{d^-(v)}{\max(1,c(v))}\le |V(G)|.
$$
Any vertex failing the degree condition is nonisolated, so $c(v)\ge1$.
As $d^+(v)\le c(v)$, its summand is strictly larger than $k-1$.
Thus for any real $k>2$, counting the failing vertices gives
$$
g_k(G)\ge \left(1-\frac1{k-1}\right)|V(G)|.
$$
The Lean file proves the bound for natural $k\ge 2$ with real-valued
arithmetic and the threshold equivalence for all natural $k$. The
displayed argument also applies to noninteger $k>2$. The published
$k=2$ counterexample family applies unchanged to all smaller nonnegative
values by monotonicity.

## Lean declarations

- `MO277808.bad_count_bound`: weighted count of failing vertices.
- `MO277808.good_fraction`: lower bound on the qualifying fraction.
- `MO277808.uniform_iff`: exact cutoff under the same definitions of
  `Chordal`, `goodCount` and `HasUniformProportion` as the original packet.

## Sharpness of the fraction (mathematical corollary, not formalized here)

Fix real $k\ge 2$. For integer $w\ge 2$, use the same path-power core and
blocks as in [the counterexample](Proof.md), but attach
$m=\lfloor(k-2)w\rfloor+3$ independent vertices per block. The same elimination
order proves chordality. A clique using an attached vertex has size at most
$w+1$, and a clique wholly in the core has size at most $w$.
Thus $c(v)\le w$ everywhere. All core vertices except for the first and
last $w-1$ have degree $2w-2+m>kw$, so they fail the degree condition.
Consequently the qualifying fraction is at most
$$
  \frac{wm+2(w-1)}{w^2+wm}
  \longrightarrow \frac{k-2}{k-1}.
$$
This matches the lower bound in the limit for each fixed $k>2$.

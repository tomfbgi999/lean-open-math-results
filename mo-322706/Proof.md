# Cartesian transformations on absolute limit cones (MO 322706)

[Original question by Tashi Walde](https://mathoverflow.net/questions/322706/does-a-cartesian-transformation-induce-a-cartesian-transformation-on-absolute-li).

**Answer: yes**, in ordinary categories and in infinity-categories, with
absoluteness as stated in the original question. In fact only the limit cone
over the source diagram needs to be absolute. The two proofs below have
different verification status: the ordinary proof is checked in Lean;
the infinity-categorical proof is a mathematical proof, not Lean code.

## Ordinary categories (Lean-checked)

Write L = lim f and M = lim g, and write h : L → M for the induced map.
Fix a vertex a of K. To prove the square at a is a pullback, let X be any
object and let p : X → f(a) and b : X → M agree after composing to g(a).
Let B_i be the set of maps x : X → f(i) whose composite to g(i) equals
the projection of b.

For every arrow i → j, the original pullback square induces a bijection
B_i → B_j. Apply the covariant functor Y ↦ P(Hom(X,Y)), which acts on sets
of maps by direct image, to the absolute cone over f. The B_i are a
compatible section of this diagram of sets, because their direct images
are exactly the B_j. Preservation of the limit gives a set
S ⊆ Hom(X,L) with image B_i under the i-th projection for every i.
Since p ∈ B_a, some z ∈ S projects to p. It projects into B_i everywhere,
so h ∘ z = b by the limit property of M.

For uniqueness, any two lifts agreeing at a agree at i if and only if
they agree at j along an arrow i → j: the forward implication is
naturality, and the reverse is injectivity of B_i → B_j. Every such
arrow-invariant predicate on K has constant truth value. Indeed,
absoluteness applied to the constant functor with value a two-element
set says that any compatible family of bits is constant. The two
lifts thus agree in every coordinate and hence agree by the limit
property of L. This proves the universal property of the pullback.

The Lean theorem actually assumes only preservation by the Set-valued
functors in the hom universe; the two kinds of test functor above live
there.

## Infinity-categories (not formalized here)

Let 𝒮 denote the infinity-category of spaces, and let
|K| = colim_K * in 𝒮 be the groupoid completion of K.

**The shape is weakly contractible.** For every space T the constant
functor C → 𝒮 at T sends the absolute cone over f to a limit cone.
Thus the constant-section map T → lim_K const(T) is an equivalence.
The right-hand space is Map(|K|,T); the map is induced by |K| → *.
As this holds for all T, the infinity-categorical Yoneda lemma shows
that |K| → * is an equivalence.

**Check the required pullback on mapping spaces.** Fix X ∈ C and set
F = Map_C(X,f(-)), G = Map_C(X,g(-)). These diagrams of spaces inherit
cartesian naturality squares. Representable mapping-space functors
preserve limits, so the desired square after applying Map_C(X,-) is
the comparison
lim_K F → (lim_K G) ×_{G(a)} F(a).
Fix a point b of lim_K G, i.e. a coherent map const(*) → G. Form
B = const(*) ×_G F in Fun(K,𝒮), with all its coherences given by this
pullback. Its transition maps B_i → B_j are equivalences: both spaces
identify by base change with the fiber of F(j) → G(j) at b_j.
Hence B factors through the localization K → |K| at all arrows.
Because |K| is contractible, B is equivalent as a diagram to the
constant diagram at B_a. More precisely, evaluation at a is an
equivalence Fun(|K|,𝒮) → 𝒮, so the comparison lim_K B → B_a is an
equivalence (the same claim for constant diagrams follows from
Map(|K|,-) ≃ id).

Limits commute with pullbacks, so that comparison is exactly the map
on homotopy fibers of lim_K F → (lim_K G) ×_{G(a)} F(a) over b.
It is an equivalence over every point b. Therefore the comparison
is an equivalence of spaces. As this holds for every X, representables
detect the claimed pullback. The other squares of the extended
transformation were already cartesian.

## Registry scope

The original condition is preservation by arbitrary target categories.
The registry statement at commit
[9100911f4da232f126ee190fb205c0866a9b4f12](https://github.com/lefttosolve2/open-math-agents/blob/9100911f4da232f126ee190fb205c0866a9b4f12/statements/mo-322706.lean)
instead makes the target-category universes `v', u'` independent
parameters. The ordinary proof applies when this assumption can be
instantiated with the needed Set-valued functors. The additional Lean
file checks the specialization `v' = v, u' = v + 1` explicitly.
It is not a proof of the full registered universe-polymorphic type.

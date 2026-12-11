module

public import AbsoluteCartesian

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace RegisteredAtTypeUniverse

universe w v u v' u'

/-- Definition copied from the pinned registered statement. -/
def IsAbsoluteLimit {C : Type u} [Category.{v} C] {K : Type w} [SmallCategory K] {f : K ⥤ C}
    (c : Cone f) : Prop :=
  ∀ (D : Type u') [Category.{v'} D] (F : C ⥤ D), Nonempty (IsLimit (F.mapCone c))

/-- Definition copied from the pinned registered statement. -/
def IsCartesian {C : Type u} [Category.{v} C] {K : Type w} [Category.{w} K] {f g : K ⥤ C}
    (α : f ⟶ g) : Prop :=
  ∀ ⦃a b : K⦄ (k : a ⟶ b), IsPullback (f.map k) (α.app a) (α.app b) (g.map k)

/-- The registered ordinary target with its target-category universe specialized to
`Type v`. The original absoluteness condition implies this specialization. -/
theorem main :
    ∀ (C : Type u) [Category.{v} C] [HasLimitsOfSize.{w, w} C]
      (K : Type w) [SmallCategory K] (f g : K ⥤ C) (α : f ⟶ g)
      (cf : Cone f) (cg : Cone g) (_hf : IsLimit cf) (hg : IsLimit cg),
      IsAbsoluteLimit.{w, v, u, v, v + 1} cf → IsAbsoluteLimit.{w, v, u, v, v + 1} cg →
      IsCartesian α →
      ∀ a : K, IsPullback (cf.π.app a) (hg.lift ((Cone.postcompose α).obj cf))
        (α.app a) (cg.π.app a) := by
  intro C _ _ K _ f g α cf cg hf hg hcf _ hcart a
  exact AbsoluteCartesian.pullback_of_preservesInTypes α cf cg hf hg
    (fun F => hcf (Type v) F) hcart a

end RegisteredAtTypeUniverse

#print axioms RegisteredAtTypeUniverse.main

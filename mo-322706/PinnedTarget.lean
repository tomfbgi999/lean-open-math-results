module

public import UniverseDiagnostic

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace PinnedTarget

universe w v u v' u'

/-- A cone `c` over `f` is an absolute limit cone: its image under every functor
`F : C ⥤ D` is a limit cone. -/
def IsAbsoluteLimit {C : Type u} [Category.{v} C] {K : Type w} [SmallCategory K] {f : K ⥤ C}
    (c : Cone f) : Prop :=
  ∀ (D : Type u') [Category.{v'} D] (F : C ⥤ D), Nonempty (IsLimit (F.mapCone c))

/-- A natural transformation is Cartesian: all its naturality squares are pullback squares. -/
def IsCartesian {C : Type u} [Category.{v} C] {K : Type w} [Category.{w} K] {f g : K ⥤ C}
    (α : f ⟶ g) : Prop :=
  ∀ ⦃a b : K⦄ (k : a ⟶ b), IsPullback (f.map k) (α.app a) (α.app b) (g.map k)

def mainType : Prop :=
    ∀ (C : Type u) [Category.{v} C] [HasLimitsOfSize.{w, w} C]
      (K : Type w) [SmallCategory K] (f g : K ⥤ C) (α : f ⟶ g)
      (cf : Cone f) (cg : Cone g) (_hf : IsLimit cf) (hg : IsLimit cg),
      IsAbsoluteLimit.{w, v, u, v', u'} cf → IsAbsoluteLimit.{w, v, u, v', u'} cg →
      IsCartesian α →
      ∀ a : K, IsPullback (cf.π.app a) (hg.lift ((Cone.postcompose α).obj cf))
        (α.app a) (cg.π.app a)

theorem diagnostic_input_is_pinned_type :
    mainType.{0, 1, 2, 0, 0} = UniverseDiagnostic.RegisteredAtSmallUniverse := rfl

theorem pinned_type_at_small_universe_false : ¬ mainType.{0, 1, 2, 0, 0} :=
  UniverseDiagnostic.registered_small_universe_false

end PinnedTarget

#print axioms PinnedTarget.pinned_type_at_small_universe_false

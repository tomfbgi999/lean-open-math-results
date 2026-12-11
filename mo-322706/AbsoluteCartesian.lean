module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Types.Limits

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AbsoluteCartesian

universe w v u

/-- The test category needed in the proof of the ordinary categorical assertion. -/
def PreservesInTypes {C : Type u} [Category.{v} C] {K : Type w} [SmallCategory K]
    {f : K ⥤ C} (cf : Cone f) : Prop :=
  ∀ F : C ⥤ Type v, Nonempty (IsLimit (F.mapCone cf))

/-- Covariant powerset of the representable functor at `X`. -/
private def homPowerset {C : Type u} [Category.{v} C] (X : C) : C ⥤ Type v where
  obj Y := Set (X ⟶ Y)
  map k := ↾fun s => (fun x => x ≫ k) '' s
  map_id Y := by
    apply ConcreteCategory.hom_ext
    intro s
    change (fun x : X ⟶ Y => x ≫ 𝟙 Y) '' s = s
    simp
  map_comp k l := by
    apply ConcreteCategory.hom_ext
    intro s
    change (fun x => x ≫ (k ≫ l)) '' s = (fun x => x ≫ l) '' ((fun x => x ≫ k) '' s)
    rw [Set.image_image]
    simp only [Category.assoc]

/-- A predicate on the vertices that is invariant along every arrow is constant. -/
private theorem invariant_of_absolute {C : Type u} [Category.{v} C]
    {K : Type w} [SmallCategory K] {f : K ⥤ C} {cf : Cone f}
    (hf : PreservesInTypes cf) (p : K → Prop)
    (stable : ∀ ⦃i j : K⦄, (i ⟶ j) → (p i ↔ p j))
    (a : K) (ha : p a) : ∀ b, p b := by
  classical
  let F : C ⥤ Type v := (Functor.const C).obj (ULift.{v} Bool)
  let s (i : K) : (f ⋙ F).obj i := ⟨if p i then true else false⟩
  have hs : s ∈ (f ⋙ F).sections := by
    intro i j arrow
    have eq : p i = p j := propext (stable arrow)
    change s i = s j
    simp only [s, eq]
  obtain ⟨x, hx, _⟩ := (Types.isLimit_iff _).mp (hf F) s hs
  intro b
  have h : s b = s a := (hx b).symm.trans (hx a)
  by_contra hb
  have hBool := congrArg ULift.down h
  simp [s, ha, hb] at hBool

/-- The ordinary categorical assertion of MO 322706.
The cone over `f` only needs preservation by Set-valued functors of the hom universe.
The cone over `g` only needs to be limiting. -/
theorem pullback_of_preservesInTypes
    {C : Type u} [Category.{v} C] {K : Type w} [SmallCategory K]
    {f g : K ⥤ C} (α : f ⟶ g) (cf : Cone f) (cg : Cone g)
    (hf : IsLimit cf) (hg : IsLimit cg) (habs : PreservesInTypes cf)
    (hcart : ∀ ⦃i j : K⦄ (k : i ⟶ j),
      IsPullback (f.map k) (α.app i) (α.app j) (g.map k))
    (a : K) :
    IsPullback (cf.π.app a) (hg.lift ((Cone.postcompose α).obj cf))
      (α.app a) (cg.π.app a) := by
  classical
  let h : cf.pt ⟶ cg.pt := hg.lift ((Cone.postcompose α).obj cf)
  change IsPullback (cf.π.app a) h (α.app a) (cg.π.app a)
  have hh (i : K) : h ≫ cg.π.app i = cf.π.app i ≫ α.app i :=
    hg.fac ((Cone.postcompose α).obj cf) i
  have square : CommSq (cf.π.app a) h (α.app a) (cg.π.app a) := ⟨(hh a).symm⟩
  apply IsPullback.of_isLimit' square
  apply PullbackCone.isLimitAux'
  intro s
  let F := homPowerset s.pt
  let fiber (i : K) : Set (s.pt ⟶ f.obj i) :=
    {y : s.pt ⟶ f.obj i | y ≫ α.app i = s.snd ≫ cg.π.app i}
  have hfiber : fiber ∈ (f ⋙ F).sections := by
    intro i j k
    change (fun y : s.pt ⟶ f.obj i => y ≫ f.map k) '' fiber i = fiber j
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change z ≫ α.app i = s.snd ≫ cg.π.app i at hz
      change (z ≫ f.map k) ≫ α.app j = s.snd ≫ cg.π.app j
      rw [Category.assoc, α.naturality k, ← Category.assoc, hz, Category.assoc, cg.w k]
    · intro hy
      change y ≫ α.app j = s.snd ≫ cg.π.app j at hy
      have e : y ≫ α.app j = (s.snd ≫ cg.π.app i) ≫ g.map k := by
        rw [Category.assoc, cg.w k]
        exact hy
      obtain ⟨z, hz₁, hz₂⟩ := (hcart k).exists_lift y (s.snd ≫ cg.π.app i) e
      exact ⟨z, hz₂, hz₁⟩
  have exists_set := (Types.isLimit_iff _).mp (habs F) fiber hfiber
  let S : Set (s.pt ⟶ cf.pt) := Classical.choose exists_set
  have hS := (Classical.choose_spec exists_set).1
  have images (i : K) : (fun y : s.pt ⟶ cf.pt => y ≫ cf.π.app i) '' S = fiber i := hS i
  have hmem : s.fst ∈ fiber a := s.condition
  rw [← images a] at hmem
  let lift := Classical.choose hmem
  have ⟨lift_mem, lift_fst⟩ := Classical.choose_spec hmem
  have lift_snd : lift ≫ h = s.snd := by
    apply hg.hom_ext
    intro i
    have hm : lift ≫ cf.π.app i ∈ fiber i := by
      rw [← images i]
      exact ⟨lift, lift_mem, rfl⟩
    change (lift ≫ cf.π.app i) ≫ α.app i = s.snd ≫ cg.π.app i at hm
    rw [Category.assoc, hh i, ← Category.assoc]
    exact hm
  refine ⟨lift, lift_fst, lift_snd, ?_⟩
  intro m m_fst m_snd
  change s.pt ⟶ cf.pt at m
  change m ≫ cf.π.app a = s.fst at m_fst
  change m ≫ h = s.snd at m_snd
  have invariant : ∀ ⦃i j : K⦄, (i ⟶ j) →
      (m ≫ cf.π.app i = lift ≫ cf.π.app i ↔ m ≫ cf.π.app j = lift ≫ cf.π.app j) := by
    intro i j k
    constructor
    · intro eq
      have := congrArg (fun z : s.pt ⟶ f.obj i => z ≫ f.map k) eq
      simpa only [Category.assoc, cf.w k] using this
    · intro eq
      apply (hcart k).hom_ext
      · simpa only [Category.assoc, cf.w k] using eq
      · rw [Category.assoc, Category.assoc, ← hh i, ← Category.assoc, ← Category.assoc,
          m_snd, lift_snd]
  apply hf.hom_ext
  exact invariant_of_absolute habs (fun i => m ≫ cf.π.app i = lift ≫ cf.π.app i)
    invariant a (m_fst.trans lift_fst.symm)

end AbsoluteCartesian

#print axioms AbsoluteCartesian.pullback_of_preservesInTypes

module

public import RegisteredAtTypeUniverse

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace UniverseDiagnostic

noncomputable section

private theorem no_injective_powerset {M : Type} (e : Set M → M) :
    ¬ Function.Injective e := by
  intro he
  let S : Set M := {x | ∀ T : Set M, e T = x → x ∉ T}
  have hn : e S ∉ S := fun h => h S rfl h
  apply hn
  intro T ht
  rwa [he ht]

/-- Every functor from this category of types to a smaller category identifies parallel arrows. -/
theorem small_map_eq {D : Type} [SmallCategory D] (F : Type 1 ⥤ D)
    {A B : Type 1} (p q : A ⟶ B) : F.map p = F.map q := by
  classical
  let M := (X Y : D) × (X ⟶ Y)
  let e (i : Set M) : A ⟶ A × ULift.{1} (Set M) := ↾fun a => (a, ⟨i⟩)
  let code : Set M → M := fun i => ⟨F.obj A, F.obj _, F.map (e i)⟩
  have hne := no_injective_powerset code
  have collision : ∃ i j, i ≠ j ∧ code i = code j := by
    by_contra! hn
    apply hne
    intro i j h
    by_contra hneij
    exact hn i j hneij h
  obtain ⟨i, j, hij, heq⟩ := collision
  have he : F.map (e i) = F.map (e j) := by
    change (⟨F.obj A, F.obj (A × ULift.{1} (Set M)), F.map (e i)⟩ :
      (X Y : D) × (X ⟶ Y)) = ⟨F.obj A, F.obj (A × ULift.{1} (Set M)), F.map (e j)⟩ at heq
    simp only [Sigma.mk.injEq, heq_eq_eq, eq_self, true_and] at heq
    exact heq
  let r : A × ULift.{1} (Set M) ⟶ B := ↾fun t => if t.2.down = j then q t.1 else p t.1
  have hp : e i ≫ r = p := by
    apply ConcreteCategory.hom_ext
    intro a
    change (if i = j then q a else p a) = p a
    simp [hij]
  have hq : e j ≫ r = q := by
    apply ConcreteCategory.hom_ext
    intro a
    change (if j = j then q a else p a) = q a
    simp
  rw [← hp, ← hq, F.map_comp, F.map_comp, he]

private theorem isIso_small_map {D : Type} [SmallCategory D] (F : Type 1 ⥤ D)
    {A B : Type 1} (p : A ⟶ B) (q : B ⟶ A) : IsIso (F.map p) := by
  refine ⟨⟨F.map q, ?_, ?_⟩⟩
  · rw [← F.map_comp, small_map_eq F (p ≫ q) (𝟙 A), F.map_id]
  · rw [← F.map_comp, small_map_eq F (q ≫ p) (𝟙 B), F.map_id]

open WalkingParallelPair

private def limit_of_iso_zero {D : Type*} [Category D] {F : WalkingParallelPair ⥤ D}
    (c : Cone F) [IsIso (c.π.app zero)] : IsLimit c where
  lift s := s.π.app zero ≫ inv (c.π.app zero)
  fac s j := by
    cases j
    · simp
    · rw [← c.w WalkingParallelPairHom.left]
      simp only [Category.assoc, IsIso.inv_hom_id_assoc, s.w]
  uniq s m hm := by
    rw [← hm zero, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private abbrev A : Type 1 := ULift.{1} (Option Bool)
private abbrev U : Type 1 := PUnit
private def e : U ⟶ A := ↾fun _ => ULift.up none
private def s : A ⟶ A := ↾fun x => ULift.up (x.down.map Bool.not)
private def toOne : A ⟶ U := ↾fun _ => PUnit.unit
private def lhs : WalkingParallelPair ⥤ Type 1 := parallelPair (𝟙 A) s
private def rhs : WalkingParallelPair ⥤ Type 1 := parallelPair (𝟙 U) (𝟙 U)
private theorem fixed (x : A) (hx : s x = x) : x = ULift.up none := by
  rcases x with ⟨x⟩
  cases x with
  | none => rfl
  | some b => cases b <;> contradiction

private def leftFork : Fork (𝟙 A) s := Fork.ofι e (by
  apply ConcreteCategory.hom_ext
  intro x
  rfl)

private def rightFork : Fork (𝟙 U) (𝟙 U) := idFork rfl

private def leftLimit : IsLimit leftFork := by
  refine Fork.IsLimit.mk _ (fun t => ↾fun _ => PUnit.unit) (fun t => ?_) (fun t m _ => ?_)
  · apply ConcreteCategory.hom_ext
    intro x
    refine (fixed (t.ι x) ?_).symm
    have eq := congrArg (fun k : t.pt ⟶ A => k x) t.condition
    exact eq.symm
  · apply ConcreteCategory.hom_ext
    intro x
    change m x = (PUnit.unit : U)
    exact Subsingleton.elim (α := U) _ _

private def rightLimit : IsLimit rightFork := isLimitIdFork rfl

private def alpha : lhs ⟶ rhs :=
  parallelPairHom (𝟙 A) s (𝟙 U) (𝟙 U) toOne toOne (by simp) (by rfl)

private theorem cartesian : RegisteredAtTypeUniverse.IsCartesian alpha := by
  intro i j k
  have topIso : IsIso (lhs.map k) := by
    cases k with
    | id =>
      change IsIso (lhs.map (𝟙 _))
      rw [CategoryTheory.Functor.map_id]
      infer_instance
    | left => exact inferInstanceAs (IsIso (𝟙 A))
    | right =>
      change IsIso s
      have hs : s ≫ s = 𝟙 A := by
        apply ConcreteCategory.hom_ext
        intro x
        rcases x with ⟨x⟩
        cases x with
        | none => rfl
        | some b => cases b <;> rfl
      exact ⟨⟨s, hs, hs⟩⟩
  have bottomIso : IsIso (rhs.map k) := by
    cases k with
    | id =>
      change IsIso (rhs.map (𝟙 _))
      rw [CategoryTheory.Functor.map_id]
      infer_instance
    | left => exact inferInstanceAs (IsIso (𝟙 U))
    | right => exact inferInstanceAs (IsIso (𝟙 U))
  have sq : CommSq (lhs.map k) (alpha.app i) (alpha.app j) (rhs.map k) :=
    ⟨alpha.naturality k⟩
  refine IsPullback.of_isLimit' sq (PullbackCone.IsLimit.mk _
    (fun t => t.fst ≫ inv (lhs.map k)) (by simp) (fun t => ?_) (by cat_disch))
  simp only [← cancel_mono (rhs.map k), Category.assoc, ← sq.w,
    IsIso.inv_hom_id_assoc, t.condition]

/-- The registered proposition at the concrete universe levels
`w = 0, v = 1, u = 2, v' = 0, u' = 0`. -/
def RegisteredAtSmallUniverse : Prop :=
    ∀ (C : Type 2) [Category.{1} C] [HasLimitsOfSize.{0, 0} C]
      (K : Type) [SmallCategory K] (f g : K ⥤ C) (α : f ⟶ g)
      (cf : Cone f) (cg : Cone g) (_hf : IsLimit cf) (hg : IsLimit cg),
      RegisteredAtTypeUniverse.IsAbsoluteLimit.{0, 1, 2, 0, 0} cf →
      RegisteredAtTypeUniverse.IsAbsoluteLimit.{0, 1, 2, 0, 0} cg →
      RegisteredAtTypeUniverse.IsCartesian α →
      ∀ a : K, IsPullback (cf.π.app a) (hg.lift ((Cone.postcompose α).obj cf))
        (α.app a) (cg.π.app a)

theorem registered_small_universe_false : ¬ RegisteredAtSmallUniverse := by
  intro h
  have leftAbs : RegisteredAtTypeUniverse.IsAbsoluteLimit.{0, 1, 2, 0, 0} leftFork := by
    intro D _ F
    have : IsIso ((F.mapCone leftFork).π.app zero) := isIso_small_map F e toOne
    exact ⟨limit_of_iso_zero _⟩
  have rightAbs : RegisteredAtTypeUniverse.IsAbsoluteLimit.{0, 1, 2, 0, 0} rightFork := by
    intro D _ F
    have : IsIso ((F.mapCone rightFork).π.app zero) := isIso_small_map F (𝟙 U) (𝟙 U)
    exact ⟨limit_of_iso_zero _⟩
  have pb := h (Type 1) WalkingParallelPair lhs rhs alpha leftFork rightFork
    leftLimit rightLimit leftAbs rightAbs cartesian zero
  have heq : (𝟙 A) ≫ alpha.app zero = toOne ≫ rightFork.π.app zero := by rfl
  obtain ⟨lift, hl, _⟩ := pb.exists_lift (𝟙 A) toOne heq
  have bad := congrArg (fun k : A ⟶ A => k (ULift.up (some true))) hl
  change (ULift.up none : A) = ULift.up (some true) at bad
  contradiction

end

end UniverseDiagnostic

#print axioms UniverseDiagnostic.registered_small_universe_false

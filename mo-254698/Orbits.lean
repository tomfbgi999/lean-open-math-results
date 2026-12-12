import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Relation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Orbit classification for MathOverflow 254698
https://mathoverflow.net/questions/254698/orbits-of-some-special-actions-on-solution-set-of-a-arithmetic-equation
-/

namespace MO254698

abbrev Point := ℤ × ℤ × ℤ

def g1 (p : Point) : Point := (p.2.1, p.1, -p.2.2)
def g2 (p : Point) : Point :=
  (p.2.1, p.1 + p.2.1 + 2 * p.2.2, -p.2.1 - p.2.2)
def OnSurface (p : Point) : Prop := p.1 * p.2.1 - p.2.2 ^ 2 + 1 = 0
def EvenPair (p : Point) : Prop := p.1 % 2 = 0 ∧ p.2.1 % 2 = 0
def Step (p q : Point) : Prop := q = g1 p ∨ q = g2 p

/-- The least equivalence relation containing both generator moves. -/
abbrev Orbit := Relation.EqvGen Step

def shear (k : ℤ) (p : Point) : Point :=
  (p.1 + 2*k*p.2.2 + k^2*p.2.1, p.2.1, p.2.2 + k*p.2.1)

theorem generators_preserve (p : Point) :
    (OnSurface (g1 p) ↔ OnSurface p) ∧ (OnSurface (g2 p) ↔ OnSurface p) := by
  unfold OnSurface g1 g2
  dsimp
  constructor <;> ring_nf

theorem parity_preserved {p q : Point} (h : Orbit p q) : EvenPair p ↔ EvenPair q := by
  induction h with
  | rel a b h =>
    rcases h with rfl | rfl
    · unfold EvenPair g1
      dsimp
      omega
    · unfold EvenPair g2
      dsimp
      omega
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂

theorem shear_preserves (k : ℤ) (p : Point) : OnSurface (shear k p) ↔ OnSurface p := by
  unfold OnSurface shear
  dsimp
  ring_nf

theorem shear_add (k l : ℤ) (p : Point) : shear k (shear l p) = shear (k+l) p := by
  simp only [shear, Prod.mk.injEq]
  refine ⟨by ring, trivial, by ring⟩

theorem shear_zero (p : Point) : shear 0 p = p := by
  simp [shear]

theorem orbit_g1 (p : Point) : Orbit p (g1 p) := .rel _ _ (Or.inl rfl)
theorem orbit_g2 (p : Point) : Orbit p (g2 p) := .rel _ _ (Or.inr rfl)
theorem orbit_one (p : Point) : Orbit p (shear 1 p) := by
  have e : g1 (g2 p) = shear 1 p := by
    simp only [g1, g2, shear, Prod.mk.injEq]
    refine ⟨by ring, trivial, by ring⟩
  rw [← e]
  exact .trans _ _ _ (orbit_g2 p) (orbit_g1 (g2 p))

theorem orbit_shear (k : ℤ) (p : Point) : Orbit p (shear k p) := by
  induction k using Int.induction_on with
  | zero => rw [shear_zero]; exact .refl _
  | succ k ih =>
    rw [add_comm, ← shear_add]
    exact .trans _ _ _ ih (orbit_one _)
  | pred k ih =>
    have e : shear 1 (shear (-(k : ℤ)-1) p) = shear (-(k : ℤ)) p := by
      rw [shear_add]
      congr 1
      ring
    have h := orbit_one (shear (-(k : ℤ)-1) p)
    rw [e] at h
    exact .trans _ _ _ ih (.symm _ _ h)

theorem reduce_y (p : Point) (hp : OnSurface p) (hy : p.2.1 ≠ 0) :
    ∃ q : Point, Orbit p q ∧ OnSurface q ∧ q.2.1.natAbs < p.2.1.natAbs := by
  let k := -((p.2.2-1) / p.2.1)
  let a := shear k p
  let d := (p.2.1.natAbs : ℤ)
  have hmod := Int.emod_add_ediv_mul (p.2.2-1) p.2.1
  have hz : a.2.2 = (p.2.2-1) % p.2.1 + 1 := by
    show p.2.2 + -((p.2.2-1) / p.2.1) * p.2.1 = _
    rw [neg_mul]
    omega
  have hd : 0 < d := by dsimp [d]; omega
  have h₀ : 1 ≤ a.2.2 := by rw [hz]; have := Int.emod_nonneg (p.2.2-1) hy; omega
  have h₁ : a.2.2 ≤ d := by
    rw [hz]
    have h := Int.emod_lt_abs (p.2.2-1) hy
    rw [Int.abs_eq_natAbs] at h
    dsimp [d]
    omega
  have hs : OnSurface a := (shear_preserves _ _).2 hp
  have hprod : a.1 * p.2.1 = a.2.2 ^ 2 - 1 := by
    change a.1 * p.2.1 - a.2.2 ^ 2 + 1 = 0 at hs
    linarith
  have hnn : 0 ≤ a.2.2 ^ 2 - 1 := by nlinarith
  have hac : (a.1.natAbs : ℤ) * d = a.2.2 ^ 2 - 1 := by
    have h := congrArg Int.natAbs hprod
    rw [Int.natAbs_mul] at h
    change (↑a.1.natAbs : ℤ) * ↑p.2.1.natAbs = _
    rw [← Nat.cast_mul, h, Int.natAbs_of_nonneg hnn]
  have hlt : a.1.natAbs < p.2.1.natAbs := by
    by_contra! h
    have he : d ≤ (a.1.natAbs : ℤ) := by
      dsimp [d]
      exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right he hd.le
    have hsq := mul_le_mul h₁ h₁ (by omega : 0 ≤ a.2.2) hd.le
    nlinarith
  exact ⟨g1 a, .trans _ _ _ (orbit_shear k p) (orbit_g1 a),
    ((generators_preserve a).1).2 ((shear_preserves _ _).2 hp), hlt⟩

theorem reach_zero_y (p : Point) (hp : OnSurface p) :
    ∃ q : Point, Orbit p q ∧ OnSurface q ∧ q.2.1 = 0 := by
  by_cases h : p.2.1 = 0
  · exact ⟨p, .refl _, hp, h⟩
  · obtain ⟨b, hb, hbs, hl⟩ := reduce_y p hp h
    obtain ⟨q, hq, hqs, hq0⟩ := reach_zero_y b hbs
    exact ⟨q, .trans _ _ _ hb hq, hqs, hq0⟩
termination_by p.2.1.natAbs

def evenRep : Point := (0, 0, 1)
def oddRep : Point := (1, 0, 1)

theorem normalize_zero (a z : ℤ) (hz : z = 1 ∨ z = -1) :
    Orbit (a, 0, z) (a % 2, 0, 1) := by
  have e : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hz with rfl | rfl
  · have h := orbit_shear (-(a / 2)) (a, 0, 1)
    convert h using 1
    simp [shear]
    have := Int.emod_add_ediv_mul a 2
    omega
  · have h := orbit_shear (a / 2) (a, 0, -1)
    have t : shear (a / 2) (a, 0, -1) = (a % 2, 0, -1) := by
      simp [shear]
      have := Int.emod_add_ediv_mul a 2
      omega
    rw [t] at h
    refine .trans _ _ _ h ?_
    rcases e with h0 | h1
    · rw [h0]
      exact orbit_g1 (0, 0, -1)
    · rw [h1]
      have h₂ : Orbit (0, 1, 1) (0, 1, -1) := by
        convert orbit_shear (-2) (0, 1, 1) using 1
        norm_num [shear]
      exact .trans _ _ _ (orbit_g1 (1, 0, -1))
        (.trans _ _ _ h₂ (orbit_g1 (0, 1, -1)))

theorem every_point_has_representative (p : Point) (hp : OnSurface p) :
    Orbit p evenRep ∨ Orbit p oddRep := by
  obtain ⟨⟨a,b,z⟩, hpq, hq, hb⟩ := reach_zero_y p hp
  change b = 0 at hb
  subst b
  have hs : z^2 = 1 := by
    unfold OnSurface at hq
    simp at hq
    linarith
  have hm : (z-1)*(z+1) = 0 := by nlinarith
  have hn := normalize_zero a z (by rcases mul_eq_zero.mp hm with h|h <;> omega)
  have h := Relation.EqvGen.trans _ _ _ hpq hn
  have e : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases e with e|e
  · rw [e] at h; exact Or.inl h
  · rw [e] at h; exact Or.inr h

theorem main (p q : Point) (hp : OnSurface p) (hq : OnSurface q) :
    Orbit p q ↔ (EvenPair p ↔ EvenPair q) := by
  refine ⟨parity_preserved, ?_⟩
  intro h
  rcases every_point_has_representative p hp with hp'|hp' <;>
    rcases every_point_has_representative q hq with hq'|hq'
  · exact .trans _ _ _ hp' (.symm _ _ hq')
  · have k := (parity_preserved hp').symm.trans (h.trans (parity_preserved hq'))
    norm_num [EvenPair, evenRep, oddRep] at k
  · have k := (parity_preserved hp').symm.trans (h.trans (parity_preserved hq'))
    norm_num [EvenPair, evenRep, oddRep] at k
  · exact .trans _ _ _ hp' (.symm _ _ hq')

theorem distinct_representatives :
    OnSurface evenRep ∧ OnSurface oddRep ∧ ¬ Orbit evenRep oddRep := by
  refine ⟨by norm_num [OnSurface, evenRep], by norm_num [OnSurface, oddRep], ?_⟩
  intro h
  have k := parity_preserved h
  norm_num [EvenPair, evenRep, oddRep] at k

theorem surface_preserved {p q : Point} (h : Orbit p q) :
    OnSurface p ↔ OnSurface q := by
  induction h with
  | rel a b h =>
    rcases h with rfl | rfl
    · exact (generators_preserve a).1.symm
    · exact (generators_preserve a).2.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂

/-- The permutations of integer triples induced by the given formulas. -/
def G1 : Equiv.Perm Point where
  toFun := g1
  invFun := g1
  left_inv := by rintro ⟨x,y,z⟩; simp [g1]
  right_inv := by rintro ⟨x,y,z⟩; simp [g1]

def inv2 (p : Point) : Point :=
  (p.2.1 + p.1 + 2 * p.2.2, p.1, -p.1 - p.2.2)

def G2 : Equiv.Perm Point where
  toFun := g2
  invFun := inv2
  left_inv := by
    rintro ⟨x,y,z⟩
    simp only [g2, inv2, Prod.mk.injEq]
    constructor
    · ring
    · exact ⟨trivial, by ring⟩
  right_inv := by
    rintro ⟨x,y,z⟩
    simp only [g2, inv2, Prod.mk.injEq]
    exact ⟨trivial, by ring, by ring⟩

def Generators : Set (Equiv.Perm Point) := {G1, G2}
def Generated : Subgroup (Equiv.Perm Point) := Subgroup.closure Generators

/-- An orbit for the group specified in the original question, using its image
in the permutation group. The free product has exactly this image. -/
def GroupOrbit (p q : Point) : Prop :=
  ∃ g : Equiv.Perm Point, g ∈ Generated ∧ g p = q

theorem orbit_eq_group_orbit (p q : Point) : Orbit p q ↔ GroupOrbit p q := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact ⟨G1, Subgroup.subset_closure (by simp [Generators]), rfl⟩
      · exact ⟨G2, Subgroup.subset_closure (by simp [Generators]), rfl⟩
    | refl => exact ⟨1, Generated.one_mem, rfl⟩
    | symm a b _ ih =>
      obtain ⟨g, hg, e⟩ := ih
      refine ⟨g⁻¹, Generated.inv_mem hg, ?_⟩
      rw [← e]
      exact g.symm_apply_apply a
    | trans a b c _ _ i₁ i₂ =>
      obtain ⟨g, hg, e⟩ := i₁
      obtain ⟨f, hf, h⟩ := i₂
      refine ⟨f * g, Generated.mul_mem hf hg, ?_⟩
      change f (g a) = c
      rw [e, h]
  · rintro ⟨g, hg, rfl⟩
    have h : ∀ a : Point, Orbit a (g a) := by
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        intro a
        have h : x = G1 ∨ x = G2 := by simpa [Generators] using hx
        rcases h with rfl | rfl
        · exact orbit_g1 a
        · exact orbit_g2 a
      | one => intro a; exact .refl a
      | mul x y _ _ ix iy =>
        intro a
        exact .trans _ _ _ (iy a) (ix (y a))
      | inv f _ hf =>
        intro a
        have h := hf (f⁻¹ a)
        change Orbit (f.symm a) (f (f.symm a)) at h
        rw [f.apply_symm_apply] at h
        exact .symm _ _ h
    exact h p

theorem action_preserves_surface (g : Equiv.Perm Point) (hg : g ∈ Generated)
    (p : Point) : OnSurface p ↔ OnSurface (g p) :=
  surface_preserved ((orbit_eq_group_orbit _ _).2 ⟨g, hg, rfl⟩)

/-- Full classification of the integral orbits. -/
theorem classification (p q : Point) (hp : OnSurface p) (hq : OnSurface q) :
    GroupOrbit p q ↔ (EvenPair p ↔ EvenPair q) :=
  (orbit_eq_group_orbit p q).symm.trans (main p q hp hq)

/-- Both orbit classes are nonempty, and the representatives are distinct. -/
theorem exactly_two :
    OnSurface evenRep ∧ OnSurface oddRep ∧
    (∀ p : Point, OnSurface p → GroupOrbit p evenRep ∨ GroupOrbit p oddRep) ∧
    ¬ GroupOrbit evenRep oddRep := by
  obtain ⟨he, ho, hn⟩ := distinct_representatives
  refine ⟨he, ho, ?_, fun h => hn ((orbit_eq_group_orbit _ _).2 h)⟩
  intro p hp
  exact (every_point_has_representative p hp).imp
    (orbit_eq_group_orbit _ _).1 (orbit_eq_group_orbit _ _).1

#print axioms MO254698.orbit_eq_group_orbit
#print axioms MO254698.classification
#print axioms MO254698.exactly_two
#print axioms MO254698.main
#print axioms MO254698.every_point_has_representative
#print axioms MO254698.distinct_representatives

end MO254698

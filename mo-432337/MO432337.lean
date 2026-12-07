import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.NormNum

namespace MO432337

open Finset
open Classical

noncomputable section

section CosetExpansion

variable {G R : Type} [Group G] [Fintype G] [CommSemiring R]

abbrev CyclicCoset (p : G) := G ⧸ Subgroup.zpowers p

local instance (p : G) : Fintype (CyclicCoset p) :=
  Fintype.ofSurjective QuotientGroup.mk QuotientGroup.mk_surjective

def coset (p q : G) : CyclicCoset p := QuotientGroup.mk q

/-- Invariance under the one-step right translation, equivalently under all its powers. -/
def Fixed (p : G) (S : Finset G) : Prop :=
  ∀ q : G, q ∈ S ↔ q*p ∈ S

omit [Fintype G] in
private theorem fixed_pow {p : G} {S : Finset G} (hf : Fixed p S) (k : ℕ) (q : G) :
    q ∈ S ↔ q*p^k ∈ S := by
  induction k with
  | zero => simp
  | succ k ih => exact ih.trans (by simpa [pow_succ,mul_assoc] using hf (q*p^k))

omit [Fintype G] in
private theorem fixed_zpow {p : G} {S : Finset G} (hf : Fixed p S) (k : ℤ) (q : G) :
    q ∈ S ↔ q*p^k ∈ S := by
  cases k with
  | ofNat k => simpa using fixed_pow hf k q
  | negSucc k =>
    have h := (fixed_pow hf (k+1) (q*(p^(k+1))⁻¹)).symm
    simpa [zpow_negSucc, mul_assoc] using h

omit [Fintype G] in
private theorem fixed_coset_eq {p a b : G} {S : Finset G} (hf : Fixed p S)
    (h : coset p a = coset p b) : a ∈ S ↔ b ∈ S := by
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp h)
  have hb : a*p^k = b := by rw [hk, mul_inv_cancel_left]
  rw [← hb]
  exact fixed_zpow hf k a

omit [Fintype G] in
private theorem coset_mul_generator (p q : G) : coset p q = coset p (q*p) := by
  apply QuotientGroup.eq.mpr
  rw [inv_mul_cancel_left]
  exact Subgroup.mem_zpowers p

def liftCosets (p : G) (T : Finset (CyclicCoset p)) : Finset G :=
  univ.filter fun q => coset p q ∈ T

theorem mem_liftCosets {p q : G} {T : Finset (CyclicCoset p)} :
    q ∈ liftCosets p T ↔ coset p q ∈ T := by simp [liftCosets]

theorem lift_fixed (p : G) (T : Finset (CyclicCoset p)) : Fixed p (liftCosets p T) := by
  intro q
  simp only [mem_liftCosets, coset_mul_generator p q]

theorem image_lift (p : G) (T : Finset (CyclicCoset p)) :
    (liftCosets p T).image (coset p) = T := by
  ext C
  constructor
  · rintro hc
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hc
    exact mem_liftCosets.mp hq
  · intro hc
    obtain ⟨q,rfl⟩ := QuotientGroup.mk_surjective C
    exact mem_image.mpr ⟨q,mem_liftCosets.mpr hc,rfl⟩

theorem lift_image {p : G} {S : Finset G} (hf : Fixed p S) :
    liftCosets p (S.image (coset p)) = S := by
  ext q
  rw [mem_liftCosets]
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    exact (fixed_coset_eq hf he).mp ha
  · intro h
    exact mem_image.mpr ⟨q,h,rfl⟩

def cosetWeight (p : G) (W : G → R) (C : CyclicCoset p) : R :=
  ∏ q ∈ univ.filter (fun q => coset p q = C), W q

def fixedSets (p : G) : Finset (Finset G) :=
  univ.powerset.filter (Fixed p)

theorem mem_fixedSets {p : G} {S : Finset G} : S ∈ fixedSets p ↔ Fixed p S := by
  simp [fixedSets]

private theorem coset_weight_prod (p : G) (W : G → R) (T : Finset (CyclicCoset p)) :
    (∏ C ∈ T, cosetWeight p W C) = ∏ q ∈ liftCosets p T, W q := by
  rw [← prod_fiberwise_of_maps_to (g := coset p) (t := T)
    (fun _ h => mem_liftCosets.mp h) W]
  apply prod_congr rfl
  intro C hC
  unfold cosetWeight
  apply congrArg (fun s : Finset G => ∏ q ∈ s, W q)
  ext q
  simp only [mem_filter, mem_univ, true_and, mem_liftCosets]
  exact ⟨fun he => ⟨he ▸ hC,he⟩,And.right⟩

/-- The coset product is the fixed-set generating polynomial for translation by p. -/
theorem coset_expansion (p : G) (W : G → R) :
    ∏ C : CyclicCoset p, (1+cosetWeight p W C) =
      ∑ S ∈ fixedSets p, ∏ q ∈ S, W q := by
  simp_rw [add_comm (1 : R), prod_add, prod_const_one, mul_one]
  refine sum_bij' (fun T _ => liftCosets p T) (fun S _ => S.image (coset p)) ?_ ?_ ?_ ?_ ?_
  · exact fun T _ => mem_fixedSets.mpr (lift_fixed p T)
  · simp
  · exact fun T _ => image_lift p T
  · exact fun _ h => lift_image (mem_fixedSets.mp h)
  · exact fun T _ => coset_weight_prod p W T

end CosetExpansion

section Translation

variable {G : Type} [Group G] [Fintype G]

def subsets : Finset (Finset G) := (univ : Finset G).powerset

def stabilizerSize (S : Finset G) : ℕ :=
  (univ.filter fun p => Fixed p S).card

def translate (a : G) : Equiv.Perm (Finset G) :=
  (Equiv.mulRight a).finsetCongr

omit [Fintype G] in
theorem translate_mem {a q : G} {S : Finset G} :
    q ∈ translate a S ↔ q*a⁻¹ ∈ S := by
  rw [translate,Equiv.finsetCongr_apply]
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    simpa [Equiv.coe_mulRight,mul_assoc] using hv
  · intro h
    exact mem_map.mpr ⟨q*a⁻¹,h,by simp [Equiv.coe_mulRight,mul_assoc]⟩

omit [Fintype G] in
theorem fixed_translate (a p : G) (S : Finset G) :
    Fixed p (translate a S) ↔ Fixed (a*p*a⁻¹) S := by
  constructor
  · intro h q
    have h' := h (q*a)
    simpa only [translate_mem, mul_assoc, mul_inv_cancel, mul_one] using h'
  · intro h q
    have h' := h (q*a⁻¹)
    simpa only [translate_mem, mul_assoc, inv_mul_cancel_left] using h'

theorem stabilizer_translate (a : G) (S : Finset G) :
    stabilizerSize (translate a S) = stabilizerSize S := by
  unfold stabilizerSize
  refine card_bij (fun p _ => a*p*a⁻¹) ?_ ?_ ?_
  · simpa only [mem_filter, mem_univ, true_and, fixed_translate]
      using fun (p : G) (h : Fixed (a*p*a⁻¹) S) => h
  · intro p _ q _ h
    exact mul_left_cancel (mul_right_cancel h)
  · intro p hp
    have hp' := (mem_filter.mp hp).2
    refine ⟨a⁻¹*p*a,mem_filter.mpr ⟨mem_univ _,?_⟩,by simp [mul_assoc]⟩
    exact (fixed_translate a _ S).mpr (by simpa [mul_assoc] using hp')

theorem sum_translate {R : Type} [AddCommMonoid R] (a : G) (f : Finset G → R) :
    ∑ S ∈ subsets, f (translate a S) = ∑ S ∈ subsets, f S := by
  refine sum_bij (fun S _ => translate a S) ?_ ?_ ?_ ?_
  · simp [subsets]
  · exact fun _ _ _ _ h => (translate a).injective h
  · intro S _
    exact ⟨(translate a).symm S, by simp [subsets], (translate a).apply_symm_apply _⟩
  · intros
    rfl

end Translation

section Formula

abbrev Permutation (n : ℕ) := Equiv.Perm (Fin n)
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

open MvPolynomial

def permWeight {n : ℕ} (p : Permutation n) : Poly n :=
  ∏ i : Fin n, X i ^ ((p i).val+1)

def exponents {n : ℕ} (S : Finset (Permutation n)) : Fin n → ℕ :=
  fun i => ∑ p ∈ S, ((p i).val+1)

def vecMonomial {n : ℕ} (d : Fin n → ℕ) : Poly n :=
  ∏ i : Fin n, X i ^ d i

theorem prod_permWeight {n : ℕ} (S : Finset (Permutation n)) :
    (∏ p ∈ S, permWeight p) = vecMonomial (exponents S) := by
  unfold permWeight vecMonomial exponents
  rw [prod_comm]
  simp_rw [prod_pow_eq_pow_sum]

theorem exponent_translate {n : ℕ} (a : Permutation n) (S : Finset (Permutation n)) :
    exponents (translate a S) = exponents S ∘ a := by
  funext i
  simp only [exponents,translate,Equiv.finsetCongr_apply,sum_map,
    Equiv.toEmbedding_apply,Equiv.coe_mulRight,Equiv.Perm.mul_apply,Function.comp_apply]

def rawCosetSum (n : ℕ) : Poly n :=
  ∑ p : Permutation n, ∏ C : CyclicCoset p, (1+cosetWeight p permWeight C)

theorem raw_eq_sum (n : ℕ) :
    rawCosetSum n = ∑ S ∈ (subsets : Finset (Finset (Permutation n))),
      stabilizerSize S • vecMonomial (exponents S) := by
  unfold rawCosetSum
  simp_rw [coset_expansion,prod_permWeight]
  change (∑ p : Permutation n, ∑ S ∈ subsets.filter (Fixed p), vecMonomial (exponents S)) = _
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter]
  simp [stabilizerSize]

/-- The monomial symmetric polynomial indexed by the multiset of entries of d.
Trailing zero exponents are included in the vector and add no factors. -/
def exponentOrbit {n : ℕ} (d : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  univ.image fun a : Permutation n => d ∘ a

def monomialSymmetric {n : ℕ} (d : Fin n → ℕ) : Poly n :=
  ∑ e ∈ exponentOrbit d, vecMonomial e

def multiplicityFactor {n : ℕ} (d : Fin n → ℕ) : ℕ :=
  (univ.filter fun a : Permutation n => d ∘ a = d).card

private theorem exponent_fiber_card {n : ℕ} (d : Fin n → ℕ) (b : Permutation n) :
    (univ.filter fun a : Permutation n => d ∘ a = d ∘ b).card = multiplicityFactor d := by
  unfold multiplicityFactor
  refine card_bij (fun a _ => a*b⁻¹) ?_ ?_ ?_
  · intro a ha
    have h := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    funext i
    have h' := congrFun h (b⁻¹ i)
    simpa [Equiv.Perm.mul_apply] using h'
  · exact fun _ _ _ _ h => mul_right_cancel h
  · intro a ha
    have h := (mem_filter.mp ha).2
    refine ⟨a*b,mem_filter.mpr ⟨mem_univ _,?_⟩,by simp⟩
    funext i
    exact congrFun h (b i)

theorem sum_translated_monomials {n : ℕ} (d : Fin n → ℕ) :
    (∑ a : Permutation n, vecMonomial (d ∘ a)) = multiplicityFactor d • monomialSymmetric d := by
  unfold monomialSymmetric
  rw [smul_sum]
  rw [← sum_fiberwise_of_maps_to' (g := fun a : Permutation n => d ∘ a)
    (t := exponentOrbit d) (fun _ h => mem_image_of_mem _ h) vecMonomial]
  apply sum_congr rfl
  intro e he
  obtain ⟨b,_,rfl⟩ := mem_image.mp he
  rw [sum_const,exponent_fiber_card]

/-- A monomial-basis expansion with integer coefficients before dividing by (n!)². -/
theorem cleared_formula (n : ℕ) :
    (Fintype.card (Permutation n)) • rawCosetSum n =
      ∑ S ∈ (subsets : Finset (Finset (Permutation n))),
        (stabilizerSize S * multiplicityFactor (exponents S)) • monomialSymmetric (exponents S) := by
  have havg (a : Permutation n) :
      (∑ S ∈ (subsets : Finset (Finset (Permutation n))),
        stabilizerSize S • vecMonomial (exponents S ∘ a)) = rawCosetSum n := by
    rw [raw_eq_sum]
    simpa only [stabilizer_translate, exponent_translate] using
      (sum_translate a fun S => stabilizerSize S • vecMonomial (exponents S))
  calc
    _ = ∑ a : Permutation n, ∑ S ∈ (subsets : Finset (Finset (Permutation n))),
          stabilizerSize S • vecMonomial (exponents S ∘ a) := by
          simp_rw [havg, sum_const, card_univ]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro S _
      rw [← smul_sum, sum_translated_monomials, mul_smul]

/-- The polynomial in the question, using one-based exponents. -/
def F (n : ℕ) : Poly n :=
  C ((n.factorial : ℚ)⁻¹) * rawCosetSum n

/-- A monomial-symmetric-basis answer to the question for every number of variables. -/
theorem monomial_formula (n : ℕ) :
    F n = C (((n.factorial : ℚ)^2)⁻¹) *
      ∑ S ∈ (subsets : Finset (Finset (Permutation n))),
        (stabilizerSize S * multiplicityFactor (exponents S)) • monomialSymmetric (exponents S) := by
  rw [F, ← cleared_formula, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hcast : (n.factorial : Poly n) = C (n.factorial : ℚ) := by simp
  rw [hcast, ← mul_assoc, ← map_mul]
  congr 2
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [pow_two, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hn, mul_one]

#print axioms coset_expansion
#print axioms cleared_formula
#print axioms monomial_formula

end Formula

end
end MO432337

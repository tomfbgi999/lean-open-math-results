import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Basic

namespace A342347

/-- Inclusion with multiplicity, as required by the examples of A342347. -/
def Admissible (previous candidate : ℕ) : Prop :=
  previous ∣ candidate ∧ previous < candidate ∧
    (Nat.digits 10 candidate).reverse = Nat.digits 10 candidate ∧
    (Nat.digits 10 previous).Subperm (Nat.digits 10 candidate)

/-- The least admissible palindromic multiple. -/
noncomputable def next (previous : ℕ) : ℕ :=
  sInf {candidate | Admissible previous candidate}

/-- One-based OEIS indexing. Index zero lies outside the sequence. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | n + 2 => next (a (n + 1))

/-- Appending a positive palindrome to itself makes the next search nonempty. -/
theorem admissible_exists {p : ℕ} (hp : 0 < p)
    (hpal : (Nat.digits 10 p).reverse = Nat.digits 10 p) :
    ∃ q, Admissible p q := by
  let q := p + 10 ^ (Nat.digits 10 p).length * p
  have hd : Nat.digits 10 q = Nat.digits 10 p ++ Nat.digits 10 p :=
    (Nat.digits_append_digits (b := 10) (n := p) (m := p) (by decide)).symm
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact dvd_add (dvd_refl p) (dvd_mul_left p _)
  · have hpos : 0 < 10 ^ (Nat.digits 10 p).length * p :=
      Nat.mul_pos (Nat.pow_pos (by decide)) hp
    exact Nat.lt_add_of_pos_right hpos
  · rw [hd, List.reverse_append, hpal]
  · rw [hd, List.subperm_iff_count]
    intro d
    rw [List.count_append]
    exact Nat.le_add_right _ _

theorem next_spec {p : ℕ} (hp : 0 < p)
    (hpal : (Nat.digits 10 p).reverse = Nat.digits 10 p) :
    Admissible p (next p) ∧ ∀ q, Admissible p q → next p ≤ q := by
  exact ⟨Nat.sInf_mem (admissible_exists hp hpal), fun _ h => Nat.sInf_le h⟩

theorem term_positive_palindrome (n : ℕ) :
    0 < a (n+1) ∧ (Nat.digits 10 (a (n+1))).reverse = Nat.digits 10 (a (n+1)) := by
  induction n with
  | zero => exact ⟨by decide +kernel, by decide +kernel⟩
  | succ n ih =>
    have h := (next_spec ih.1 ih.2).1
    exact ⟨ih.1.trans h.2.1, h.2.2.1⟩

theorem step_spec (n : ℕ) :
    Admissible (a (n+1)) (a (n+2)) ∧
      ∀ q, Admissible (a (n+1)) q → a (n+2) ≤ q := by
  obtain ⟨hp,hpal⟩ := term_positive_palindrome n
  exact next_spec hp hpal

def repunit (m : ℕ) : ℕ := (10^m - 1) / 9

def predicted (n : ℕ) : ℕ := 196930692 * repunit (2^(n-3))

def witness : ℕ :=
  2188118700099909000000099009090009009909990909900999999909000999000000009990009099999990099090999099009000909009900000009099900078118812

private theorem digit_support :
    (Nat.digits 10 (predicted 9)).toFinset = ({1, 2, 7, 8, 9} : Finset ℕ) := by
  decide +kernel

private theorem preserves_counts :
    (Nat.digits 10 (predicted 9)).Subperm (Nat.digits 10 witness) := by
  rw [List.subperm_iff_count]
  intro d
  by_cases hd : d ∈ Nat.digits 10 (predicted 9)
  · have h : d ∈ ({1, 2, 7, 8, 9} : Finset ℕ) := by
      rw [← digit_support, List.mem_toFinset]
      exact hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rw [List.count_eq_zero_of_not_mem hd]
    exact Nat.zero_le _

theorem witness_admissible : Admissible (predicted 9) witness := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, preserves_counts⟩

theorem witness_smaller : witness < predicted 10 := by
  decide +kernel

theorem step9 (h9 : a 9 = predicted 9) : a 10 < predicted 10 := by
  change next (a 9) < predicted 10
  rw [h9]
  exact (Nat.sInf_le witness_admissible).trans_lt witness_smaller

/-- Refutes the original all-indices conjecture using a multiplicity-counted witness. -/
theorem disproof : ¬ ∀ n : ℕ, 6 ≤ n → a n = predicted n := by
  intro h
  have hh := step9 (h 9 (by decide))
  exact (ne_of_lt hh) (h 10 (by decide))

#print axioms step_spec
#print axioms witness_admissible
#print axioms witness_smaller
#print axioms step9
#print axioms disproof

end A342347

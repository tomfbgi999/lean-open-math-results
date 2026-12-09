import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Basic

namespace A342346

/-- Inclusion with multiplicity, as required by the examples of A342346. -/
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
  | 1 => 4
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

def predicted (n : ℕ) : ℕ := 7568 * repunit (2^(n-3))

def witness : ℕ :=
  8408887888888798888879888888988888888898888889788888978888887888048

private theorem digit_support :
    (Nat.digits 10 (predicted 8)).toFinset = ({0, 4, 8} : Finset ℕ) := by
  decide +kernel

private theorem preserves_counts :
    (Nat.digits 10 (predicted 8)).Subperm (Nat.digits 10 witness) := by
  rw [List.subperm_iff_count]
  intro d
  by_cases hd : d ∈ Nat.digits 10 (predicted 8)
  · have h : d ∈ ({0, 4, 8} : Finset ℕ) := by
      rw [← digit_support, List.mem_toFinset]
      exact hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel
  · rw [List.count_eq_zero_of_not_mem hd]
    exact Nat.zero_le _

theorem witness_admissible : Admissible (predicted 8) witness := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, preserves_counts⟩

theorem witness_smaller : witness < predicted 9 := by
  decide +kernel

theorem step8 (h8 : a 8 = predicted 8) : a 9 < predicted 9 := by
  change next (a 8) < predicted 9
  rw [h8]
  exact (Nat.sInf_le witness_admissible).trans_lt witness_smaller

/-- Refutes the original all-indices conjecture using a multiplicity-counted witness. -/
theorem disproof : ¬ ∀ n : ℕ, 5 ≤ n → a n = predicted n := by
  intro h
  have hh := step8 (h 8 (by decide))
  exact (ne_of_lt hh) (h 9 (by decide))

#print axioms step_spec
#print axioms witness_admissible
#print axioms witness_smaller
#print axioms step8
#print axioms disproof

end A342346

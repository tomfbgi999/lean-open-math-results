import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic

namespace A356187Minus

def value {n : ℕ} (i j : Fin n) : ℕ :=
  (i.val + 1) * (j.val + 1) - 1

def Admissible {n : ℕ} (f : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, (value i (f i)).Prime) ∧ Function.Injective (fun i => value i (f i))

def Conjecture : Prop :=
  ∀ n : ℕ, 5 < n → ∃ f : Equiv.Perm (Fin n),
    (∀ i : Fin n, i.val = 0 → (f i).val = 2) ∧ Admissible f

private theorem symm {n : ℕ} (i j : Fin n) : value i j = value j i := by
  unfold value
  rw [Nat.mul_comm]

theorem prime_row : ∀ j : Fin 13, (value 12 j).Prime ↔ j = 7 := by
  decide +kernel

/-- This stronger statement does not impose the prescribed value of f(1). -/
theorem noPerm13 : ¬ ∃ f : Equiv.Perm (Fin 13), Admissible f := by
  rintro ⟨f, hp, hinj⟩
  have h12 : f 12 = 7 := (prime_row (f 12)).mp (hp 12)
  obtain ⟨i, hi⟩ := f.surjective (12 : Fin 13)
  have h7 : i = 7 := by
    apply (prime_row i).mp
    rw [symm]
    simpa only [hi] using hp i
  have h7' : f 7 = 12 := h7 ▸ hi
  have heq : (12 : Fin 13) = 7 := hinj (by
    change value 12 (f 12) = value 7 (f 7)
    rw [h12, h7', symm 12 7])
  exact (by decide : (12 : Fin 13) ≠ 7) heq

theorem minusDisproof : ¬ Conjecture := by
  intro h
  obtain ⟨f, _, hf⟩ := h 13 (by decide)
  exact noPerm13 ⟨f, hf⟩

#print axioms prime_row
#print axioms noPerm13
#print axioms minusDisproof

end A356187Minus

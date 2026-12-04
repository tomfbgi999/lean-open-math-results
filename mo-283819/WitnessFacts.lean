import ActualOrbit

namespace Mo283819
open Particle
open scoped ENNReal

local instance alphabetTopology : TopologicalSpace Cell := ⊥
local instance alphabetDiscrete : DiscreteTopology Cell := ⟨rfl⟩

theorem stream_continuous (d : ℤ) : Continuous (stream d) := by
  apply continuous_pi
  intro x
  let observation (c : Config) (p : Particle) : Bool :=
    decide (p ∈ c (x-d*velocity p))
  let cell (bits : Particle → Bool) : Cell := Finset.univ.filter (fun p => bits p = true)
  have hobs : Continuous observation := by
    apply continuous_pi
    intro p
    exact (continuous_of_discreteTopology (f := fun a : Cell => decide (p ∈ a))).comp
      (continuous_apply (x-d*velocity p))
  have hc : Continuous cell := continuous_of_discreteTopology
  have he : (fun c => stream d c x) = cell ∘ observation := by
    funext c
    ext p
    simp [cell, observation, stream]
  rw [he]
  exact hc.comp hobs

private theorem cellwise_continuous (f : Cell → Cell) :
    Continuous (fun c : Config => f ∘ c) := by
  apply continuous_pi
  intro x
  exact (continuous_of_discreteTopology (f := f)).comp (continuous_apply x)

theorem update_continuous : Continuous update :=
  (stream_continuous 1).comp (cellwise_continuous collision)

theorem reverse_update_continuous : Continuous reverseUpdate :=
  (cellwise_continuous collision.symm).comp (stream_continuous (-1))

theorem initial_weight : weight initial = 5 := by
  have hz (x : ℤ) (hx : x ∉ ({0,3,4,6} : Finset ℤ)) : initial x = ∅ := by
    by_contra h
    have hmem : x ∈ {x | initial x ≠ ∅} := h
    rw [initial_support] at hmem
    exact hx (by simpa using hmem)
  rw [weight, tsum_eq_sum (s := ({0,3,4,6} : Finset ℤ))]
  · have hpair : ({count,down} : Cell).card = 2 := by decide
    norm_num [initial, layout, Finset.sum_insert, Finset.card_insert_of_notMem, hpair]
  · intro x hx
    simp [hz x hx]

/-- The two scaling inequalities displayed in MO 283819. -/
def GrowthComparison (f g : ℕ → ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
    (∀ t, f t ≤ a * g (a*t)) ∧ (∀ t, g t ≤ b * f (b*t))

/-- A finite creature with irrational growth in a reversible, conservative
one-dimensional cellular automaton on a finite alphabet. -/
theorem reversible_irrational_exponent :
    ∃ (forward backward : Config → Config) (seed : Config) (r : ℝ),
      Continuous forward ∧ Continuous backward ∧
      Function.LeftInverse backward forward ∧ Function.RightInverse backward forward ∧
      (∀ c, forward (translate 1 c) = translate 1 (forward c)) ∧
      (∀ c, weight (forward c) = weight c) ∧
      Set.Finite {x | seed x ≠ ∅} ∧ weight seed = 5 ∧
      0 < r ∧ r < 1 ∧ (∀ a b : ℤ, b ≠ 0 → r ≠ (a : ℝ)/(b : ℝ)) ∧
      GrowthComparison (fun t : ℕ => ⌊1 + (t : ℝ)^r⌋₊) (orbitWidth forward seed) := by
  refine ⟨update, reverseUpdate, initial, exponent, update_continuous,
    reverse_update_continuous, reverse_update, update_reverse, update_translate 1,
    update_weight, ?_, initial_weight, exponent_pos, exponent_lt_one,
    exponent_ne_int_ratio, ?_⟩
  · rw [initial_support]
    simp
  · exact ⟨36,36,by decide,by decide,actual_growth_comparisons⟩

end Mo283819

#print axioms Mo283819.update_continuous
#print axioms Mo283819.reverse_update_continuous
#print axioms Mo283819.initial_weight

#print axioms Mo283819.reversible_irrational_exponent

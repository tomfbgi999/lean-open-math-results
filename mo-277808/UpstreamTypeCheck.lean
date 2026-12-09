import Threshold

/-!
Definitions of `Chordal` and `goodCount` from the statement on the upstream
revision 9d275e4785ec0a8a21c9d0d1a6d86cea0fc9f7a7 (Apache-2.0).
The upstream proof and the statement's placeholder are not imported.
-/
namespace UpstreamTypeCheck

def Chordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i j k, i < j → i < k → j ≠ k →
    G.Adj (e i) (e j) → G.Adj (e i) (e k) → G.Adj (e j) (e k)

noncomputable def goodCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun v =>
    (G.neighborSet v).ncard ≤ k * (G.induce (G.neighborSet v)).cliqueNum).card

theorem exact_upstream_target :
    ¬ (∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Chordal G →
        ε * (n : ℝ) ≤ (goodCount G k : ℝ)) :=
  MO277808.disproof

theorem counterexample_at_two :
    ¬ (∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Chordal G →
        ε * (n : ℝ) ≤ (goodCount G 2 : ℝ)) :=
  MO277808.noConstantAtTwo

theorem exact_uniform_cutoff (k : ℕ) :
    (∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Chordal G →
        ε * (n : ℝ) ≤ (goodCount G k : ℝ)) ↔ 3 ≤ k :=
  MO277808.uniform_iff k

#print axioms exact_uniform_cutoff
#print axioms exact_upstream_target
#print axioms counterexample_at_two

end UpstreamTypeCheck

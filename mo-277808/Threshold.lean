import MO277808
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option maxHeartbeats 1000000

open scoped BigOperators
open Finset SimpleGraph

namespace MO277808

private noncomputable abbrev localClique {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (G.induce (G.neighborSet v)).cliqueNum

private theorem local_lower {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (hc : G.IsClique C) (v : Fin n) (hv : v ∈ C) :
    C.card - 1 ≤ localClique G v := by
  classical
  let T := C.erase v
  have hN : ∀ u ∈ T, u ∈ G.neighborSet v := by
    intro u hu
    obtain ⟨hne, huC⟩ := mem_erase.mp hu
    exact hc hv huC hne.symm
  let S : Finset (G.neighborSet v) := T.attach.map ⟨fun u => ⟨u.val, hN u.val u.property⟩, by
    intro a b h
    exact Subtype.ext (congrArg (fun x : G.neighborSet v => x.val) h)⟩
  have hs : (G.induce (G.neighborSet v)).IsClique S := by
    intro a ha b hb hne
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    apply hc (mem_of_mem_erase x.property) (mem_of_mem_erase y.property)
    intro h
    exact hne (Subtype.ext h)
  have H := hs.card_le_cliqueNum
  simpa [S, T, card_erase_of_mem hv] using H

theorem bad_count_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hG : Chordal G)
    (k : ℕ) (hk : 2 ≤ k) :
    ((k : ℝ) - 1) * ((n : ℝ) - (goodCount G k : ℝ)) ≤ (n : ℝ) := by
  classical
  obtain ⟨e, he⟩ := hG
  let later (v : Fin n) := univ.filter fun u => e.symm v < e.symm u ∧ G.Adj v u
  let earlier (v : Fin n) := univ.filter fun u => e.symm u < e.symm v ∧ G.Adj u v
  have hL (v u : Fin n) : u ∈ later v ↔ e.symm v < e.symm u ∧ G.Adj v u := by
    simp [later]
  have hE (v u : Fin n) : u ∈ earlier v ↔ e.symm u < e.symm v ∧ G.Adj u v := by
    simp [earlier]
  have hvc (v : Fin n) : v ∉ later v := fun hv => lt_irrefl _ ((hL v v).mp hv).1
  have hC (v : Fin n) : G.IsClique (insert v (later v) : Finset (Fin n)) := by
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha
    · rcases mem_insert.mp hb with rfl | hb
      · exact (hab rfl).elim
      · exact ((hL _ _).mp hb).2
    · rcases mem_insert.mp hb with rfl | hb
      · exact ((hL _ _).mp ha).2.symm
      · obtain ⟨ha₁, ha₂⟩ := (hL _ _).mp ha
        obtain ⟨hb₁, hb₂⟩ := (hL _ _).mp hb
        have hne : e.symm a ≠ e.symm b := fun eq => hab (e.symm.injective eq)
        have h := he (e.symm v) (e.symm a) (e.symm b) ha₁ hb₁ hne
          (by simpa using ha₂) (by simpa using hb₂)
        simpa using h
  have hcard (v u : Fin n) (hu : u ∈ insert v (later v)) :
      (later v).card ≤ localClique G u := by
    have h := local_lower G _ (hC v) u hu
    simpa [card_insert_of_notMem (hvc v)] using h
  have hdeg (v : Fin n) : (G.neighborSet v).ncard = (later v).card + (earlier v).card := by
    have hd : Disjoint (later v) (earlier v) := by
      refine disjoint_left.mpr ?_
      intro a ha hb
      exact (not_lt_of_ge ((hE _ _).mp hb).1.le) ((hL _ _).mp ha).1
    have hu : (G.neighborSet v).toFinite.toFinset = later v ∪ earlier v := by
      ext a
      simp only [Set.Finite.mem_toFinset, mem_union, hL, hE, SimpleGraph.mem_neighborSet]
      constructor
      · intro ha
        rcases lt_or_gt_of_ne (fun eq => G.ne_of_adj ha (e.symm.injective eq)) with h | h
        · exact Or.inl ⟨h, ha⟩
        · exact Or.inr ⟨h, ha.symm⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact h
        · exact h.symm
    rw [Set.ncard_eq_toFinset_card, hu, card_union_of_disjoint hd]
  let weight (v : Fin n) : ℝ := 1 / (max 1 (localClique G v) : ℝ)
  have hw (v : Fin n) : 0 ≤ weight v := by
    dsimp [weight]
    positivity
  have hout (v : Fin n) : ∑ u ∈ later v, weight u ≤ 1 := by
    by_cases h0 : (later v).card = 0
    · simp [card_eq_zero.mp h0]
    have hd : (0 : ℝ) < ((later v).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    calc
      _ ≤ ∑ _u ∈ later v, (1 : ℝ) / ((later v).card : ℝ) := by
        apply sum_le_sum
        intro u hu
        have h := hcard v u (mem_insert_of_mem hu)
        have h' : ((later v).card : ℝ) ≤ (max 1 (localClique G u) : ℝ) := by
          exact_mod_cast h.trans (le_max_right _ _)
        exact one_div_le_one_div_of_le hd h'
      _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_one_div, div_self hd.ne']
  have hins : ∑ v : Fin n, ((earlier v).card : ℝ) * weight v ≤ (n : ℝ) := by
    calc
      _ = ∑ v : Fin n, ∑ u : Fin n, if v ∈ later u then weight v else 0 := by
        apply sum_congr rfl
        intro v _
        rw [← nsmul_eq_mul, ← sum_const]
        simp only [← sum_filter]
        congr 1
        ext u
        simp [hE, hL]
      _ = ∑ u : Fin n, ∑ v ∈ later u, weight v := by
        rw [sum_comm]
        simp
      _ ≤ ∑ _v : Fin n, (1 : ℝ) := sum_le_sum fun v _ => hout v
      _ = (n : ℝ) := by simp
  let bad := univ.filter (fun v : Fin n => ¬ (G.neighborSet v).ncard ≤ k * localClique G v)
  have hbcard : bad.card + goodCount G k = n := by
    simpa only [bad, goodCount, card_univ, Fintype.card_fin] using
      (Eq.trans (add_comm _ _) (card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun v => (G.neighborSet v).ncard ≤ k * localClique G v)))
  have hbad (v : Fin n) (hv : v ∈ bad) :
      (k : ℝ) - 1 ≤ ((earlier v).card : ℝ) * weight v := by
    have hv' := (mem_filter.mp hv).2
    have hlate := hcard v v (mem_insert_self _ _)
    rw [hdeg] at hv'
    have hpos : 0 < localClique G v := by
      by_contra! hz
      have hz' : localClique G v = 0 := by omega
      have hA : (earlier v).Nonempty := by
        apply card_pos.mp
        simp only [hz', Nat.mul_zero, not_le] at hv'
        omega
      obtain ⟨u, hu⟩ := hA
      have huv : v ∈ later u := (hL _ _).mpr ((hE _ _).mp hu)
      have hC' := hcard u v (mem_insert_of_mem huv)
      have hpos' := card_pos.mpr ⟨v, huv⟩
      omega
    have hcount : (k - 1) * localClique G v ≤ (earlier v).card := by
      have heq : (k - 1) * localClique G v + localClique G v = k * localClique G v := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      omega
    have hcount' : ((k : ℝ) - 1) * (localClique G v : ℝ) ≤ ((earlier v).card : ℝ) := by
      have hc' : (((k - 1 : ℕ) : ℝ) * (localClique G v : ℝ)) ≤
        ((earlier v).card : ℝ) := by exact_mod_cast hcount
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hc'
    have hp : (0 : ℝ) < (localClique G v : ℝ) := by exact_mod_cast hpos
    dsimp [weight]
    have hm : max (1 : ℝ) (localClique G v : ℝ) = (localClique G v : ℝ) :=
      max_eq_right (by exact_mod_cast (show 1 ≤ localClique G v by omega))
    rw [hm, mul_one_div]
    exact (le_div_iff₀ hp).mpr hcount'
  have hc : (bad.card : ℝ) = (n : ℝ) - (goodCount G k : ℝ) := by
    have h : (bad.card : ℝ) + (goodCount G k : ℝ) = (n : ℝ) := by exact_mod_cast hbcard
    linarith
  rw [← hc]
  calc
    _ = ∑ _v ∈ bad, ((k : ℝ) - 1) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ bad, ((earlier v).card : ℝ) * weight v := sum_le_sum hbad
    _ ≤ ∑ v : Fin n, ((earlier v).card : ℝ) * weight v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => by
        exact mul_nonneg (by positivity) (hw v)
    _ ≤ (n : ℝ) := hins

theorem good_fraction {n : ℕ} (G : SimpleGraph (Fin n)) (hG : Chordal G)
    (k : ℕ) (hk : 2 ≤ k) :
    (1 - 1 / ((k : ℝ) - 1)) * (n : ℝ) ≤ (goodCount G k : ℝ) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h : (n : ℝ) - (goodCount G k : ℝ) ≤ (n : ℝ) / ((k : ℝ) - 1) :=
    (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact bad_count_bound G hG k hk)
  rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
  linarith

theorem uniform_iff (k : ℕ) : HasUniformProportion k ↔ 3 ≤ k := by
  constructor
  · intro h
    by_contra! hlt
    apply noConstantAtTwo
    obtain ⟨ε, hε, h⟩ := h
    refine ⟨ε, hε, fun n G hG => (h n G hG).trans ?_⟩
    have hm : goodCount G k ≤ goodCount G 2 := by
      classical
      unfold goodCount
      apply card_le_card
      intro v hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact (mem_filter.mp hv).2.trans (Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast hm
  · intro hk
    have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    refine ⟨1 - 1 / ((k : ℝ) - 1), ?_, fun _ G hG => good_fraction G hG k (by omega)⟩
    have hp : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have h' : (1 : ℝ) / ((k : ℝ) - 1) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
    linarith

theorem half_at_three {n : ℕ} (G : SimpleGraph (Fin n)) (hG : Chordal G) :
    (n : ℝ) / 2 ≤ (goodCount G 3 : ℝ) := by
  have h := good_fraction G hG 3 (by decide)
  norm_num at h
  linarith

#print axioms half_at_three
#print axioms bad_count_bound
#print axioms good_fraction
#print axioms uniform_iff

end MO277808

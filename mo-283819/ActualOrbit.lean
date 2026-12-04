import StageFlights
import GrowthBounds
import Mathlib.Order.ConditionallyCompleteLattice.Finset

namespace Mo283819
open Particle
open scoped ENNReal

set_option maxHeartbeats 800000

theorem full_countdown (R C n : ℕ) (hC : 3 ≤ C) (hR : 2*C ≤ R)
    (hn : n ≤ C) :
    Run R (3*(R : ℤ)) (n*(2*R-n)) (clockFrame R C n) (clockFrame R C 0) := by
  induction n with
  | zero => simpa using Run.refl (R : ℤ) (3*(R : ℤ)) (clockFrame R C 0)
  | succ n ih =>
    have first := countdown_step R C n hC hR hn
    have rest := ih (by omega)
    apply (first.trans rest).cast_time
    apply Int.ofNat_inj.mp
    have hp : n+1 ≤ R := by omega
    have hq : n+1 ≤ 2*R := by omega
    have hr : n ≤ 2*R := by omega
    push_cast [Nat.cast_sub hp, Nat.cast_sub hq, Nat.cast_sub hr]
    ring

theorem stage_run (j : ℕ) :
    Run (radiusAt j) (3*(radiusAt j : ℤ)) (duration j)
      (clockFrame (radiusAt j) (countAt j) (countAt j))
      (clockFrame (radiusAt (j+1)) (countAt (j+1)) (countAt (j+1))) := by
  let R := radiusAt j
  let C := countAt j
  have hC : 3 ≤ C := by
    dsimp [C, countAt]
    have h : 1 ≤ (2 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
    omega
  have hR : 2*C ≤ R := by
    dsimp [R, C, radiusAt, countAt]
    have h : (2 : ℕ)^j ≤ 3^j := Nat.pow_le_pow_left (by decide) _
    omega
  have hq : C = 3 * 2^j := rfl
  have hk : R = 2 * (3 * 3^j) := by dsimp [R,radiusAt]; omega
  have h := (full_countdown R C C hC hR le_rfl).trans
    (resize R C (2^j) (3*3^j) hC hR hq hk)
  have hr' : radiusAt (j+1) = 3*R := by dsimp [radiusAt, R]; rw [pow_succ]; ring
  have hc' : countAt (j+1) = 2*C := by dsimp [countAt, C]; rw [pow_succ]; ring
  rw [hr',hc']
  exact h.cast_time (by unfold duration; dsimp [R,C]; omega)

theorem actual_stage (j : ℕ) :
    update^[startTime j] initial = clockFrame (radiusAt j) (countAt j) (countAt j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [startTime, Nat.add_comm (startTime j), Function.iterate_add_apply, ih]
    exact (stage_run j).arrives

theorem actual_between_stages (j t : ℕ) (hlo : startTime j ≤ t)
    (hhi : t < startTime (j+1)) :
    Fits (radiusAt j) (3*(radiusAt j : ℤ)) (update^[t] initial) := by
  have ht : t - startTime j < duration j := by
    simp only [startTime] at hhi
    omega
  have he : t = (t-startTime j)+startTime j := by omega
  nth_rw 1 [he]
  rw [Function.iterate_add_apply, actual_stage]
  exact (stage_run j).bounded _ ht

def particleDistances (c : Config) : Set ℕ :=
  {d | ∃ x y : ℤ, (c x).Nonempty ∧ (c y).Nonempty ∧ d = (x-y).natAbs}

noncomputable def orbitWidth (f : Config → Config) (seed : Config) (t : ℕ) : ℕ :=
  sSup (particleDistances (f^[t] seed))

noncomputable def actualWidth : ℕ → ℕ := orbitWidth update initial

private theorem particleDistances_le {lo : ℤ} {U : ℕ} {c : Config}
    (h : Fits lo (U : ℤ) c) (d : ℕ) (hd : d ∈ particleDistances c) : d ≤ U := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hd
  obtain ⟨ha0,haU⟩ := h.2.2 a ha
  obtain ⟨hb0,hbU⟩ := h.2.2 b hb
  omega

theorem width_of_fits {R U : ℕ} {c : Config} (h : Fits (R : ℤ) (U : ℤ) c) :
    R ≤ sSup (particleDistances c) ∧ sSup (particleDistances c) ≤ U := by
  obtain ⟨x,hx,hc⟩ := h.2.1
  have hs := particleDistances_le h
  have hmem : x.natAbs ∈ particleDistances c := ⟨x,0,hc,h.1,by simp⟩
  have hba : BddAbove (particleDistances c) := ⟨U,hs⟩
  exact ⟨le_csSup_of_le hba hmem (by omega), csSup_le ⟨_,hmem⟩ hs⟩

theorem actual_width_bounds (j t : ℕ) (hlo : startTime j ≤ t)
    (hhi : t < startTime (j+1)) :
    radiusAt j ≤ actualWidth t ∧ actualWidth t ≤ 3 * radiusAt j := by
  apply width_of_fits
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using actual_between_stages j t hlo hhi

/-- The width is attained by an occupied pair, and every occupied
pair's signed separation is bounded by this width. -/
theorem actual_width_is_maximum (t : ℕ) :
    let c := update^[t] initial
    (∃ a b : ℤ, (c a).Nonempty ∧ (c b).Nonempty ∧
        a-b = (actualWidth t : ℤ)) ∧
      ∀ a b : ℤ, (c a).Nonempty → (c b).Nonempty →
        a-b ≤ (actualWidth t : ℤ) := by
  dsimp only
  obtain ⟨j,hj,hjt⟩ := some_stage_contains t
  have hf : Fits (radiusAt j : ℤ) ((3*radiusAt j : ℕ) : ℤ) (update^[t] initial) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using actual_between_stages j t hj hjt
  have hs := particleDistances_le hf
  have hne : (particleDistances (update^[t] initial)).Nonempty :=
    ⟨0,0,0,hf.1,hf.1,by simp⟩
  have hfin : (particleDistances (update^[t] initial)).Finite :=
    (Set.finite_le_nat _).subset (fun _ h => hs _ h)
  obtain ⟨a,b,ha,hb,he⟩ := hne.csSup_mem hfin
  have he' : actualWidth t = (a-b).natAbs := he
  constructor
  · by_cases hab : b ≤ a
    · exact ⟨a,b,ha,hb,by omega⟩
    · exact ⟨b,a,hb,ha,by omega⟩
  · intro a b ha hb
    have hm : (a-b).natAbs ∈ particleDistances (update^[t] initial) := ⟨a,b,ha,hb,rfl⟩
    have hh : (a-b).natAbs ≤ actualWidth t := le_csSup hfin.bddAbove hm
    omega

theorem actual_growth_comparisons :
    (∀ t, targetGrowth t ≤ 36 * actualWidth (36*t)) ∧
      (∀ t, actualWidth t ≤ 36 * targetGrowth (36*t)) :=
  comparisons_from_width_bounds _ actual_width_bounds

end Mo283819

#print axioms Mo283819.actual_stage
#print axioms Mo283819.actual_width_bounds
#print axioms Mo283819.actual_growth_comparisons

#print axioms Mo283819.actual_width_is_maximum

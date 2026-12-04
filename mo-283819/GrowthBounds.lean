import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Mo283819

noncomputable def exponent : ℝ := Real.log 3 / Real.log 6

theorem exponent_pos : 0 < exponent := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem exponent_lt_one : exponent < 1 := by
  apply (div_lt_iff₀ (Real.log_pos (show 1 < (6 : ℝ) by norm_num))).mpr
  rw [one_mul]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem six_rpow_exponent : (6 : ℝ) ^ exponent = 3 := by
  have hlog : Real.log 6 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num), exponent, mul_comm (Real.log 6),
    div_mul_cancel₀ _ hlog]
  exact Real.exp_log (by norm_num)

/-- A strictly positive rational with this exponent would make an odd power of
3 equal an even power of 6. -/
theorem exponent_ne_nat_ratio (a b : ℕ) (hb : 0 < b) :
    exponent ≠ (a : ℝ) / (b : ℝ) := by
  intro h
  have ha : a ≠ 0 := by
    intro ha
    simp [ha] at h
    exact exponent_pos.ne' h
  have he : exponent * (b : ℝ) = a := (eq_div_iff (by positivity)).mp h
  have hp : (3 : ℝ) ^ b = (6 : ℝ) ^ a := by
    calc
      (3 : ℝ) ^ b = ((6 : ℝ) ^ exponent) ^ b := by rw [six_rpow_exponent]
      _ = (6 : ℝ) ^ (exponent * (b : ℝ)) := (Real.rpow_mul_natCast (by norm_num) _ _).symm
      _ = (6 : ℝ) ^ a := by rw [he, Real.rpow_natCast]
  have hnat : (3 : ℕ) ^ b = (6 : ℕ) ^ a := by exact_mod_cast hp
  have odd : Odd ((3 : ℕ) ^ b) := (show Odd (3 : ℕ) by decide).pow
  have even : Even ((6 : ℕ) ^ a) := (show Even (6 : ℕ) by decide).pow_of_ne_zero ha
  rw [← hnat] at even
  exact (Nat.not_even_iff_odd.mpr odd) even

theorem exponent_ne_int_ratio (a b : ℤ) (hb : b ≠ 0) :
    exponent ≠ (a : ℝ) / (b : ℝ) := by
  intro h
  have he := congrArg abs h
  have hc (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
    calc
      |(z : ℝ)| = ((|z| : ℤ) : ℝ) := Int.cast_abs.symm
      _ = ((z.natAbs : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) (Nat.cast_natAbs z).symm
      _ = (z.natAbs : ℝ) := Int.cast_natCast _
  rw [abs_of_pos exponent_pos, abs_div, hc, hc] at he
  exact exponent_ne_nat_ratio a.natAbs b.natAbs (by omega) he

def radiusAt (j : ℕ) : ℕ := 6 * 3^j
def countAt (j : ℕ) : ℕ := 3 * 2^j

/-- The exact stage duration simplifies to this formula after the
countdown and the three control flights. -/
def duration (j : ℕ) : ℕ :=
  let R := radiusAt j
  let C := countAt j
  C * (2*R - C) + 6*R + 6*C

def startTime : ℕ → ℕ
  | 0 => 0
  | j+1 => startTime j + duration j

private theorem duration_bounds (j : ℕ) :
    18 * 6^j ≤ duration j ∧ duration j ≤ 90 * 6^j := by
  have hp2 : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
  have hp3 : 1 ≤ 3^j := Nat.one_le_pow _ _ (by decide)
  have hc : 3 ≤ countAt j := by unfold countAt; omega
  have hr : 6 ≤ radiusAt j := by unfold radiusAt; omega
  have hCR : countAt j ≤ radiusAt j := by
    unfold radiusAt countAt
    have h : 2^j ≤ 3^j := Nat.pow_le_pow_left (by decide) _
    omega
  have hprod : radiusAt j * countAt j = 18 * 6^j := by
    unfold radiusAt countAt
    rw [show (6 : ℕ) = 3*2 by decide, mul_pow]
    ring
  have hlo : radiusAt j * countAt j ≤ duration j := by
    change radiusAt j * countAt j ≤ countAt j * (2 * radiusAt j - countAt j) + _ + _
    have hf : radiusAt j ≤ 2 * radiusAt j - countAt j := by omega
    calc
      _ = countAt j * radiusAt j := Nat.mul_comm _ _
      _ ≤ countAt j * (2 * radiusAt j - countAt j) := Nat.mul_le_mul_left _ hf
      _ ≤ _ := by omega
  have hhi : duration j ≤ 5 * (radiusAt j * countAt j) := by
    change countAt j * (2 * radiusAt j - countAt j) + _ + _ ≤ _
    have hf : countAt j * (2 * radiusAt j - countAt j) ≤ countAt j * (2 * radiusAt j) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith [Nat.mul_le_mul_left (2 * radiusAt j) hc,
      Nat.mul_le_mul_right (countAt j) hr]
  rw [hprod] at hlo hhi
  exact ⟨hlo, by simpa only [← Nat.mul_assoc] using hhi⟩

private theorem startTime_bounds (j : ℕ) :
    6^j ≤ startTime j + 1 ∧ startTime j + 18 ≤ 18 * 6^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨hl,hu⟩ := duration_bounds j
    rw [startTime, pow_succ]
    constructor <;> omega

/-- If the actual orbit has the two verified stage bounds, it satisfies the
power barriers at every time in that stage. The orbit itself is not used in
this arithmetic implication. -/
theorem power_barriers_in_stage (G : ℕ → ℕ) {j t : ℕ}
    (hj : startTime j ≤ t) (ht : t < startTime (j+1))
    (hlo : radiusAt j ≤ G t) (hhi : G t ≤ 3 * radiusAt j) :
    ((t : ℝ) + 1) ^ exponent ≤ 18 * (G t : ℝ) ∧
      (G t : ℝ) ≤ 18 * ((t : ℝ) + 1) ^ exponent := by
  have h0 : (6 : ℕ)^j ≤ t + 1 := (startTime_bounds j).1.trans (Nat.add_le_add_right hj 1)
  have h1 : t + 1 ≤ 108 * (6 : ℕ)^j := by
    have h := (startTime_bounds (j+1)).2
    rw [pow_succ] at h
    omega
  have h0' : (6 : ℝ)^j ≤ (t : ℝ) + 1 := by exact_mod_cast h0
  have h1' : (t : ℝ) + 1 ≤ 108 * (6 : ℝ)^j := by exact_mod_cast h1
  have hp : ((6 : ℝ)^j)^exponent = (3 : ℝ)^j := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 6), mul_comm,
      Real.rpow_mul_natCast (by norm_num), six_rpow_exponent]
  have ha := Real.rpow_le_rpow (by positivity) h0' exponent_pos.le
  have hb := Real.rpow_le_rpow (by positivity) h1' exponent_pos.le
  rw [hp] at ha
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 108) (by positivity), hp] at hb
  have hc : (108 : ℝ)^exponent ≤ 108 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (108:ℝ) by norm_num)
      exponent_lt_one.le
  have hlo' : 6 * (3 : ℝ)^j ≤ G t := by exact_mod_cast hlo
  have hhi' : (G t : ℝ) ≤ 18 * (3 : ℝ)^j := by
    unfold radiusAt at hhi
    rw [← Nat.mul_assoc] at hhi
    exact_mod_cast hhi
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (3 : ℝ)^j by positivity)]
  · nlinarith

private theorem duration_pos (j : ℕ) : 0 < duration j :=
  lt_of_lt_of_le (by positivity) (duration_bounds j).1

theorem some_stage_contains (t : ℕ) :
    ∃ j, startTime j ≤ t ∧ t < startTime (j+1) := by
  induction t with
  | zero =>
    exact ⟨0, by decide, by simpa [startTime] using duration_pos 0⟩
  | succ t ih =>
    obtain ⟨j,hl,hr⟩ := ih
    by_cases ht : t+1 < startTime (j+1)
    · exact ⟨j, by omega, ht⟩
    · have he : t+1 = startTime (j+1) := by omega
      exact ⟨j+1, he.ge, by rw [he]; exact Nat.lt_add_of_pos_right (duration_pos (j+1))⟩

noncomputable def targetGrowth (t : ℕ) : ℕ := ⌊1 + (t : ℝ)^exponent⌋₊

theorem floor_power_not_strictMono {r : ℝ} (hr : r < 1) :
    ¬ StrictMono (fun t : ℕ => ⌊1 + (t : ℝ)^r⌋₊) := by
  intro h
  have h12 := h (show (1 : ℕ) < 2 by decide)
  have h1 : ⌊1 + ((1 : ℕ) : ℝ)^r⌋₊ = 2 := by norm_num
  have h2 : ⌊1 + ((2 : ℕ) : ℝ)^r⌋₊ < 3 := by
    apply (Nat.floor_lt (by positivity : 0 ≤ 1 + ((2 : ℕ) : ℝ)^r)).mpr
    have hp := (Real.rpow_lt_rpow_left_iff (show 1 < (2 : ℝ) by norm_num)).mpr hr
    norm_num at hp ⊢
    linarith
  dsimp at h12
  rw [h1] at h12
  norm_num only [Nat.cast_ofNat] at h2 h12
  omega

theorem targetGrowth_monotone : Monotone targetGrowth := by
  intro a b h
  apply Nat.floor_le_floor
  apply add_le_add_right
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) exponent_pos.le

private theorem targetGrowth_bounds (t : ℕ) :
    ((t : ℝ) + 1)^exponent ≤ 2 * (targetGrowth t : ℝ) ∧
      (targetGrowth t : ℝ) ≤ 2 * ((t : ℝ)+1)^exponent := by
  have hfloor : (t : ℝ)^exponent ≤ (targetGrowth t : ℝ) := by
    have h := Nat.lt_floor_add_one (1 + (t : ℝ)^exponent)
    change 1 + (t : ℝ)^exponent < (targetGrowth t : ℝ) + 1 at h
    linarith
  have hup : (targetGrowth t : ℝ) ≤ 1 + (t : ℝ)^exponent := Nat.floor_le (by positivity)
  have hlt : (t : ℝ)^exponent ≤ ((t : ℝ)+1)^exponent :=
    Real.rpow_le_rpow (by positivity) (by linarith) exponent_pos.le
  have hone : 1 ≤ ((t : ℝ)+1)^exponent := by
    simpa using Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num)
      (show 1 ≤ (t : ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) t]) exponent_pos.le
  refine ⟨?_, by linarith⟩
  rcases t with _ | t
  · norm_num [targetGrowth, Real.zero_rpow exponent_pos.ne']
  · have ht : 1 ≤ ((t+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t
    have h1 : ((t+1 : ℕ) : ℝ)+1 ≤ 2 * ((t+1 : ℕ) : ℝ) := by linarith
    have hh := Real.rpow_le_rpow (by positivity) h1 exponent_pos.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)] at hh
    have h2 : (2 : ℝ)^exponent ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) exponent_lt_one.le
    exact hh.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans
      (mul_le_mul_of_nonneg_left hfloor (by norm_num)))

/-- Once the actual orbit is shown to satisfy the stage bounds, this supplies
the two exact quantified comparisons in MathOverflow 283819. -/
theorem comparisons_of_stage_bounds (G : ℕ → ℕ) (hmono : Monotone G)
    (hstage : ∀ j t, startTime j ≤ t → t < startTime (j+1) →
      radiusAt j ≤ G t ∧ G t ≤ 3 * radiusAt j) :
    (∀ t, targetGrowth t ≤ 36 * G (36*t)) ∧
      (∀ t, G t ≤ 36 * targetGrowth (36*t)) := by
  have hsame (t : ℕ) : targetGrowth t ≤ 36 * G t ∧ G t ≤ 36 * targetGrowth t := by
    obtain ⟨j, hjl, hjr⟩ := some_stage_contains t
    obtain ⟨hgl,hgu⟩ := hstage j t hjl hjr
    obtain ⟨hp,hq⟩ := power_barriers_in_stage G hjl hjr hgl hgu
    obtain ⟨hf,hg⟩ := targetGrowth_bounds t
    constructor
    · exact_mod_cast (show (targetGrowth t : ℝ) ≤ 36 * (G t : ℝ) by linarith)
    · exact_mod_cast (show (G t : ℝ) ≤ 36 * (targetGrowth t : ℝ) by linarith)
  constructor
  · intro t
    exact (hsame t).1.trans (Nat.mul_le_mul_left 36 (hmono (by omega)))
  · intro t
    exact (hsame t).2.trans (Nat.mul_le_mul_left 36 (targetGrowth_monotone (by omega)))

/-- The comparison only needs the stage bounds. In the first inequality use
the lower width bound at the scaled time itself. -/
theorem comparisons_from_width_bounds (G : ℕ → ℕ)
    (hstage : ∀ j t, startTime j ≤ t → t < startTime (j+1) →
      radiusAt j ≤ G t ∧ G t ≤ 3 * radiusAt j) :
    (∀ t, targetGrowth t ≤ 36 * G (36*t)) ∧
      (∀ t, G t ≤ 36 * targetGrowth (36*t)) := by
  have barrier (t : ℕ) :
      ((t : ℝ)+1)^exponent ≤ 18 * (G t : ℝ) ∧
      (G t : ℝ) ≤ 18 * ((t : ℝ)+1)^exponent := by
    obtain ⟨j, hjl, hjr⟩ := some_stage_contains t
    obtain ⟨hlo,hhi⟩ := hstage j t hjl hjr
    exact power_barriers_in_stage G hjl hjr hlo hhi
  constructor
  · intro t
    have hmono : ((t : ℝ)+1)^exponent ≤ (((36*t : ℕ) : ℝ)+1)^exponent := by
      apply Real.rpow_le_rpow (by positivity) _ exponent_pos.le
      have ht : t ≤ 36*t := by omega
      exact_mod_cast Nat.add_le_add_right ht 1
    have hf := (targetGrowth_bounds t).2
    have hg := (barrier (36*t)).1
    exact_mod_cast (show (targetGrowth t : ℝ) ≤ 36 * (G (36*t) : ℝ) by linarith)
  · intro t
    have hf := (targetGrowth_bounds t).1
    have hg := (barrier t).2
    have hh : G t ≤ 36 * targetGrowth t := by
      exact_mod_cast (show (G t : ℝ) ≤ 36 * (targetGrowth t : ℝ) by linarith)
    exact hh.trans (Nat.mul_le_mul_left _ (targetGrowth_monotone (by omega)))

end Mo283819

#print axioms Mo283819.exponent_ne_int_ratio
#print axioms Mo283819.power_barriers_in_stage
#print axioms Mo283819.comparisons_of_stage_bounds
#print axioms Mo283819.floor_power_not_strictMono

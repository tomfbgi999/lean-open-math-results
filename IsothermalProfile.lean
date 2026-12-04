import ArgumentObstruction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace TorusSections

/-- A positive periodic weight integrates to a global isothermal coordinate
with a translated period. -/
theorem periodic_coordinate {w : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hw : ContDiff ℝ 1 w) (hp : Function.Periodic w T)
    (hpos : ∀ s, 0 < w s) :
    ∃ (e : ℝ ≃o ℝ) (K : ℝ), 0 < K ∧ ((e : ℝ → ℝ) 0 = 0) ∧
      (∀ s, HasDerivAt (e : ℝ → ℝ) (w s) s) ∧
      (∀ s, e (s+T) = e s + K) ∧
      ContDiff ℝ 2 (e.symm : ℝ → ℝ) ∧
      (∀ a, HasDerivAt (e.symm : ℝ → ℝ) (w (e.symm a))⁻¹ a) := by
  let A (s : ℝ) := ∫ x in (0:ℝ)..s, w x
  let K := A T
  have hc := hw.continuous
  have dA (s : ℝ) : HasDerivAt A (w s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (dA s).continuousAt
  have hmono : StrictMono A := strictMono_of_deriv_pos fun s => by
    rw [(dA s).deriv]
    exact hpos s
  have hA0 : A 0 = 0 := by simp [A]
  have hK : 0 < K := by
    rw [← hA0]
    exact hmono hT
  have hshift (s : ℝ) : A (s+T) = A s + K := by
    simpa [A,K] using hp.intervalIntegral_add_eq_add 0 s (fun _ _ => hc.intervalIntegrable _ _)
  have multiple (n : ℤ) : A ((n:ℝ)*T) = (n:ℝ)*K := by
    simpa [A, K, zsmul_eq_mul] using
      hp.intervalIntegral_add_zsmul_eq n 0 (fun _ _ => hc.intervalIntegrable _ _)
  have hs : Function.Surjective A := by
    intro a
    let n : ℤ := ⌊a / K⌋
    have hlo : (n:ℝ)*K ≤ a := (le_div_iff₀ hK).mp (Int.floor_le _)
    have hhi : a < (n+1 : ℤ)*K := (div_lt_iff₀ hK).mp (by
      push_cast
      exact Int.lt_floor_add_one _)
    have he : (n:ℝ)*T ≤ ((n+1:ℤ):ℝ)*T := by
      push_cast
      nlinarith
    have hm : a ∈ Icc (A ((n:ℝ)*T)) (A (((n+1:ℤ):ℝ)*T)) := by
      rw [multiple, multiple]
      exact ⟨hlo,hhi.le⟩
    obtain ⟨s,-,hs⟩ := intermediate_value_Icc he hAc.continuousOn hm
    exact ⟨s,hs⟩
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective A hs
  have dB (a : ℝ) : HasDerivAt (e.symm : ℝ → ℝ) (w (e.symm a))⁻¹ a :=
    HasDerivAt.of_local_left_inverse e.symm.toHomeomorph.continuous.continuousAt
      (dA _) (hpos _).ne' (Filter.Eventually.of_forall e.apply_symm_apply)
  have derivativeB : deriv (e.symm : ℝ → ℝ) = fun a => (w (e.symm a))⁻¹ :=
    funext fun a => (dB a).deriv
  have hcB : ContDiff ℝ 1 (e.symm : ℝ → ℝ) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun a => (dB a).differentiableAt, ?_⟩
    rw [derivativeB]
    exact (hc.comp e.symm.toHomeomorph.continuous).inv₀ fun a => (hpos _).ne'
  have hB₂ : ContDiff ℝ 2 (e.symm : ℝ → ℝ) := by
    rw [show (2 : ℕ∞ω) = 1+1 by norm_num]
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨hcB.differentiable one_ne_zero, by simp, ?_⟩
    rw [derivativeB]
    exact (hw.comp hcB).inv fun a => (hpos _).ne'
  exact ⟨e,K,hK,hA0,dA,hshift,hB₂,dB⟩

private theorem deriv_periodic {f : ℝ → ℝ} {T : ℝ}
    (h : Function.Periodic f T) (hd : Differentiable ℝ f) :
    Function.Periodic (deriv f) T := by
  intro s
  have ha : HasDerivAt (fun x => f (x+T)) (deriv f (s+T)) s := by
    simpa [Function.comp_def] using
      (hd (s+T)).hasDerivAt.comp s ((hasDerivAt_id s).add_const T)
  rw [funext h] at ha
  exact ha.deriv.symm

def profileSpeed (r h : ℝ → ℝ) (s : ℝ) :=
  Real.sqrt ((deriv r s)^2+(deriv h s)^2)

/-- Any regular, positive-radius periodic profile has an isothermal
meridional coordinate. Both angular metric coefficients after the change
of coordinates are the square of the radius. -/
theorem isothermal_profile {r h : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hr₂ : ContDiff ℝ 2 r) (hh₂ : ContDiff ℝ 2 h)
    (hrT : Function.Periodic r T) (hhT : Function.Periodic h T)
    (hr : ∀ s, 0 < r s)
    (hreg : ∀ s, 0 < (deriv r s)^2+(deriv h s)^2) :
    ∃ (e : ℝ ≃o ℝ) (K : ℝ), 0 < K ∧
      (∀ s, HasDerivAt (e : ℝ → ℝ) (profileSpeed r h s / r s) s) ∧
      (∀ s, e (s+T) = e s + K) ∧
      ContDiff ℝ 2 (r ∘ e.symm) ∧ ContDiff ℝ 2 (h ∘ e.symm) ∧
      Function.Periodic (r ∘ e.symm) K ∧ Function.Periodic (h ∘ e.symm) K ∧
      ∀ a, (deriv (r ∘ e.symm) a)^2 + (deriv (h ∘ e.symm) a)^2 = (r (e.symm a))^2 := by
  let w := fun s => profileSpeed r h s / r s
  have dr := hr₂.differentiable (by norm_num)
  have dh := hh₂.differentiable (by norm_num)
  have hw : ContDiff ℝ 1 w := by
    apply ((((hr₂.deriv').pow 2).add ((hh₂.deriv').pow 2)).sqrt (fun s => (hreg s).ne')).div
    · exact hr₂.of_le (by norm_num)
    · exact fun s => (hr s).ne'
  have hwT : Function.Periodic w T := fun s => by
    simp [w, profileSpeed, deriv_periodic hrT dr s, deriv_periodic hhT dh s, hrT s]
  have hspos (s : ℝ) : 0 < profileSpeed r h s := Real.sqrt_pos.2 (hreg s)
  have hwpos (s : ℝ) : 0 < w s := div_pos (hspos s) (hr s)
  obtain ⟨e,K,hK,-,he,heT,hB₂,hB⟩ := periodic_coordinate hT hw hwT hwpos
  have heB (a : ℝ) : e.symm (a+K) = e.symm a + T := by
    apply e.injective
    rw [e.apply_symm_apply, heT, e.apply_symm_apply]
  refine ⟨e,K,hK,he,heT,hr₂.comp hB₂,hh₂.comp hB₂,?_,?_,?_⟩
  · intro a
    simpa only [Function.comp_apply, heB] using hrT (e.symm a)
  · intro a
    simpa only [Function.comp_apply, heB] using hhT (e.symm a)
  · intro a
    rw [((dr _).hasDerivAt.comp a (hB a)).deriv,
        ((dh _).hasDerivAt.comp a (hB a)).deriv]
    dsimp [w]
    have hsq := Real.sq_sqrt (hreg (e.symm a)).le
    change profileSpeed r h (e.symm a)^2 = _ at hsq
    field_simp [(hr (e.symm a)).ne', (hspos (e.symm a)).ne']
    linear_combination -hsq

end TorusSections

#print axioms TorusSections.periodic_coordinate
#print axioms TorusSections.isothermal_profile

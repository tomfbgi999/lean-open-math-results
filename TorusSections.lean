import IsothermalProfile
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open Set
namespace TorusSections

def source (r h : ℝ → ℝ) (s b : ℝ) : Point3 :=
  (r s * Real.cos b, r s * Real.sin b, h s)

/-- Actual coordinate derivatives of the revolution parametrization have
equal lengths and are orthogonal once the meridional speed is the radius. -/
theorem source_isothermal {r h : ℝ → ℝ}
    (hr : Differentiable ℝ r) (hh : Differentiable ℝ h)
    (hspeed : ∀ a, (deriv r a)^2 + (deriv h a)^2 = (r a)^2)
    (a b : ℝ) :
    ∃ A B : Point3,
      HasDerivAt (fun x => source r h x b) A a ∧
      HasDerivAt (source r h a) B b ∧
      A.1^2 + A.2.1^2 + A.2.2^2 = (r a)^2 ∧
      B.1^2 + B.2.1^2 + B.2.2^2 = (r a)^2 ∧
      A.1 * B.1 + A.2.1 * B.2.1 + A.2.2 * B.2.2 = 0 := by
  let A : Point3 := (deriv r a * Real.cos b, deriv r a * Real.sin b, deriv h a)
  let B : Point3 := (-r a * Real.sin b, r a * Real.cos b, 0)
  refine ⟨A, B, ?_, ?_, ?_⟩
  · exact ((hr a).hasDerivAt.mul_const _).prodMk
      (((hr a).hasDerivAt.mul_const _).prodMk (hh a).hasDerivAt)
  · have hx := (Real.hasDerivAt_cos b).const_mul (r a)
    have hy := (Real.hasDerivAt_sin b).const_mul (r a)
    change HasDerivAt (fun x => (r a * Real.cos x, r a * Real.sin x, h a)) B b
    simpa only [B, mul_neg, neg_mul] using hx.prodMk
      (hy.prodMk (hasDerivAt_const (x := b) (h a)))
  · obtain ⟨hα,hβ,hαβ⟩ := revolution_metric (r a) (deriv r a) (deriv h a) b
    simpa [A,B,hspeed a] using And.intro hα (And.intro hβ hαβ)

def inAxisPlane (c d : ℝ) (q : Point3) : Prop :=
  c * q.2.1 + d * q.2.2 = 0

/-- Each plane has the same section image. Planes are specified by their
equations c*y + d*z = 0, with (c,d) nonzero. -/
def SameSectionImages (r h : ℝ → ℝ) (F : ℝ × ℝ → Point3) : Prop :=
  ∀ c d : ℝ, c ≠ 0 ∨ d ≠ 0 →
    F '' {x : ℝ × ℝ | inAxisPlane c d (source r h x.1 x.2)} =
      {q : Point3 | sphereEquation q ∧ inAxisPlane c d q}

/-- The obstruction for a regular closed meridional profile with positive
radius. The analytic map is expressed through its ordinary stereographic
charts in the isothermal coordinate obtained from the induced metric.

A nonconstant holomorphic branched map on the torus has these chart
properties on the strip. The statement rules out the image equality even
without imposing a degree, global periodicity of the map, or injectivity of
the generating profile. -/
theorem no_torus_of_revolution_section_map {r h : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hr₂ : ContDiff ℝ 2 r) (hh₂ : ContDiff ℝ 2 h)
    (hrT : Function.Periodic r T) (hhT : Function.Periodic h T)
    (hr : ∀ s, 0 < r s)
    (hreg : ∀ s, 0 < (deriv r s)^2+(deriv h s)^2) :
    ∃ e : ℝ ≃o ℝ,
      (∀ s, HasDerivAt (e : ℝ → ℝ) (profileSpeed r h s / r s) s) ∧
      (∀ a b : ℝ, ∃ A B : Point3,
        HasDerivAt (fun x => source r h (e.symm x) b) A a ∧
        HasDerivAt (source r h (e.symm a)) B b ∧
        A.1^2 + A.2.1^2 + A.2.2^2 = (r (e.symm a))^2 ∧
        B.1^2 + B.2.1^2 + B.2.2^2 = (r (e.symm a))^2 ∧
        A.1 * B.1 + A.2.1 * B.2.1 + A.2.2 * B.2.2 = 0) ∧
      ¬ ∃ F : ℝ × ℝ → Point3,
        SphereCharts (fun w : ℂ => F (e.symm w.re, w.im)) ∧ SameSectionImages r h F := by
  obtain ⟨e,K,hK,he,-,hrc,hhc,hrp,hhp,hm⟩ :=
    isothermal_profile hT hr₂ hh₂ hrT hhT hr hreg
  refine ⟨e,he,?_,?_⟩
  · exact source_isothermal (hrc.differentiable (by norm_num))
      (hhc.differentiable (by norm_num)) hm
  · rintro ⟨F,hF,hsect⟩
    have hne : ∃ a, h a ≠ 0 := by
      by_contra! hz
      obtain ⟨s,-,hs⟩ := periodic_has_stationary_nonzero hT hrT
        (hr₂.differentiable (by norm_num)) ⟨0,(hr 0).ne'⟩
      have hh : h = fun _ => 0 := funext hz
      have hp := hreg s
      rw [hs,hh] at hp
      simp at hp
    have hne' : ∃ a, (h ∘ e.symm) a ≠ 0 := by
      obtain ⟨s,hs⟩ := hne
      exact ⟨e s, by simpa using hs⟩
    apply no_section_preserving_sphere_map hK (r := r ∘ e.symm)
      (zheight := h ∘ e.symm) (fun a => hr _) hrp hhp hrc hhc hne'
    refine ⟨_,hF,?_⟩
    intro w hw
    let q := source r h (e.symm w.re) w.im
    have hy : q.2.1 ≠ 0 := mul_ne_zero (hr _).ne'
      (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2).ne'
    have hplane : inAxisPlane (-q.2.2) q.2.1 q := by
      unfold inAxisPlane
      ring
    have him : F (e.symm w.re,w.im) ∈
        F '' {x : ℝ × ℝ | inAxisPlane (-q.2.2) q.2.1 (source r h x.1 x.2)} :=
      ⟨(e.symm w.re,w.im),hplane,rfl⟩
    rw [hsect (-q.2.2) q.2.1 (Or.inr hy)] at him
    have hh := him.2
    unfold inAxisPlane at hh
    change q.2.1 * (F (e.symm w.re,w.im)).2.2 =
      q.2.2 * (F (e.symm w.re,w.im)).2.1
    linarith

end TorusSections

#print axioms TorusSections.no_torus_of_revolution_section_map

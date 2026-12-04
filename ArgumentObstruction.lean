import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section

open Complex Set Filter Topology
namespace TorusSections

def strip : Set ℂ := {z | 0 < z.im ∧ z.im < Real.pi}

def planeVector (u : ℝ → ℝ) (z : ℂ) : ℂ :=
  (Real.sin z.im : ℂ) + (u z.re : ℂ) * I

def step (z d : ℂ) (t : ℝ) : ℂ := z + (t : ℂ) * d

lemma strip_open : IsOpen strip :=
  (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) Real.pi)).preimage Complex.continuous_im

lemma planeVector_ne (u : ℝ → ℝ) {z : ℂ} (hz : z ∈ strip) : planeVector u z ≠ 0 := by
  have hpos : 0 < Real.sin z.im := Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
  intro he
  have hre := congrArg Complex.re he
  simp only [planeVector, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
    Complex.zero_re] at hre
  exact hpos.ne' hre

lemma step_zero (z d : ℂ) : step z d 0 = z := by simp [step]

lemma continuous_step (z d : ℂ) : Continuous (step z d) := by unfold step; fun_prop

lemma step_mem {z : ℂ} (d : ℂ) (hz : z ∈ strip) :
    ∀ᶠ t in 𝓝 (0 : ℝ), step z d t ∈ strip := by
  apply (continuous_step z d).continuousAt
  rw [step_zero]
  exact strip_open.mem_nhds hz

lemma hasDerivAt_step {f : ℂ → ℂ} {z c : ℂ} (h : HasDerivAt f c z) (d : ℂ) :
    HasDerivAt (fun t : ℝ => f (step z d t)) (c*d) 0 := by
  have hshift : HasDerivAt (fun w : ℂ => z + w * d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const d).const_add z)
  have h' : HasDerivAt (fun w : ℂ => f (z + w * d)) (c*d) 0 :=
    (by simpa using h : HasDerivAt f c (z + (0 : ℂ) * d)).comp 0 hshift
  exact h'.comp_ofReal

lemma angle_deriv_of_ratio_real {f g : ℝ → ℂ} {a b : ℂ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (hr : ∀ᶠ t in 𝓝 (0 : ℝ), ((f t) / (g t)).im = 0) :
    (a / f 0).im = (b / g 0).im := by
  let q := f 0 / g 0
  let k := (a * g 0 - f 0 * b) / (g 0)^2
  have hq : q.im = 0 := hr.self_of_nhds
  have h := hf.div hg hg0
  have hk : k.im = 0 := by
    have hh : HasDerivAt (fun t : ℝ => (f t / g t).im) k.im 0 := by
      simpa [k, Function.comp_def, Pi.div_apply] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h
    exact hh.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hr)
  have hquot : k / q = a / f 0 - b / g 0 := by
    dsimp [k,q]
    field_simp
  apply sub_eq_zero.mp
  rw [← Complex.sub_im, ← hquot, Complex.div_im, hk, hq]
  simp

lemma der_vector_one {u : ℝ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z.re) :
    HasDerivAt (fun t : ℝ => planeVector u (step z 1 t))
      (Complex.ofReal (deriv u z.re) * I) 0 := by
  have h : HasDerivAt (fun t : ℝ => u (z.re + t)) (deriv u z.re) 0 := by
    have hh : HasDerivAt u (deriv u z.re) (z.re + (0 : ℝ)) := by simpa using hu.hasDerivAt
    simpa [Function.comp_def] using hh.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add z.re)
  simpa [planeVector, step] using
    ((h.ofReal_comp.mul_const I).const_add (Real.sin z.im : ℂ))

lemma der_vector_I (u : ℝ → ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => planeVector u (step z I t)) (Real.cos z.im : ℂ) 0 := by
  have h : HasDerivAt (fun t : ℝ => Real.sin (z.im + t)) (Real.cos z.im) 0 := by
    have hh : HasDerivAt Real.sin (Real.cos z.im) (z.im + (0 : ℝ)) := by
      simpa using Real.hasDerivAt_sin z.im
    simpa [Function.comp_def] using hh.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add z.im)
  simpa [planeVector, step] using h.ofReal_comp.add_const ((u z.re : ℂ) * I)

def logarithmicDeriv (f : ℂ → ℂ) (z : ℂ) := deriv f z / f z

lemma logarithmicDeriv_parts {u : ℝ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z.re) (hz : z ∈ strip)
    (hf : AnalyticAt ℂ f z) (hf0 : f z ≠ 0)
    (hline : ∀ᶠ w in 𝓝 z, (f w / planeVector u w).im = 0) :
    (logarithmicDeriv f z).im = Real.sin z.im * deriv u z.re /
      (Real.sin z.im ^ 2 + u z.re ^ 2) ∧
    (logarithmicDeriv f z).re = -u z.re * Real.cos z.im /
      (Real.sin z.im ^ 2 + u z.re ^ 2) := by
  have h0 := planeVector_ne u hz
  have hline_step (d : ℂ) : ∀ᶠ t in 𝓝 (0 : ℝ),
      (f (step z d t) / planeVector u (step z d t)).im = 0 :=
    by
      have he : ContinuousAt (step z d) (0 : ℝ) := (continuous_step z d).continuousAt
      rw [← step_zero z d] at hline
      exact he.eventually hline
  have hf' := hf.differentiableAt.hasDerivAt
  have him := angle_deriv_of_ratio_real
    (hasDerivAt_step hf' 1) (der_vector_one hu) (by simpa [step_zero] using hf0)
    (by simpa [step_zero] using h0) (hline_step 1)
  have hre := angle_deriv_of_ratio_real
    (hasDerivAt_step hf' I) (der_vector_I u z) (by simpa [step_zero] using hf0)
    (by simpa [step_zero] using h0) (hline_step I)
  rw [step_zero, mul_one] at him
  rw [step_zero, mul_comm (deriv f z) I, mul_div_assoc, mul_im] at hre
  simp only [I_re, I_im, zero_mul, one_mul, zero_add] at hre
  constructor
  · change (deriv f z / f z).im = _
    rw [him]
    simp [planeVector, Complex.div_im, Complex.normSq_apply, pow_two, mul_comm, -Complex.ofReal_sin, -Complex.ofReal_cos]
  · change (deriv f z / f z).re = _
    rw [hre]
    simp [planeVector, Complex.div_im, Complex.normSq_apply, pow_two, mul_comm, -Complex.ofReal_sin, -Complex.ofReal_cos, neg_div]

lemma stationary_identity {u : ℝ → ℝ} {f : ℂ → ℂ} {a b : ℝ}
    (hu : ContDiff ℝ 2 u) (ha : deriv u a = 0) (hb0 : 0 < b) (hbπ : b < Real.pi)
    (hf : AnalyticOnNhd ℂ f strip) (hn : ∀ z ∈ strip, f z ≠ 0)
    (hline : ∀ z ∈ strip, (f z / planeVector u z).im = 0) :
    (deriv (deriv u) a + u a) * (Real.sin b^2 + (u a)^2) =
      -2 * u a * Real.cos b^2 := by
  let z : ℂ := ⟨a,b⟩
  let G := logarithmicDeriv f
  let v := Real.sin b
  let c := Real.cos b
  let q := v^2 + (u a)^2
  have hz : z ∈ strip := ⟨hb0, hbπ⟩
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv u) := hu.deriv'.differentiable one_ne_zero
  have hv : 0 < v := Real.sin_pos_of_pos_of_lt_pi hb0 hbπ
  have hq : 0 < q := by dsimp [q]; positivity
  have gA : AnalyticAt ℂ G z := (hf z hz).deriv.div (hf z hz) (hn z hz)
  have gD := gA.differentiableAt.hasDerivAt
  have parts (w : ℂ) (hw : w ∈ strip) :=
    logarithmicDeriv_parts (hd w.re) hw (hf w hw) (hn w hw)
      (Filter.eventually_of_mem (strip_open.mem_nhds hw) hline)
  have same1 : ∀ᶠ t in 𝓝 (0 : ℝ), (G (step z 1 t)).im =
      v * deriv u (a+t) / (v^2 + (u (a+t))^2) := by
    filter_upwards [step_mem 1 hz] with t ht
    simpa [step, z, v, G] using (parts _ ht).1
  have sameI : ∀ᶠ t in 𝓝 (0 : ℝ), (G (step z I t)).re =
      -u a * Real.cos (b+t) / ((Real.sin (b+t))^2 + (u a)^2) := by
    filter_upwards [step_mem I hz] with t ht
    simpa [step, z, G] using (parts _ ht).2
  have d1 : HasDerivAt (fun t : ℝ => (G (step z 1 t)).im) (deriv G z).im 0 := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_step gD 1)
  have dI : HasDerivAt (fun t : ℝ => (G (step z I t)).re) (-(deriv G z).im) 0 := by
    simpa [Complex.mul_re, Function.comp_def] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_step gD I)
  have shifted {h : ℝ → ℝ} {x : ℝ} (hh : DifferentiableAt ℝ h x) :
      HasDerivAt (fun t : ℝ => h (x+t)) (deriv h x) 0 := by
    have h0 : HasDerivAt h (deriv h x) (x+(0:ℝ)) := by simpa using hh.hasDerivAt
    simpa [Function.comp_def] using h0.comp 0 ((hasDerivAt_id (0:ℝ)).const_add x)
  have den1 := ((shifted (hd a)).pow 2).const_add (v^2)
  have num1 := (shifted (hd' a)).const_mul v
  have q1 := num1.div den1 (by simpa [q] using hq.ne')
  have e1 : (deriv G z).im = v * deriv (deriv u) a / q := by
    have h := (d1.congr_of_eventuallyEq (Filter.EventuallyEq.symm same1)).unique q1
    simp only [Pi.pow_apply, add_zero, Nat.reduceSub, pow_one, ha, mul_zero, sub_zero] at h
    rw [h]
    change _ / q^2 = _
    field_simp [hq.ne']
    ring
  have dbsin : HasDerivAt (fun t : ℝ => Real.sin (b+t)) c 0 := by
    simpa [c, Real.deriv_sin] using shifted (Real.differentiable_sin b)
  have dbcos : HasDerivAt (fun t : ℝ => Real.cos (b+t)) (-v) 0 := by
    simpa [v, Real.deriv_cos] using shifted (Real.differentiable_cos b)
  have denI := (dbsin.pow 2).add_const ((u a)^2)
  have numI := dbcos.const_mul (-u a)
  have qI := numI.div denI (by simpa [q, v] using hq.ne')
  have eI : -(deriv G z).im =
      (((-u a)*(-v))*q - (-u a)*c*(2*v*c)) / q^2 := by
    have h := (dI.congr_of_eventuallyEq (Filter.EventuallyEq.symm sameI)).unique qI
    simpa [q, v, c, pow_one] using h
  rw [e1] at eI
  field_simp [hq.ne'] at eI
  change (deriv (deriv u) a + u a) * q = -2 * u a * c^2
  nlinarith [eI]

theorem periodic_has_stationary_nonzero {u : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic u T)
    (hu : Differentiable ℝ u) (hn : ∃ x, u x ≠ 0) :
    ∃ a, u a ≠ 0 ∧ deriv u a = 0 := by
  let h : ℝ → ℝ := fun x => (u x)^2
  have hper : Function.Periodic h T := fun x => by simp [h, hp x]
  have hc : Continuous h := hu.continuous.pow 2
  obtain ⟨a, ha, haMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT.le) hc.continuousOn
  have hglobal (x : ℝ) : h x ≤ h a := by
    obtain ⟨y, hy, he⟩ := hper.exists_mem_Ico₀ hT x
    rw [he]
    exact haMax ⟨hy.1, hy.2.le⟩
  obtain ⟨x,hx⟩ := hn
  have hna : u a ≠ 0 := by
    intro hzero
    have hi := hglobal x
    dsimp [h] at hi
    rw [hzero, zero_pow (by decide)] at hi
    exact (not_le_of_gt (sq_pos_of_ne_zero hx)) hi
  have hmax : IsLocalMax h a := Filter.Eventually.of_forall hglobal
  have hd := ((hu a).hasDerivAt.pow 2).deriv
  change deriv h a = _ at hd
  rw [hmax.deriv_eq_zero] at hd
  refine ⟨a,hna, ?_⟩
  have hmul : 2 * u a * deriv u a = 0 := by simpa using hd.symm
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hna)

theorem no_section_preserving_holomorphic {u : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hup : Function.Periodic u T) (hu : ContDiff ℝ 2 u)
    (hunu : ∃ x, u x ≠ 0) :
    ¬ ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f strip ∧
      (∀ z ∈ strip, f z ≠ 0) ∧ (∀ z ∈ strip, (f z / planeVector u z).im = 0) := by
  rintro ⟨f,hf,hn,hline⟩
  obtain ⟨a,hua,ha⟩ := periodic_has_stationary_nonzero hT hup
    (hu.differentiable (by norm_num)) hunu
  have hp := Real.pi_pos
  have h1 := stationary_identity hu ha (b := Real.pi/2) (by linarith) (by linarith) hf hn hline
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two] at h1
  have hs : deriv (deriv u) a + u a = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (by positivity : (1:ℝ)^2 + (u a)^2 ≠ 0)
    simpa using h1
  have h2 := stationary_identity hu ha (b := Real.pi/4) (by linarith) (by linarith) hf hn hline
  rw [hs, zero_mul] at h2
  have hc : Real.cos (Real.pi/4) ≠ 0 := (Real.cos_pos_of_mem_Ioo (by constructor <;> linarith)).ne'
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hua) (pow_ne_zero 2 hc)) h2.symm

end TorusSections

namespace TorusSections

abbrev Point3 := ℝ × ℝ × ℝ

def sphereEquation (p : Point3) : Prop := p.1^2 + p.2.1^2 + p.2.2^2 = 1

def revolve (radius height : ℝ → ℝ) (w : ℂ) : Point3 :=
  (radius w.re * Real.cos w.im, radius w.re * Real.sin w.im, height w.re)

def sameAxisPlane (p q : Point3) : Prop := p.2.1 * q.2.2 = p.2.2 * q.2.1

def fromNegativePole (p : Point3) : ℂ := ⟨p.2.1 / (1+p.1), p.2.2 / (1+p.1)⟩

def fromPositivePole (p : Point3) : ℂ := ⟨p.2.1 / (1-p.1), -p.2.2 / (1-p.1)⟩

/-- The two stereographic charts agree by complex inversion on their overlap. -/
theorem stereo_overlap {p : Point3} (hs : sphereEquation p)
    (h₁ : p.1 ≠ -1) (h₂ : p.1 ≠ 1) :
    fromNegativePole p * fromPositivePole p = 1 := by
  have hp₁ : 1+p.1 ≠ 0 := by intro h; apply h₁; linarith
  have hp₂ : 1-p.1 ≠ 0 := by intro h; apply h₂; linarith
  apply Complex.ext
  · simp only [fromNegativePole, fromPositivePole, mul_re, Complex.one_re]
    field_simp
    unfold sphereEquation at hs
    nlinarith
  · simp only [fromNegativePole, fromPositivePole, mul_im, Complex.one_im]
    field_simp
    ring

/-- Derivative norm of stereographic projection in the tangent plane. -/
theorem stereo_metric (x y z dx dy dz : ℝ)
    (hs : x^2+y^2+z^2=1) (ht : x*dx+y*dy+z*dz=0) :
    ((1+x)*dy-y*dx)^2 + ((1+x)*dz-z*dx)^2 =
      (1+x)^2 * (dx^2+dy^2+dz^2) := by
  linear_combination dx^2*hs - 2*(1+x)*dx*ht

/-- The first fundamental form evaluated on the two coordinate tangent vectors. -/
theorem revolution_metric (r r' z' β : ℝ) :
    (r'*Real.cos β)^2+(r'*Real.sin β)^2+z'^2 = r'^2+z'^2 ∧
    (-r*Real.sin β)^2+(r*Real.cos β)^2 = r^2 ∧
    (r'*Real.cos β)*(-r*Real.sin β)+(r'*Real.sin β)*(r*Real.cos β) = 0 := by
  have h := Real.sin_sq_add_cos_sq β
  constructor
  · linear_combination r'^2*h
  · constructor
    · linear_combination r^2*h
    · ring

private theorem omitted_axis_nonzero {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z)
    (hl : ¬ (∀ᶠ w in 𝓝 z, f w = f z))
    (ho : ∀ᶠ w in 𝓝 z, (f w).re = 0 → (f w).im = 0) : f z ≠ 0 := by
  intro h0
  have hm := ha.eventually_constant_or_nhds_le_map_nhds.resolve_left hl
  rw [h0] at hm
  have hv : ∀ᶠ w in 𝓝 (0 : ℂ), w.re = 0 → w.im = 0 := hm ho
  have hh : ContinuousAt (fun s : ℝ => (s : ℂ)*I) 0 := by fun_prop
  have hi : ∀ᶠ s in 𝓝 (0 : ℝ), s = 0 := by
    have hc : ∀ᶠ w in 𝓝 (((0 : ℝ) : ℂ)*I), w.re = 0 → w.im = 0 := by
      simpa using hv
    simpa [Complex.mul_re, Complex.mul_im] using hh.eventually hc
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hi
  have hh' : ε / 2 ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hbad := hb hh'
  change ε/2=0 at hbad
  linarith

/-- Local complex charts of a branched conformal map to the sphere, expressed
in the two stereographic coordinates whose poles are on the x-axis. -/
structure SphereCharts (P : ℂ → Point3) : Prop where
  sphere : ∀ w ∈ strip, sphereEquation (P w)
  negativePole :
    ∀ w ∈ strip, (P w).1 ≠ -1 →
      AnalyticAt ℂ (fromNegativePole ∘ P) w ∧
        ¬ (∀ᶠ z in 𝓝 w, fromNegativePole (P z) = fromNegativePole (P w))
  positivePole :
    ∀ w ∈ strip, (P w).1 ≠ 1 →
      AnalyticAt ℂ (fromPositivePole ∘ P) w ∧
        ¬ (∀ᶠ z in 𝓝 w, fromPositivePole (P z) = fromPositivePole (P w))

theorem no_section_preserving_sphere_map {r zheight : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hr : ∀ a, 0 < r a)
    (hrT : Function.Periodic r T) (hzT : Function.Periodic zheight T)
    (hr₂ : ContDiff ℝ 2 r) (hz₂ : ContDiff ℝ 2 zheight)
    (hz0 : ∃ a, zheight a ≠ 0) :
    ¬ ∃ P : ℂ → Point3, SphereCharts P ∧
      ∀ w ∈ strip, sameAxisPlane (revolve r zheight w) (P w) := by
  rintro ⟨P,hP,hplane⟩
  have implication (w : ℂ) (hw : w ∈ strip) (hY : (P w).2.1 = 0) :
      (P w).2.2 = 0 := by
    have hs := hplane w hw
    change r w.re * Real.sin w.im * (P w).2.2 = zheight w.re * (P w).2.1 at hs
    rw [hY, mul_zero] at hs
    exact (mul_eq_zero.mp hs).resolve_left
      (mul_ne_zero (hr _).ne' (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2).ne')
  have omitPlus (w : ℂ) (hw : w ∈ strip) :
      (fromNegativePole (P w)).re = 0 → (fromNegativePole (P w)).im = 0 := by
    change (P w).2.1 / (1+(P w).1) = 0 → (P w).2.2 / (1+(P w).1) = 0
    intro hh
    rcases div_eq_zero_iff.mp hh with hy | hz
    · rw [implication w hw hy, zero_div]
    · rw [hz, div_zero]
  have omitMinus (w : ℂ) (hw : w ∈ strip) :
      (fromPositivePole (P w)).re = 0 → (fromPositivePole (P w)).im = 0 := by
    change (P w).2.1 / (1-(P w).1) = 0 → -(P w).2.2 / (1-(P w).1) = 0
    intro hh
    rcases div_eq_zero_iff.mp hh with hy | hz
    · rw [implication w hw hy, neg_zero, zero_div]
    · rw [hz, div_zero]
  have away (w : ℂ) (hw : w ∈ strip) : (P w).1 ≠ -1 := by
    intro he
    have ht := hP.sphere w hw
    unfold sphereEquation at ht
    rw [he] at ht
    have hy : (P w).2.1 = 0 := by
      nlinarith [sq_nonneg (P w).2.2]
    have hz := implication w hw hy
    obtain ⟨hh,hn⟩ := hP.positivePole w hw (by rw [he]; norm_num)
    apply omitted_axis_nonzero hh hn
      (Filter.eventually_of_mem (strip_open.mem_nhds hw) omitMinus)
    apply Complex.ext <;> simp [fromPositivePole, hy, hz]
  let u : ℝ → ℝ := fun a => zheight a / r a
  have hu : ContDiff ℝ 2 u := hz₂.div hr₂ fun a => (hr a).ne'
  have hup : Function.Periodic u T := fun a => by simp only [u, hrT a, hzT a]
  have hunu : ∃ a, u a ≠ 0 := by
    obtain ⟨a,ha⟩ := hz0
    exact ⟨a, div_ne_zero ha (hr a).ne'⟩
  apply no_section_preserving_holomorphic hT hup hu hunu
  refine ⟨fromNegativePole ∘ P, ?_, ?_, ?_⟩
  · intro w hw
    exact (hP.negativePole w hw (away w hw)).1
  · intro w hw
    obtain ⟨ha,hl⟩ := hP.negativePole w hw (away w hw)
    exact omitted_axis_nonzero ha hl
      (Filter.eventually_of_mem (strip_open.mem_nhds hw) omitPlus)
  · intro w hw
    have hp := hplane w hw
    change r w.re * Real.sin w.im * (P w).2.2 = zheight w.re * (P w).2.1 at hp
    have hden : 1+(P w).1 ≠ 0 := by
      intro he
      exact away w hw (by linarith)
    simp only [Function.comp_apply, Complex.div_im, fromNegativePole, planeVector, add_re, add_im,
      ofReal_re, ofReal_im, mul_im, mul_re, I_im, I_re, mul_one, mul_zero, add_zero,
      sub_zero, zero_add]
    rw [← sub_div]
    apply (div_eq_zero_iff).mpr
    left
    dsimp [u]
    field_simp [hden, (hr w.re).ne']
    linarith

end TorusSections

#print axioms TorusSections.no_section_preserving_sphere_map

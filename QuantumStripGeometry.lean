module
public import TraceNormV2ExplicitProofAux
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Cases
public import Mathlib.Tactic.GRewrite
@[expose] public section

open Complex Real Filter Set MeasureTheory Metric
open scoped Topology ComplexConjugate
noncomputable section
namespace TraceEntropy.Quantum.Strip

/-- The exponential parametrization of the horizontal circle; parameters
are real angles. -/
def zexp (a:ℝ) : ℂ := Complex.exp ((a:ℂ)*Complex.I)

@[simp] theorem zexp_zero : zexp 0=1 := by simp [zexp]
@[simp] theorem zexp_ne_zero (a:ℝ) : zexp a≠0 := Complex.exp_ne_zero _
@[simp] theorem zexp_norm (a:ℝ) : ‖zexp a‖=1 := by simp [zexp,Complex.norm_exp,Complex.mul_re]
@[simp] theorem zexp_re (a:ℝ) : (zexp a).re=Real.cos a := Complex.exp_ofReal_mul_I_re a
@[simp] theorem zexp_im (a:ℝ) : (zexp a).im=Real.sin a := Complex.exp_ofReal_mul_I_im a

theorem zexp_add (a b:ℝ) : zexp (a+b)=zexp a*zexp b := by
  simp [zexp,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem zexp_star (a:ℝ) : star (zexp a)=zexp (-a) := by
  simp [zexp,Complex.star_def,←Complex.exp_conj,Complex.ofReal_neg]

theorem zexp_neg_sub (a:ℝ) : zexp (-a)-zexp a = -2*Complex.I*(Real.sin a:ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re,Complex.mul_im,Real.cos_neg]
  · simp [Complex.mul_re,Complex.mul_im,Real.sin_neg] <;> rw [←Complex.ofReal_sin,Complex.ofReal_re] <;> ring

/-- Map the unit disc to upper half-plane with center wθ. -/
def center (θ:ℝ) := zexp (Real.pi*θ)
def mobius (θ:ℝ) (ζ:ℂ) : ℂ := (center θ-ζ*star (center θ))/(1-ζ)
def fromUpper (w:ℂ) : ℂ := Complex.log w/((Real.pi:ℂ)*Complex.I)
def diskToStrip (θ:ℝ) (ζ:ℂ) : ℂ := fromUpper (mobius θ ζ)

theorem center_im_pos (θ:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) : 0<(center θ).im := by
  rw [center,zexp_im]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1)
    (by simpa using mul_lt_mul_of_pos_left hθ.2 Real.pi_pos)

theorem mobius_im (θ:ℝ) (ζ:ℂ) (hζ:ζ≠1) :
    (mobius θ ζ).im = (center θ).im*(1-Complex.normSq ζ)/Complex.normSq (1-ζ) := by
  have hd : Complex.normSq (1-ζ)≠0 := by
    exact Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm hζ)) |>.ne'
  unfold mobius
  rw [Complex.div_im]
  field_simp [hd]
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.star_def,Complex.normSq_apply]
  ring

theorem mobius_upper (θ:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) (ζ:ℂ) (hζ:‖ζ‖<1) :
    0<(mobius θ ζ).im := by
  have hz:ζ≠1 := fun hz=>by simpa [hz] using hζ
  rw [mobius_im θ ζ hz,Complex.normSq_eq_norm_sq]
  apply div_pos
  · apply mul_pos (center_im_pos θ hθ)
    nlinarith [mul_pos (sub_pos.mpr hζ) (show 0<1+‖ζ‖ by positivity)]
  · exact Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm hz))

theorem mobius_closedUpper (θ:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) (ζ:ℂ)
    (hζ:‖ζ‖≤1) (hne:ζ≠1) : 0≤(mobius θ ζ).im := by
  rw [mobius_im θ ζ hne,Complex.normSq_eq_norm_sq]
  apply div_nonneg
  · apply mul_nonneg (center_im_pos θ hθ).le
    nlinarith [mul_nonneg (sub_nonneg.mpr hζ) (show 0≤1+‖ζ‖ by positivity)]
  · exact Complex.normSq_nonneg _

theorem fromUpper_re (w:ℂ) : (fromUpper w).re=Complex.arg w/Real.pi := by
  unfold fromUpper
  rw [Complex.div_re]
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply,Complex.log_im]
  field_simp [Real.pi_ne_zero]

theorem fromUpper_im (w:ℂ) : (fromUpper w).im=-(Real.log ‖w‖)/Real.pi := by
  unfold fromUpper
  rw [Complex.div_im]
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply,Complex.log_re]
  field_simp [Real.pi_ne_zero]

theorem fromUpper_strip (w:ℂ) (hw:0≤w.im) : (fromUpper w).re∈Icc (0:ℝ) 1 := by
  rw [fromUpper_re]
  exact ⟨div_nonneg (Complex.arg_nonneg_iff.mpr hw) Real.pi_pos.le,
    (div_le_one Real.pi_pos).mpr (Complex.arg_le_pi w)⟩

theorem diskToStrip_mem (θ:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) (ζ:ℂ) (hz:‖ζ‖<1) :
    (diskToStrip θ ζ).re∈Icc (0:ℝ) 1 :=
  fromUpper_strip (mobius θ ζ) (mobius_upper θ hθ ζ hz).le

theorem diskToStrip_zero (θ:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) : diskToStrip θ 0=(θ:ℂ) := by
  have hlog : Complex.log (center θ)=((Real.pi*θ:ℝ):ℂ)*Complex.I := by
    unfold center zexp
    apply Complex.log_exp
    · simp [Complex.mul_im]; nlinarith [Real.pi_pos,hθ.1]
    · simp [Complex.mul_im]; nlinarith [Real.pi_pos,hθ.2]
  simp [diskToStrip,mobius,fromUpper,hlog,Complex.ofReal_mul]
  field_simp [Real.pi_ne_zero,Complex.I_ne_zero] <;> ring

theorem mobius_differentiableAt (θ:ℝ) (ζ:ℂ) (hne:ζ≠1) : DifferentiableAt ℂ (mobius θ) ζ := by
  unfold mobius
  fun_prop (disch := exact sub_ne_zero.mpr (Ne.symm hne))

theorem diskToStrip_differentiableAt (θ:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) (ζ:ℂ) (hz:‖ζ‖<1) :
    DifferentiableAt ℂ (diskToStrip θ) ζ := by
  have hne:ζ≠1:=fun he=>by simpa [he] using hz
  have hw : mobius θ ζ ∈ Complex.slitPlane := by
    right
    exact (mobius_upper θ hθ ζ hz).ne'
  unfold diskToStrip fromUpper
  exact ((Complex.differentiableAt_log hw).comp ζ (mobius_differentiableAt θ ζ hne)).div_const _

/-- Exact circle boundary map. At t=θ it equals zero; the endpoints t=0,1
are the pole. All other angular parameters give a nonzero real value. -/
def boundary (θ t:ℝ) : ℝ := Real.sin (Real.pi*(t-θ))/Real.sin (Real.pi*t)

theorem mobius_boundary (θ t:ℝ) (ht:t∈Ioo (0:ℝ) 1) :
    mobius θ (zexp (2*Real.pi*t))=(boundary θ t:ℂ) := by
  let x:=Real.pi*t
  let y:=Real.pi*θ
  have hx : 0<x := mul_pos Real.pi_pos ht.1
  have hx' : x<Real.pi := by dsimp [x]; nlinarith [Real.pi_pos,ht.2]
  have hs : Real.sin x≠0 := (Real.sin_pos_of_pos_of_lt_pi hx hx').ne'
  have harg : 2*Real.pi*t=x+x := by dsimp [x]; ring
  have hden : 1-zexp (x+x)=zexp x*(-2*Complex.I*(Real.sin x:ℂ)) := by
    rw [←zexp_neg_sub]
    rw [mul_sub,←zexp_add,←zexp_add,add_neg_cancel,zexp_zero]
  have hnum : zexp y-zexp (x+x)*star (zexp y)=zexp x*(-2*Complex.I*(Real.sin (x-y):ℂ)) := by
    rw [zexp_star,←zexp_add,←zexp_neg_sub,mul_sub,←zexp_add,←zexp_add]
    congr 1 <;> congr 1 <;> ring
  unfold mobius center boundary
  change (zexp y-zexp (2*Real.pi*t)*star (zexp y))/(1-zexp (2*Real.pi*t)) =
    ((Real.sin (Real.pi*(t-θ))/Real.sin x:ℝ):ℂ)
  rw [harg,hden,hnum]
  have he : x-y=Real.pi*(t-θ) := by dsimp [x,y]; ring
  rw [he,Complex.ofReal_div]
  field_simp [zexp_ne_zero x,Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr hs] <;> ring

theorem boundary_neg (θ t:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) (ht:0<t) (h:t<θ) : boundary θ t<0 := by
  unfold boundary
  apply div_neg_of_neg_of_pos
  · apply Real.sin_neg_of_neg_of_neg_pi_lt
    · exact mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr h)
    · have hh:=mul_lt_mul_of_pos_left (show (-1:ℝ)<t-θ by linarith [hθ.2]) Real.pi_pos
      simpa using hh
  · exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht)
      (by simpa using mul_lt_mul_of_pos_left (show t<1 by linarith [hθ.2]) Real.pi_pos)

theorem boundary_pos (θ t:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) (ht:t<1) (h:θ<t) : 0<boundary θ t := by
  unfold boundary
  apply div_pos
  · exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr h))
      (by simpa using mul_lt_mul_of_pos_left (show t-θ<1 by linarith [hθ.1]) Real.pi_pos)
  · exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hθ.1.trans h))
      (by simpa using mul_lt_mul_of_pos_left ht Real.pi_pos)

theorem fromUpper_positive_real (q:ℝ) (hq:0<q) :
    fromUpper (q:ℂ)=(-(Real.log q)/Real.pi:ℝ)*Complex.I := by
  apply Complex.ext
  · rw [fromUpper_re,Complex.arg_ofReal_of_nonneg hq.le]
    simp [Complex.mul_re]
  · rw [fromUpper_im,Complex.norm_real,Real.norm_of_nonneg hq.le]
    simp [Complex.mul_im]

theorem fromUpper_negative_real (q:ℝ) (hq:q<0) :
    fromUpper (q:ℂ)=1+(-(Real.log (-q))/Real.pi:ℝ)*Complex.I := by
  apply Complex.ext
  · rw [fromUpper_re,Complex.arg_ofReal_of_neg hq,div_self Real.pi_ne_zero]
    simp [Complex.mul_re]
  · rw [fromUpper_im,Complex.norm_real,Real.norm_of_nonpos hq.le]
    simp [Complex.mul_im]

/-- The boundary imaginary parameter of the right edge. -/
def rightParam (θ t:ℝ) : ℝ := -(Real.log (-boundary θ t))/Real.pi

def limitingParam (v:ℝ) : ℝ := -(Real.log ((1-v)/v))/Real.pi

theorem right_boundary (θ t:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) (ht:0<t) (h:t<θ) :
    diskToStrip θ (zexp (2*Real.pi*t))=1+(rightParam θ t:ℂ)*Complex.I := by
  rw [diskToStrip,mobius_boundary θ t ⟨ht,h.trans hθ.2⟩,fromUpper_negative_real _ (boundary_neg θ t hθ ht h)]
  rfl

theorem left_boundary (θ t:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) (ht:t<1) (h:θ<t) :
    diskToStrip θ (zexp (2*Real.pi*t))=(-(Real.log (boundary θ t))/Real.pi:ℝ)*Complex.I := by
  rw [diskToStrip,mobius_boundary θ t ⟨hθ.1.trans h,ht⟩,fromUpper_positive_real _ (boundary_pos θ t hθ ht h)]

/-- The upper-side logarithm is continuous on the closed upper half-plane at
nonzero points; the negative-real side uses the precise one-sided branch. -/
theorem fromUpper_contWithin {w:ℂ} (hw:0≤w.im) (hne:w≠0) :
    ContinuousWithinAt fromUpper {z:ℂ|0≤z.im} w := by
  unfold fromUpper
  apply ContinuousWithinAt.div_const
  by_cases hs:w∈Complex.slitPlane
  · exact (continuousAt_clog hs).continuousWithinAt
  · have hre:w.re≤0 := le_of_not_gt (fun h=>hs (Or.inl h))
    have him:w.im=0 := by by_contra hh; exact hs (Or.inr hh)
    have hr:w.re<0 := lt_of_le_of_ne hre (fun he=>hne (Complex.ext he him))
    exact Complex.continuousWithinAt_log_of_re_neg_of_im_zero hr him

/-- Exact rescaled right-arc boundary convergence, without an improper
real-line integral substitution. The limiting angle subsequently defines
the rotated-Petz probability average. -/
theorem boundary_scaled_tendsto (v:ℝ) (hv:v∈Ioo (0:ℝ) 1) :
    Tendsto (fun θ:ℝ=>boundary θ (θ*v)) (𝓝[>] 0) (𝓝 ((v-1)/v)) := by
  have d1 : HasDerivAt (fun θ:ℝ=>Real.sin (Real.pi*(v-1)*θ)) (Real.pi*(v-1)) 0 := by
    convert (((hasDerivAt_id 0).const_mul (Real.pi*(v-1))).sin) using 1 <;> simp
  have d2 : HasDerivAt (fun θ:ℝ=>Real.sin (Real.pi*v*θ)) (Real.pi*v) 0 := by
    convert (((hasDerivAt_id 0).const_mul (Real.pi*v)).sin) using 1 <;> simp
  have h1 : Tendsto (fun θ:ℝ=>Real.sin (Real.pi*(v-1)*θ)/θ) (𝓝[>] 0) (𝓝 (Real.pi*(v-1))) := by
    simpa [smul_eq_mul,div_eq_inv_mul,mul_comm] using d1.tendsto_slope_zero_right
  have h2 : Tendsto (fun θ:ℝ=>Real.sin (Real.pi*v*θ)/θ) (𝓝[>] 0) (𝓝 (Real.pi*v)) := by
    simpa [smul_eq_mul,div_eq_inv_mul,mul_comm] using d2.tendsto_slope_zero_right
  have h := h1.div h2 (mul_ne_zero Real.pi_ne_zero hv.1.ne')
  have hlim : (Real.pi*(v-1))/(Real.pi*v)=(v-1)/v := by field_simp [Real.pi_ne_zero,hv.1.ne']
  rw [hlim] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  unfold boundary
  rw [show Real.pi*(θ*v-θ)=Real.pi*(v-1)*θ by ring,show Real.pi*(θ*v)=Real.pi*v*θ by ring]
  change (Real.sin (Real.pi*(v-1)*θ)/θ)/(Real.sin (Real.pi*v*θ)/θ)=_
  rw [div_div_div_cancel_right₀ (ne_of_gt hθ)]

theorem rightParam_scaled_tendsto (v:ℝ) (hv:v∈Ioo (0:ℝ) 1) :
    Tendsto (fun θ:ℝ=>rightParam θ (θ*v)) (𝓝[>] 0) (𝓝 (limitingParam v)) := by
  have h0 : (v-1)/v<0 := div_neg_of_neg_of_pos (by linarith [hv.2]) hv.1
  have h := (boundary_scaled_tendsto v hv).neg
  have hlog := (Real.continuousAt_log (neg_ne_zero.mpr h0.ne)).tendsto.comp h
  have hh := (hlog.neg.div_const Real.pi)
  have he : -((v-1)/v)=(1-v)/v := by ring
  rw [he] at hh
  exact hh

end TraceEntropy.Quantum.Strip

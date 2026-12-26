module
public import TraceNormV2ExplicitProofAux
public import BinaryCalculus
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Tauto
@[expose] public section

open scoped BigOperators Interval Topology
open Finset Set Filter MeasureTheory intervalIntegral

noncomputable section
namespace TraceEntropy.Binary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Experiment
variable (K : Experiment ι)

theorem h₂_min (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : 32 ≤ h₂ x := by
  have hpos : 0 < 1-x := sub_pos.mpr hx1
  have hs : 4 ≤ 1/x+1/(1-x) := by
    have he : 1/x+1/(1-x)=1/(x*(1-x)) := by
      field_simp [hx0.ne', hpos.ne'] <;> ring
    rw [he]
    apply (le_div_iff₀ (mul_pos hx0 hpos)).2
    nlinarith [sq_nonneg (x-1/2)]
  have hu : 0 ≤ 1/x := by positivity
  have hv : 0 ≤ 1/(1-x) := by positivity
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hs 3
  have hm := mul_nonneg (add_nonneg hu hv) (sq_nonneg (1/x-1/(1-x)))
  have he : h₂ x = 2*((1/x)^3+(1/(1-x))^3) := by unfold h₂; field_simp [hx0.ne',hpos.ne'] <;> ring
  rw [he]
  nlinarith

def domain (a : ℝ) : Set ℝ := Ioo (-a) (1-a)

/-- Normalized deficit, including the exact Taylor integral at the reference. -/
def R (a s : ℝ) : ℝ := ∫ r in (0:ℝ)..1, (1-r)*K.G2 (a+r*s)

theorem seg (a s r : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hs : s ∈ domain a) (hr : r ∈ Icc (0:ℝ) 1) : 0 < a+r*s ∧ a+r*s < 1 := by
  have hxs0 : 0 < a+s := by have hh := hs.1; change -a<s at hh; linarith
  have hxs1 : a+s < 1 := by have hh := hs.2; change s<1-a at hh; linarith
  constructor
  · by_cases h : r=1
    · simpa [h] using hxs0
    · have ht : 0 < 1-r := sub_pos.mpr (lt_of_le_of_ne hr.2 h)
      linarith [mul_pos ht ha0, mul_nonneg hr.1 hxs0.le, show a+r*s=(1-r)*a+r*(a+s) by ring]
  · by_cases h : r=1
    · simpa [h] using hxs1
    · have ht : 0 < 1-r := by exact sub_pos.mpr (lt_of_le_of_ne hr.2 h)
      have h1 := mul_pos ht (sub_pos.mpr ha1)
      have h2 := mul_nonneg hr.1 (sub_nonneg.mpr hxs1.le)
      linarith [show 1-(a+r*s)=(1-r)*(1-a)+r*(1-(a+s)) by ring]

theorem seg_uIcc (a s r : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hs : s ∈ domain a) (hr : r ∈ uIcc (0:ℝ) 1) : 0 < a+r*s ∧ a+r*s < 1 :=
  seg a s r ha0 ha1 hs (by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hr)

theorem G2_cont_seg (a s : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hs : s ∈ domain a) :
    ContinuousOn (fun r : ℝ => K.G2 (a+r*s)) (uIcc (0:ℝ) 1) := by
  intro r hr
  have hx := seg_uIcc a s r ha0 ha1 hs hr
  have h := K.G2_deriv _ hx.1 hx.2
  exact (h.continuousAt.comp' (f:=fun y:ℝ=>a+y*s) (show ContinuousAt (fun y : ℝ => a+y*s) r from by fun_prop)).continuousWithinAt

theorem G1_cont_seg (a s : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hs : s ∈ domain a) :
    ContinuousOn (fun r : ℝ => K.G1 a (a+r*s)) (uIcc (0:ℝ) 1) := by
  intro r hr
  have hx := seg_uIcc a s r ha0 ha1 hs hr
  have h := K.G1_deriv a _ hx.1 hx.2
  exact (h.continuousAt.comp' (f:=fun y:ℝ=>a+y*s) (show ContinuousAt (fun y : ℝ => a+y*s) r from by fun_prop)).continuousWithinAt

theorem R_mul_eq_G (a s : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hs : s ∈ domain a) : s^2 * K.R a s = K.G a (a+s) := by
  have hg1c := K.G1_cont_seg a s ha0 ha1 hs
  have hg2c := K.G2_cont_seg a s ha0 ha1 hs
  have hu : ∀ r ∈ uIcc (0:ℝ) 1, HasDerivAt (fun r : ℝ => 1-r) (-1) r := by
    intro r hr
    convert (hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r) using 1
    · funext y; rfl
    · norm_num
  have hv : ∀ r ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun r : ℝ => K.G1 a (a+r*s)) (s*K.G2 (a+r*s)) r := by
    intro r hr
    have hx := seg_uIcc a s r ha0 ha1 hs hr
    have hl : HasDerivAt (fun y : ℝ => a+y*s) s r := by
      convert (hasDerivAt_const r a).add ((hasDerivAt_id r).mul_const s) using 1
      · funext y; rfl
      · simp
    convert (K.G1_deriv a _ hx.1 hx.2).comp r hl using 1
    · funext y; rfl
    · ring
  have hu_int : IntervalIntegrable (fun _ : ℝ => (-1:ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hv_int : IntervalIntegrable (fun r : ℝ => s*K.G2 (a+r*s)) volume 0 1 :=
    ((continuousOn_const.mul hg2c).intervalIntegrable)
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int
  have hF : ∀ r ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun r : ℝ => K.G a (a+r*s)) (s*K.G1 a (a+r*s)) r := by
    intro r hr
    have hx := seg_uIcc a s r ha0 ha1 hs hr
    have hl : HasDerivAt (fun y : ℝ => a+y*s) s r := by
      convert (hasDerivAt_const r a).add ((hasDerivAt_id r).mul_const s) using 1
      · funext y; rfl
      · simp
    convert (K.G_deriv a _ hx.1 hx.2).comp r hl using 1
    · funext y; rfl
    · ring
  have hf_int : IntervalIntegrable (fun r : ℝ => s*K.G1 a (a+r*s)) volume 0 1 :=
    (continuousOn_const.mul hg1c).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hf_int
  have hip' : s * K.R a s = ∫ r in (0:ℝ)..1, K.G1 a (a+r*s) := by
    unfold R
    rw [← intervalIntegral.integral_const_mul]
    calc
      (∫ r in (0:ℝ)..1, s*((1-r)*K.G2 (a+r*s))) =
          ∫ r in (0:ℝ)..1, (1-r)*(s*K.G2 (a+r*s)) := by
            apply intervalIntegral.integral_congr
            intro r hr; ring
      _ = _ := by
        rw [hip]
        simp [K.G1_ref, intervalIntegral.integral_neg]
  rw [pow_two, mul_assoc, hip', ← intervalIntegral.integral_const_mul, hftc]
  simp [K.G_ref]

theorem R_nonzero_eq (a s : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hs : s ∈ domain a) (hns : s ≠ 0) :
    K.R a s = K.G a (a+s)/s^2 := by
  apply (eq_div_iff (pow_ne_zero _ hns)).2
  rw [mul_comm, K.R_mul_eq_G a s ha0 ha1 hs]

theorem R_zero (a : ℝ) : K.R a 0 = K.G2 a/2 := by
  unfold R
  simp only [mul_zero, add_zero]
  have hfun : (fun r : ℝ => (1-r)*K.G2 a) =
      fun r => K.G2 a - r*K.G2 a := by ext r; ring
  have hI : IntervalIntegrable (fun r:ℝ=>r*K.G2 a) volume 0 1 := (continuous_id.mul continuous_const).intervalIntegrable 0 1
  rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const hI, intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, integral_id]
  norm_num <;> ring

theorem curvature4_uniform (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    32*K.ω ≤ K.G4 x := by
  have hw : 0 ≤ K.ω := by unfold ω; linarith [K.q_le_one]
  rw [K.G4_eq_F4]
  calc
    32*K.ω = K.ω*32 := by ring
    _ ≤ K.ω*h₂ x := mul_le_mul_of_nonneg_left (h₂_min x hx0 hx1) hw
    _ ≤ K.F4 x := K.curvature4 x hx0 hx1

def G2adjust (x : ℝ) : ℝ := K.G2 x-16*K.ω*x^2
def G3adjust (x : ℝ) : ℝ := K.G3 x-32*K.ω*x

theorem G2adjust_deriv (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt K.G2adjust (K.G3adjust x) x := by
  have hh := (hasDerivAt_id x).pow 2
  have h := (K.G2_deriv x hx.1 hx.2).sub (hh.const_mul (16*K.ω))
  convert h using 1
  · rfl
  · unfold G3adjust; simp [id] <;> ring

theorem G3adjust_deriv (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt K.G3adjust (K.G4 x-32*K.ω) x := by
  have h := (K.G3_deriv x hx.1 hx.2).sub ((hasDerivAt_id x).const_mul (32*K.ω))
  convert h using 1
  · rfl
  · ring

theorem deriv_G2adjust (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    deriv K.G2adjust x=K.G3adjust x := (K.G2adjust_deriv x hx).deriv

theorem deriv2_G2adjust (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deriv K.G2adjust) (K.G4 x-32*K.ω) x := by
  apply (K.G3adjust_deriv x hx).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact K.deriv_G2adjust y hy

theorem G2adjust_convex : ConvexOn ℝ (Ioo (0:ℝ) 1) K.G2adjust := by
  apply convexOn_of_deriv2_nonneg' (convex_Ioo 0 1)
  · intro x hx; exact (K.G2adjust_deriv x hx).differentiableAt.differentiableWithinAt
  · intro x hx; exact (K.deriv2_G2adjust x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv K.G2adjust) x
    rw [(K.deriv2_G2adjust x hx).deriv]
    exact sub_nonneg.mpr (K.curvature4_uniform x hx.1 hx.2)

theorem G2_strong (x y ell μ : ℝ) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) (hEll : 0≤ell) (hμ : 0≤μ) (hs : ell+μ=1) :
    K.G2 (ell*x+μ*y) ≤ ell*K.G2 x+μ*K.G2 y-16*K.ω*ell*μ*(x-y)^2 := by
  have hh := K.G2adjust_convex.2 hx hy hEll hμ hs
  simp only [smul_eq_mul, G2adjust] at hh
  calc
    K.G2 (ell*x+μ*y) ≤ ell*(K.G2 x-16*K.ω*x^2)+μ*(K.G2 y-16*K.ω*y^2)+
        16*K.ω*(ell*x+μ*y)^2 := by linarith
    _ = _ := by rw [show μ=1-ell by linarith]; ring

theorem integral_weight2 : (∫ r in (0:ℝ)..1, (1-r)*r^2) = 1/12 := by
  have hfun : (fun r : ℝ => (1-r)*r^2) = fun r => r^2-r^3 := by ext r; ring
  rw [hfun, intervalIntegral.integral_sub
      ((continuous_pow 2).intervalIntegrable 0 1)
      ((continuous_pow 3).intervalIntegrable 0 1), integral_pow, integral_pow]
  norm_num

theorem R_strong_ineq (a s t ell μ : ℝ)
    (ha0 : 0<a) (ha1 : a<1) (hs : s ∈ domain a) (ht : t ∈ domain a)
    (hEll : 0≤ell) (hμ : 0≤μ) (hsm : ell+μ=1) :
    K.R a (ell*s+μ*t) ≤ ell*K.R a s+μ*K.R a t-(4/3:ℝ)*K.ω*ell*μ*(s-t)^2 := by
  have hm : ell*s+μ*t ∈ domain a := by
    exact (convex_Ioo (-a) (1-a)) hs ht hEll hμ hsm
  let fs : ℝ→ℝ := fun r => (1-r)*K.G2 (a+r*s)
  let ft : ℝ→ℝ := fun r => (1-r)*K.G2 (a+r*t)
  let fm : ℝ→ℝ := fun r => (1-r)*K.G2 (a+r*(ell*s+μ*t))
  let d : ℝ := 16*K.ω*ell*μ*(s-t)^2
  let fpoly : ℝ→ℝ := fun r => (1-r)*r^2
  have cs : ContinuousOn fs (uIcc (0:ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).mul (K.G2_cont_seg a s ha0 ha1 hs)
  have ct : ContinuousOn ft (uIcc (0:ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).mul (K.G2_cont_seg a t ha0 ha1 ht)
  have cm : ContinuousOn fm (uIcc (0:ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).mul (K.G2_cont_seg a _ ha0 ha1 hm)
  have cp : Continuous fpoly := by dsimp [fpoly]; fun_prop
  have his : IntervalIntegrable fs volume 0 1 := cs.intervalIntegrable
  have hit : IntervalIntegrable ft volume 0 1 := ct.intervalIntegrable
  have hip : IntervalIntegrable fpoly volume 0 1 := cp.intervalIntegrable 0 1
  have hrint : IntervalIntegrable (fun r => ell*fs r+μ*ft r-d*fpoly r) volume 0 1 :=
    ((his.const_mul ell).add (hit.const_mul μ)).sub (hip.const_mul d)
  have hp : ∀ r ∈ Icc (0:ℝ) 1, fm r ≤ ell*fs r+μ*ft r-d*fpoly r := by
    intro r hr
    have hx := seg a s r ha0 ha1 hs hr
    have hy := seg a t r ha0 ha1 ht hr
    have hh := K.G2_strong (a+r*s) (a+r*t) ell μ hx hy hEll hμ hsm
    have he : ell*(a+r*s)+μ*(a+r*t)=a+r*(ell*s+μ*t) := by
      rw [show μ=1-ell by linarith]; ring
    rw [he] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hr.2)
    dsimp [fs,ft,fm,d,fpoly]
    calc
      _ ≤ (1-r)*(ell*K.G2 (a+r*s)+μ*K.G2 (a+r*t)-16*K.ω*ell*μ*((a+r*s)-(a+r*t))^2) := hh'
      _ = _ := by ring
  have H := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) cm.intervalIntegrable hrint hp
  change K.R a (ell*s+μ*t) ≤ _ at H
  have H' : (∫ r in (0:ℝ)..1, ell*fs r+μ*ft r-d*fpoly r)=ell*K.R a s+μ*K.R a t-
      d*(∫ r in (0:ℝ)..1, (1-r)*r^2) := by
    rw [intervalIntegral.integral_sub ((his.const_mul ell).add (hit.const_mul μ)) (hip.const_mul d),
      intervalIntegral.integral_add (his.const_mul ell) (hit.const_mul μ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [H', integral_weight2] at H
  dsimp [d] at H
  nlinarith

/-- Differentiation of a segment integral from actual local derivatives; the
dominating function is a constant from a compact subinterval of (0,1). -/
theorem segmentIntegral_deriv {f h w : ℝ→ℝ} (a s : ℝ) (ha0 : 0<a) (ha1 : a<1)
    (hs : s∈domain a)
    (hder : ∀ x∈Ioo (0:ℝ) 1, HasDerivAt f (h x) x)
    (hh : ContinuousOn h (Ioo 0 1)) (hw : Continuous w) :
    HasDerivAt (fun z : ℝ => ∫ r in (0:ℝ)..1, w r * f (a+r*z))
      (∫ r in (0:ℝ)..1, w r*r*h (a+r*s)) s := by
  have hs0 : 0<a+s := by have hy:=hs.1; change -a<s at hy; linarith
  have hs1 : a+s<1 := by have hy:=hs.2; change s<1-a at hy; linarith
  let ε := min a (min (1-a) (min (a+s) (1-a-s)))/2
  have hε : 0<ε := div_pos (lt_min ha0 (lt_min (sub_pos.mpr ha1) (lt_min hs0 (by linarith)))) (by norm_num)
  have he1 : 2*ε≤a := by dsimp [ε]; linarith [min_le_left a (min (1-a) (min (a+s) (1-a-s)))]
  have he2 : 2*ε≤1-a := by
    dsimp [ε]
    linarith [le_trans (min_le_right a _) (min_le_left (1-a) (min (a+s) (1-a-s)))]
  have he3 : 2*ε≤a+s := by
    dsimp [ε]
    linarith [le_trans (min_le_right a _) (le_trans (min_le_right (1-a) _) (min_le_left (a+s) (1-a-s)))]
  have he4 : 2*ε≤1-a-s := by
    dsimp [ε]
    linarith [le_trans (min_le_right a _) (le_trans (min_le_right (1-a) _) (min_le_right (a+s) (1-a-s)))]
  have hseg : ∀ z∈Metric.ball s ε, ∀ r∈uIcc (0:ℝ) 1, a+r*z∈Icc ε (1-ε) := by
    intro z hz r hr
    have habs : |z-s|<ε := by simpa [Metric.mem_ball, Real.dist_eq] using hz
    have hz' := abs_lt.mp habs
    have hr' : r∈Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hr
    have ha' : a∈Icc ε (1-ε) := ⟨by linarith,by linarith⟩
    have haz : a+z∈Icc ε (1-ε) := ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
    have hh' := (convex_Icc ε (1-ε)) ha' haz (sub_nonneg.mpr hr'.2) hr'.1 (by ring)
    change (1-r)*a+r*(a+z)∈Icc ε (1-ε) at hh'
    rwa [show (1-r)*a+r*(a+z)=a+r*z by ring] at hh'
  have hsub : Icc ε (1-ε) ⊆ Ioo (0:ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh.mono hsub)
  obtain ⟨W,hW⟩ := (show IsCompact (uIcc (0:ℝ) 1) from isCompact_uIcc).exists_bound_of_continuousOn hw.continuousOn
  have hm0 : 0≤M := (norm_nonneg _).trans (hM a ⟨by linarith,by linarith⟩)
  have hw0 : 0≤W := (norm_nonneg _).trans (hW 0 left_mem_uIcc)
  let F : ℝ→ℝ→ℝ := fun z r => w r*f (a+r*z)
  let F' : ℝ→ℝ→ℝ := fun z r => w r*r*h (a+r*z)
  have hball : Metric.ball s ε ∈ 𝓝 s := Metric.ball_mem_nhds s hε
  have hz0 : s∈Metric.ball s ε := Metric.mem_ball_self hε
  have hc1 : ∀ z∈Metric.ball s ε, ContinuousOn (F z) (uIcc (0:ℝ) 1) := by
    intro z hz
    apply hw.continuousOn.mul
    intro r hr
    have hd := hder _ (hsub (hseg z hz r hr))
    exact (hd.continuousAt.comp' (f:=fun y:ℝ=>a+y*z) (show ContinuousAt (fun y : ℝ => a+y*z) r from by fun_prop)).continuousWithinAt
  have hc2 : ∀ z∈Metric.ball s ε, ContinuousOn (F' z) (uIcc (0:ℝ) 1) := by
    intro z hz
    apply (hw.continuousOn.mul continuousOn_id).mul
    exact hh.comp (by fun_prop) (fun r hr => hsub (hseg z hz r hr))
  have hm1 : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (F z) (volume.restrict (uIoc (0:ℝ) 1)) := by
    filter_upwards [hball] with z hz
    exact ((hc1 z hz).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hfint : IntervalIntegrable (F s) volume 0 1 := (hc1 s hz0).intervalIntegrable
  have hm2 : AEStronglyMeasurable (F' s) (volume.restrict (uIoc (0:ℝ) 1)) :=
    ((hc2 s hz0).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hbnd : ∀ᵐ r ∂volume, r∈uIoc (0:ℝ) 1 → ∀ z∈Metric.ball s ε, ‖F' z r‖≤W*M := by
    filter_upwards [] with r
    intro hr z hz
    have hr' := uIoc_subset_uIcc hr
    have hr0 : r∈Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hr'
    have hrn : ‖r‖≤1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0.1] using hr0.2
    change ‖w r*r*h (a+r*z)‖≤W*M
    rw [norm_mul, norm_mul]
    calc
      ‖w r‖*‖r‖*‖h (a+r*z)‖ ≤ (W*1)*‖h (a+r*z)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hW r hr') hrn (norm_nonneg _) hw0) (norm_nonneg _)
      _ ≤ (W*1)*M := mul_le_mul_of_nonneg_left (hM _ (hseg z hz r hr')) (mul_nonneg hw0 zero_le_one)
      _ = _ := by ring
  have hdiff : ∀ᵐ r ∂volume, r∈uIoc (0:ℝ) 1 → ∀ z∈Metric.ball s ε,
      HasDerivAt (fun z => F z r) (F' z r) z := by
    filter_upwards [] with r
    intro hr z hz
    have hr' := uIoc_subset_uIcc hr
    have hl : HasDerivAt (fun y : ℝ => a+r*y) r z := by
      convert (hasDerivAt_const z a).add ((hasDerivAt_id z).const_mul r) using 1
      · funext y; rfl
      · simp
    have hcomp := ((hder _ (hsub (hseg z hz r hr'))).comp z hl).const_mul (w r)
    convert hcomp using 1 <;> simp [F,F'] <;> ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    hm1 hfint hm2 hbnd intervalIntegrable_const hdiff).2

def R1 (a s : ℝ) : ℝ := ∫ r in (0:ℝ)..1, (1-r)*r*K.G3 (a+r*s)
def R2 (a s : ℝ) : ℝ := ∫ r in (0:ℝ)..1, (1-r)*r^2*K.G4 (a+r*s)

theorem R_deriv (a s : ℝ) (ha0 : 0<a) (ha1 : a<1) (hs : s∈domain a) :
    HasDerivAt (K.R a) (K.R1 a s) s := by
  have hh : ContinuousOn K.G3 (Ioo (0:ℝ) 1) := by
    intro x hx; exact (K.G3_deriv x hx.1 hx.2).continuousAt.continuousWithinAt
  change HasDerivAt (fun z:ℝ => ∫ r in (0:ℝ)..1,(1-r)*K.G2 (a+r*z))
    (∫ r in (0:ℝ)..1,(1-r)*r*K.G3 (a+r*s)) s
  exact segmentIntegral_deriv (w:=fun r:ℝ=>1-r) a s ha0 ha1 hs
    (fun x hx => K.G2_deriv x hx.1 hx.2) hh
    (continuous_const.sub continuous_id : Continuous (fun r : ℝ => 1-r))

theorem R1_deriv (a s : ℝ) (ha0 : 0<a) (ha1 : a<1) (hs : s∈domain a) :
    HasDerivAt (K.R1 a) (K.R2 a s) s := by
  have hh : ContinuousOn K.G4 (Ioo (0:ℝ) 1) := by
    rw [show K.G4=K.F4 by ext x; exact K.G4_eq_F4 x]
    unfold F4 h₂
    have h0 : ContinuousOn (fun x : ℝ => 2/x^3) (Ioo 0 1) :=
      continuousOn_const.div (continuousOn_id.pow 3) (by intro x hx; exact pow_ne_zero _ hx.1.ne')
    have h1 : ContinuousOn (fun x : ℝ => 2/(1-x)^3) (Ioo 0 1) :=
      continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 3)
        (by intro x hx; exact pow_ne_zero _ (sub_pos.mpr hx.2).ne')
    have ho : ContinuousOn (fun x : ℝ => ∑ i, 2*(K.δ i)^4/(K.ν x i)^3) (Ioo 0 1) := by
      apply continuousOn_finsetSum
      intro i hi
      have hν : Continuous (fun x : ℝ => K.ν x i) := by unfold ν; fun_prop
      exact continuousOn_const.div (hν.continuousOn.pow 3)
        (by intro x hx; exact pow_ne_zero _ (K.ν_pos x hx.1 hx.2 i).ne')
    exact (h0.add h1).sub ho
  convert segmentIntegral_deriv (w:=fun r:ℝ=>(1-r)*r) a s ha0 ha1 hs
    (fun x hx => K.G3_deriv x hx.1 hx.2) hh
    ((continuous_const.sub continuous_id).mul continuous_id : Continuous (fun r : ℝ => (1-r)*r)) using 1
  · rfl
  · unfold R2
    apply intervalIntegral.integral_congr
    intro r hr; ring


theorem R2_lower (a s : ℝ) (ha0 : 0<a) (ha1 : a<1) (hs : s∈domain a) :
    (8/3:ℝ)*K.ω ≤ K.R2 a s := by
  let f : ℝ→ℝ := fun r => 32*K.ω*((1-r)*r^2)
  let g : ℝ→ℝ := fun r => (1-r)*r^2*K.G4 (a+r*s)
  have hg4 : ContinuousOn K.G4 (Ioo (0:ℝ) 1) := by
    rw [show K.G4=K.F4 by ext x; exact K.G4_eq_F4 x]
    unfold F4 h₂
    have h0 : ContinuousOn (fun x : ℝ => 2/x^3) (Ioo 0 1) :=
      continuousOn_const.div (continuousOn_id.pow 3) (by intro x hx; exact pow_ne_zero _ hx.1.ne')
    have h1 : ContinuousOn (fun x : ℝ => 2/(1-x)^3) (Ioo 0 1) :=
      continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 3)
        (by intro x hx; exact pow_ne_zero _ (sub_pos.mpr hx.2).ne')
    have ho : ContinuousOn (fun x : ℝ => ∑ i, 2*(K.δ i)^4/(K.ν x i)^3) (Ioo 0 1) := by
      apply continuousOn_finsetSum
      intro i hi
      have hν : Continuous (fun x : ℝ => K.ν x i) := by unfold ν; fun_prop
      exact continuousOn_const.div (hν.continuousOn.pow 3)
        (by intro x hx; exact pow_ne_zero _ (K.ν_pos x hx.1 hx.2 i).ne')
    exact (h0.add h1).sub ho
  have hg : ContinuousOn g (uIcc (0:ℝ) 1) := by
    apply ((continuousOn_const.sub continuousOn_id).mul (continuousOn_id.pow 2)).mul
    exact hg4.comp (by fun_prop)
      (fun r hr => seg_uIcc a s r ha0 ha1 hs hr)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hpoint : ∀ r∈Icc (0:ℝ) 1, f r≤g r := by
    intro r hr
    have hx := seg a s r ha0 ha1 hs hr
    dsimp [f,g]
    rw [mul_comm (32*K.ω)]
    exact mul_le_mul_of_nonneg_left (K.curvature4_uniform _ hx.1 hx.2)
      (mul_nonneg (sub_nonneg.mpr hr.2) (sq_nonneg r))
  have H := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (show IntervalIntegrable f volume 0 1 from hf.intervalIntegrable 0 1) (show IntervalIntegrable g volume 0 1 from hg.intervalIntegrable) hpoint
  change (∫ r in (0:ℝ)..1, 32*K.ω*((1-r)*r^2))≤K.R2 a s at H
  rw [intervalIntegral.integral_const_mul, integral_weight2] at H
  nlinarith

theorem R1_zero (a : ℝ) : K.R1 a 0=K.Xi a/6 := by
  unfold R1
  simp only [mul_zero, add_zero, K.G3_ref]
  rw [intervalIntegral.integral_mul_const]
  have hfun : (fun r : ℝ => (1-r)*r)=fun r => r-r^2 := by ext r; ring
  have hI : IntervalIntegrable (fun r:ℝ=>r) volume 0 1 := continuous_id.intervalIntegrable 0 1
  rw [hfun, intervalIntegral.integral_sub hI ((continuous_pow 2).intervalIntegrable 0 1), integral_id, integral_pow]
  norm_num <;> ring

theorem R1_formula (a s : ℝ) (ha0 : 0<a) (ha1 : a<1) (hs : s∈domain a)
    (hn : s≠0) :
    K.R1 a s=(s*K.G1 a (a+s)-2*K.G a (a+s))/s^3 := by
  have hs0 : 0<a+s := by have h:=hs.1; change -a<s at h; linarith
  have hs1 : a+s<1 := by have h:=hs.2; change s<1-a at h; linarith
  have hl : HasDerivAt (fun z : ℝ => a+z) 1 s := by
    convert (hasDerivAt_const s a).add (hasDerivAt_id s) using 1
    · funext y; rfl
    · norm_num
  have hG := (K.G_deriv a _ hs0 hs1).comp s hl
  have hq := hG.div ((hasDerivAt_id s).pow 2) (pow_ne_zero 2 hn)
  have hnnh : ({0}ᶜ : Set ℝ)∈𝓝 s := isOpen_compl_singleton.mem_nhds (by simpa using hn)
  have hEq : (K.R a) =ᶠ[𝓝 s] (fun z => K.G a (a+z)/z^2) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2, hnnh] with z hz hzn
    exact K.R_nonzero_eq a z ha0 ha1 hz (by simpa using hzn)
  have hRq := hq.congr_of_eventuallyEq hEq
  have hh := (K.R_deriv a s ha0 ha1 hs).unique hRq
  rw [hh]
  simp [id,Function.comp_def]
  field_simp [hn] <;> ring

theorem rel_cont (c : ℝ) : Continuous (fun z => rel z c) := by
  convert Real.continuous_mul_log.sub (continuous_id.mul continuous_const :
    Continuous (fun z : ℝ => z*Real.log c)) using 1
  ext z; unfold rel; simp [id] <;> ring

theorem ar_cont (A B c : ℝ) : Continuous (ar A B c) := by
  exact (rel_cont c).comp (by fun_prop : Continuous (fun x : ℝ => A+B*x))

theorem G_cont (a : ℝ) : Continuous (K.G a) := by
  unfold G
  exact ((ar_cont 0 1 a).add (ar_cont 1 (-1) (1-a))).sub
    (continuous_finsetSum _ (fun i _ => ar_cont (K.p0 i) (K.δ i) (K.ν a i)))

def rightCmp (a x : ℝ) : ℝ := K.G1 a x+K.ω*Real.log (1-x)
def leftCmp (a x : ℝ) : ℝ := K.G1 a x-K.ω*Real.log x

theorem rightCmp_deriv (a x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (K.rightCmp a) (K.G2 x-K.ω/(1-x)) x := by
  have hl := (Real.hasDerivAt_log (sub_pos.mpr hx.2).ne').comp x
    ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
  have hh := (K.G1_deriv a x hx.1 hx.2).add (hl.const_mul K.ω)
  convert hh using 1
  · rfl
  · ring

theorem leftCmp_deriv (a x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (K.leftCmp a) (K.G2 x-K.ω/x) x := by
  have hh := (K.G1_deriv a x hx.1 hx.2).sub
    ((Real.hasDerivAt_log hx.1.ne').const_mul K.ω)
  convert hh using 1
  · rfl
  · ring

theorem rightCmp_mono (a : ℝ) : MonotoneOn (K.rightCmp a) (Ioo (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro x hx; exact (K.rightCmp_deriv a x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (K.rightCmp_deriv a x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(K.rightCmp_deriv a x hx).deriv]
    have hh := K.curvature2 x hx.1 hx.2
    rw [← K.G2_eq_F2] at hh
    unfold h at hh
    have hw : 0≤K.ω := by unfold ω; linarith [K.q_le_one]
    have hpos : 0≤K.ω*(1/x) := mul_nonneg hw (by have hx0:=hx.1; positivity)
    simp only [one_div,mul_add,div_eq_mul_inv] at hh hpos ⊢
    linarith

theorem leftCmp_mono (a : ℝ) : MonotoneOn (K.leftCmp a) (Ioo (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro x hx; exact (K.leftCmp_deriv a x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (K.leftCmp_deriv a x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(K.leftCmp_deriv a x hx).deriv]
    have hh := K.curvature2 x hx.1 hx.2
    rw [← K.G2_eq_F2] at hh
    unfold h at hh
    have hw : 0≤K.ω := by unfold ω; linarith [K.q_le_one]
    have hpos : 0≤K.ω*(1/(1-x)) := mul_nonneg hw (by have hx1:=sub_pos.mpr hx.2; positivity)
    simp only [one_div,mul_add,div_eq_mul_inv] at hh hpos ⊢
    linarith

theorem G1_right_bound (a x : ℝ) (ha : a∈Ioo (0:ℝ) 1)
    (hx : x∈Ioo (0:ℝ) 1) (hax : a≤x) :
    K.ω*(Real.log (1-a)-Real.log (1-x)) ≤ K.G1 a x := by
  have hh:=K.rightCmp_mono a ha hx hax
  unfold rightCmp at hh
  rw [K.G1_ref, zero_add] at hh
  linarith

theorem G1_left_bound (a x : ℝ) (ha : a∈Ioo (0:ℝ) 1)
    (hx : x∈Ioo (0:ℝ) 1) (hxa : x≤a) :
    K.G1 a x ≤ K.ω*(Real.log x-Real.log a) := by
  have hh:=K.leftCmp_mono a hx ha hxa
  unfold leftCmp at hh
  rw [K.G1_ref, zero_sub] at hh
  linarith


/-- Explicit right-endpoint divergence, avoiding any unstated log cancellation. -/
theorem R1_right_endpoint (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (M : ℝ) (hM : 0<M) :
    ∃ ε>0, ∀ s∈domain a, 1-a-ε<s → M<K.R1 a s := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (K.G_cont a).continuousOn
  have hB0 : 0≤B := (norm_nonneg _).trans (hB a ⟨ha.1.le,ha.2.le⟩)
  have ha0 := ha.1
  have h1a := sub_pos.mpr ha.2
  let L := 2*(M+2*B+1)/((1-a)*K.ω)
  have hL : 0<L := by dsimp [L]; positivity
  let ε := min ((1-a)/2) ((1-a)*Real.exp (-L))
  have hε : 0<ε := by dsimp [ε]; positivity
  refine ⟨ε,hε,?_⟩
  intro s hs hsnear
  have hs0 : -a<s := hs.1
  have hs1 : s<1-a := hs.2
  have hx : a+s∈Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hehalf : ε≤(1-a)/2 := min_le_left _ _
  have heexp : ε≤(1-a)*Real.exp (-L) := min_le_right _ _
  have hspos : 0<s := by linarith [ha.2]
  have hshalf : (1-a)/2<s := by linarith
  have hlog : Real.log (1-(a+s)) < Real.log (1-a)-L := by
    have hp : 0<1-(a+s) := sub_pos.mpr hx.2
    have hh : 1-(a+s)<(1-a)*Real.exp (-L) := by linarith
    have ht := Real.log_lt_log hp hh
    rw [Real.log_mul (sub_pos.mpr ha.2).ne' (Real.exp_ne_zero _), Real.log_exp] at ht
    linarith
  have hG1 := K.G1_right_bound a (a+s) ha hx (by linarith)
  have hg1 : K.ω*L<K.G1 a (a+s) := by
    have hh := mul_lt_mul_of_pos_left hlog hω
    nlinarith
  have hconst : ((1-a)/2)*(K.ω*L)=M+2*B+1 := by
    dsimp [L]
    field_simp [hω.ne', (sub_pos.mpr ha.2).ne'] <;> ring
  have hprod : M+2*B+1 < s*K.G1 a (a+s) := by
    rw [← hconst]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hshalf.le (mul_nonneg hω.le hL.le))
      (mul_lt_mul_of_pos_left hg1 hspos)
  have hG : K.G a (a+s) ≤ B := le_trans (le_abs_self _) (by
    simpa [Real.norm_eq_abs] using hB (a+s) ⟨hx.1.le,hx.2.le⟩)
  have hsCube : s^3≤1 := by
    simpa using pow_le_pow_left₀ hspos.le (show s≤(1:ℝ) from by linarith [ha.1]) 3
  rw [K.R1_formula a s ha.1 ha.2 hs hspos.ne']
  apply (lt_div_iff₀ (pow_pos hspos _)).2
  nlinarith [mul_le_mul_of_nonneg_left hsCube hM.le]

theorem R1_left_endpoint (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (M : ℝ) (hM : 0<M) :
    ∃ ε>0, ∀ s∈domain a, s < -a+ε → K.R1 a s < -M := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (K.G_cont a).continuousOn
  have hB0 : 0≤B := (norm_nonneg _).trans (hB a ⟨ha.1.le,ha.2.le⟩)
  have ha0 := ha.1
  have h1a := sub_pos.mpr ha.2
  let L := 2*(M+2*B+1)/(a*K.ω)
  have hL : 0<L := by dsimp [L]; positivity
  let ε := min (a/2) (a*Real.exp (-L))
  have hε : 0<ε := by dsimp [ε]; positivity
  refine ⟨ε,hε,?_⟩
  intro s hs hsnear
  have hs0 : -a<s := hs.1
  have hs1 : s<1-a := hs.2
  have hx : a+s∈Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hehalf : ε≤a/2 := min_le_left _ _
  have heexp : ε≤a*Real.exp (-L) := min_le_right _ _
  have hsneg : s<0 := by linarith [ha.1]
  have hshalf : a/2 < -s := by linarith
  have hlog : Real.log (a+s) < Real.log a-L := by
    have hh : a+s<a*Real.exp (-L) := by linarith
    have ht := Real.log_lt_log hx.1 hh
    rw [Real.log_mul ha.1.ne' (Real.exp_ne_zero _), Real.log_exp] at ht
    linarith
  have hG1 := K.G1_left_bound a (a+s) ha hx (by linarith)
  have hg1 : K.ω*L < -K.G1 a (a+s) := by
    have hh := mul_lt_mul_of_pos_left hlog hω
    nlinarith
  have hconst : (a/2)*(K.ω*L)=M+2*B+1 := by
    dsimp [L]
    field_simp [hω.ne', ha.1.ne'] <;> ring
  have hprod : M+2*B+1 < s*K.G1 a (a+s) := by
    rw [← hconst]
    have hh := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hshalf.le (mul_nonneg hω.le hL.le))
      (mul_lt_mul_of_pos_left hg1 (neg_pos.mpr hsneg))
    simpa only [neg_mul_neg] using hh
  have hG : K.G a (a+s) ≤ B := le_trans (le_abs_self _) (by
    simpa [Real.norm_eq_abs] using hB (a+s) ⟨hx.1.le,hx.2.le⟩)
  have hns : 0< -s := neg_pos.mpr hsneg
  have hsCube : (-s)^3≤1 := by simpa using pow_le_pow_left₀ hns.le (show -s≤(1:ℝ) from by linarith [ha.2]) 3
  have ht : M < (s*K.G1 a (a+s)-2*K.G a (a+s))/(-s)^3 := by
    apply (lt_div_iff₀ (pow_pos hns _)).2
    nlinarith [mul_le_mul_of_nonneg_left hsCube hM.le]
  rw [K.R1_formula a s ha.1 ha.2 hs hsneg.ne]
  have he : (s*K.G1 a (a+s)-2*K.G a (a+s))/s^3 =
      -((s*K.G1 a (a+s)-2*K.G a (a+s))/(-s)^3) := by
    field_simp [hsneg.ne] <;> ring
  rw [he]
  linarith

theorem R1_strictMono (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) :
    StrictMonoOn (K.R1 a) (domain a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (-a) (1-a))
  · intro s hs
    exact (K.R1_deriv a s ha.1 ha.2 hs).continuousAt.continuousWithinAt
  · intro s hs
    change s∈interior (Ioo (-a) (1-a)) at hs
    rw [interior_Ioo] at hs
    rw [(K.R1_deriv a s ha.1 ha.2 hs).deriv]
    exact lt_of_lt_of_le (by positivity : 0<(8/3:ℝ)*K.ω)
      (K.R2_lower a s ha.1 ha.2 hs)

theorem optimizer_exists_unique (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) :
    ∃! s, s∈domain a ∧ K.R1 a s=0 := by
  obtain ⟨εL,hεL,hL⟩ := K.R1_left_endpoint a ha hω 1 (by norm_num)
  obtain ⟨εR,hεR,hR⟩ := K.R1_right_endpoint a ha hω 1 (by norm_num)
  let l := -a+min (a/2) (εL/2)
  let r := 1-a-min ((1-a)/2) (εR/2)
  have ha0 := ha.1
  have h1a := sub_pos.mpr ha.2
  have hlpos : 0<min (a/2) (εL/2) := by positivity
  have hrpos : 0<min ((1-a)/2) (εR/2) := by positivity
  have hl0 : l<0 := by dsimp [l]; linarith [min_le_left (a/2) (εL/2),ha.1]
  have hr0 : 0<r := by dsimp [r]; linarith [min_le_left ((1-a)/2) (εR/2),ha.2]
  have hl : l∈domain a := by
    constructor
    · dsimp [l]; linarith
    · linarith [ha.2]
  have hr : r∈domain a := by
    constructor
    · linarith [ha.1]
    · dsimp [r]; linarith
  have hln : K.R1 a l < -1 := hL l hl (by dsimp [l]; linarith [min_le_right (a/2) (εL/2)])
  have hrn : 1<K.R1 a r := hR r hr (by dsimp [r]; linarith [min_le_right ((1-a)/2) (εR/2)])
  have hsub : Icc l r ⊆ domain a := by
    intro x hx
    exact ⟨lt_of_lt_of_le hl.1 hx.1,lt_of_le_of_lt hx.2 hr.2⟩
  have hcont : ContinuousOn (K.R1 a) (Icc l r) := by
    intro x hx
    exact (K.R1_deriv a x ha.1 ha.2 (hsub hx)).continuousAt.continuousWithinAt
  have hh : (0:ℝ)∈Icc (K.R1 a l) (K.R1 a r) := ⟨by linarith,by linarith⟩
  obtain ⟨z,hz,hez⟩ := intermediate_value_Icc (by linarith : l≤r) hcont hh
  refine ⟨z,⟨hsub hz,hez⟩,?_⟩
  intro y hy
  rcases lt_trichotomy y z with hlt|heq|hgt
  · have hh := K.R1_strictMono a ha hω hy.1 (hsub hz) hlt
    linarith [hy.2,hez]
  · exact heq
  · have hh := K.R1_strictMono a ha hω (hsub hz) hy.1 hgt
    linarith [hy.2,hez]

theorem optimizer_strict_min (a z : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (hz : z∈domain a) (root : K.R1 a z=0) (x : ℝ) (hx : x∈domain a) (hne : x≠z) :
    K.R a z<K.R a x := by
  have hmono:=K.R1_strictMono a ha hω
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have hsub : Icc x z ⊆ domain a := fun y hy =>
      ⟨lt_of_lt_of_le hx.1 hy.1,lt_of_le_of_lt hy.2 hz.2⟩
    have hcont : ContinuousOn (K.R a) (Icc x z) := by
      intro y hy; exact (K.R_deriv a y ha.1 ha.2 (hsub hy)).continuousAt.continuousWithinAt
    have hm : StrictAntiOn (K.R a) (Icc x z) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc x z) hcont
      intro y hy
      rw [interior_Icc] at hy
      have hy' : y∈domain a := hsub ⟨hy.1.le,hy.2.le⟩
      rw [(K.R_deriv a y ha.1 ha.2 hy').deriv]
      exact lt_of_lt_of_eq (hmono hy' hz hy.2) root
    exact hm (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  · have hsub : Icc z x ⊆ domain a := fun y hy =>
      ⟨lt_of_lt_of_le hz.1 hy.1,lt_of_le_of_lt hy.2 hx.2⟩
    have hcont : ContinuousOn (K.R a) (Icc z x) := by
      intro y hy; exact (K.R_deriv a y ha.1 ha.2 (hsub hy)).continuousAt.continuousWithinAt
    have hm : StrictMonoOn (K.R a) (Icc z x) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc z x) hcont
      intro y hy
      rw [interior_Icc] at hy
      have hy' : y∈domain a := hsub ⟨hy.1.le,hy.2.le⟩
      rw [(K.R_deriv a y ha.1 ha.2 hy').deriv, ←root]
      exact hmono hz hy' hy.1
    exact hm (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt

theorem optimizer_sign (a z : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (hz : z∈domain a) (root : K.R1 a z=0) :
    (z=0 ↔ K.Xi a=0) ∧ (0<z ↔ K.Xi a<0) ∧ (z<0 ↔ 0<K.Xi a) := by
  have h0 : (0:ℝ)∈domain a := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hm := K.R1_strictMono a ha hω
  have hr0 := K.R1_zero a
  rcases lt_trichotomy z 0 with hneg|heq|hpos
  · have hh := hm hz h0 hneg
    rw [root,hr0] at hh
    have hp : 0<K.Xi a := by linarith
    simp [ne_of_lt hneg,ne_of_gt hp,not_lt_of_ge hneg.le,not_lt_of_ge hp.le,hneg,hp]
  · subst z
    rw [hr0] at root
    have he : K.Xi a=0 := by linarith
    simp [he]
  · have hh := hm h0 hz hpos
    rw [root,hr0] at hh
    have hn : K.Xi a<0 := by linarith
    simp [ne_of_gt hpos,ne_of_lt hn,hpos,hn,not_lt_of_ge hpos.le,not_lt_of_ge hn.le]

theorem optimizer_stationary (a z : ℝ) (ha : a∈Ioo (0:ℝ) 1)
    (hz : z∈domain a) (root : K.R1 a z=0) (hne : z≠0) :
    z*K.G1 a (a+z)=2*K.G a (a+z) := by
  rw [K.R1_formula a z ha.1 ha.2 hz hne] at root
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp root).resolve_right (pow_ne_zero 3 hne))


def Radj (a : ℝ) (s : ℝ) : ℝ := K.R a s-(4/3:ℝ)*K.ω*s^2

theorem Radj_convex (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) :
    ConvexOn ℝ (domain a) (K.Radj a) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy ell μ hEll hμ hsm
  have hh := K.R_strong_ineq a x y ell μ ha.1 ha.2 hx hy hEll hμ hsm
  simp only [smul_eq_mul, Radj]
  calc
    _ ≤ ell*K.R a x+μ*K.R a y-(4/3:ℝ)*K.ω*ell*μ*(x-y)^2-
        (4/3:ℝ)*K.ω*(ell*x+μ*y)^2 := by linarith
    _ = _ := by rw [show μ=1-ell by linarith]; ring

theorem Radj_deriv (a x : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hx : x∈domain a) :
    HasDerivAt (K.Radj a) (K.R1 a x-(8/3:ℝ)*K.ω*x) x := by
  have hh := (K.R_deriv a x ha.1 ha.2 hx).sub
    (((hasDerivAt_id x).pow 2).const_mul ((4/3:ℝ)*K.ω))
  convert hh using 1
  · rfl
  · simp [id] <;> ring

theorem R_first_order (a x y : ℝ) (ha : a∈Ioo (0:ℝ) 1)
    (hx : x∈domain a) (hy : y∈domain a) :
    K.R a x+K.R1 a x*(y-x)+(4/3:ℝ)*K.ω*(y-x)^2 ≤ K.R a y := by
  have hfc := K.Radj_convex a ha
  rcases lt_trichotomy x y with hlt|heq|hgt
  · have hh:=hfc.le_slope_of_hasDerivAt hx hy hlt (K.Radj_deriv a x ha hx)
    rw [slope_def_field] at hh
    have h := (le_div_iff₀ (sub_pos.mpr hlt)).1 hh
    unfold Radj at h
    nlinarith
  · subst y; simp
  · have hh:=hfc.slope_le_of_hasDerivAt hy hx hgt (K.Radj_deriv a x ha hx)
    rw [slope_def_field] at hh
    have h := (div_le_iff₀ (sub_pos.mpr hgt)).1 hh
    unfold Radj at h
    nlinarith

theorem optimizer_gap (a z x : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (hz : z∈domain a) (hx : x∈domain a) (root : K.R1 a z=0) :
    (4/3:ℝ)*K.ω*(x-z)^2 ≤ K.R a x-K.R a z := by
  have hh := K.R_first_order a z x ha hz hx
  rw [root, zero_mul, add_zero] at hh
  linarith

theorem trial_value_bound (a z x : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (hz : z∈domain a) (hx : x∈domain a) (root : K.R1 a z=0) :
    K.R a x-3*(K.R1 a x)^2/(16*K.ω) ≤ K.R a z := by
  have hh := K.R_first_order a x z ha hx hz
  have hsq := mul_nonneg (show 0≤(4/3:ℝ)*K.ω by positivity)
    (sq_nonneg ((z-x)+K.R1 a x/((8/3:ℝ)*K.ω)))
  have he : (4/3:ℝ)*K.ω*((z-x)+K.R1 a x/((8/3:ℝ)*K.ω))^2 =
      K.R1 a x*(z-x)+(4/3:ℝ)*K.ω*(z-x)^2+
      3*(K.R1 a x)^2/(16*K.ω) := by field_simp [hω.ne']; ring
  rw [he] at hsq
  linarith

theorem trial_distance_bound (a z x : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (hz : z∈domain a) (hx : x∈domain a) (root : K.R1 a z=0) :
    |x-z|≤3*|K.R1 a x|/(8*K.ω) := by
  have h1:=K.R_first_order a z x ha hz hx
  have h2:=K.R_first_order a x z ha hx hz
  rw [root,zero_mul,add_zero] at h1
  have hh : (8/3:ℝ)*K.ω*(x-z)^2 ≤ K.R1 a x*(x-z) := by nlinarith
  rcases lt_trichotomy x z with hlt|heq|hgt
  · have hn : 0<z-x := sub_pos.mpr hlt
    have hh' : (8/3:ℝ)*K.ω*(z-x) ≤ -(K.R1 a x) := by
      apply le_of_mul_le_mul_right _ hn
      nlinarith
    rw [abs_of_neg (sub_neg.mpr hlt)]
    apply (le_div_iff₀ (by positivity : 0<8*K.ω)).2
    nlinarith [neg_le_abs (K.R1 a x)]
  · subst x; simp [root]
  · have hn : 0<x-z := sub_pos.mpr hgt
    have hh' : (8/3:ℝ)*K.ω*(x-z) ≤ K.R1 a x := by
      apply le_of_mul_le_mul_right _ hn
      nlinarith
    rw [abs_of_pos hn]
    apply (le_div_iff₀ (by positivity : 0<8*K.ω)).2
    nlinarith [le_abs_self (K.R1 a x)]

/-- Whole physical loss for the two input rows. -/
def decrement (a s : ℝ) : ℝ :=
    |(1-(a+s))-(1-a)|+|(a+s)-a|-
    ∑ i, |K.ν (a+s) i-K.ν a i|

theorem decrement_eq (a s : ℝ) : K.decrement a s=2*K.ω*|s| := by
  unfold decrement ω q
  have hi : ∀ i, K.ν (a+s) i-K.ν a i=s*K.δ i := by
    intro i; simp only [K.ν_eq_affine]; ring
  simp_rw [hi, abs_mul, ← Finset.mul_sum]
  rw [show (1-(a+s))-(1-a)= -s by ring, abs_neg,
      show a+s-a=s by ring]
  ring

theorem disjoint_case (a s : ℝ) (hq : K.q=1) : K.decrement a s=0 := by
  rw [K.decrement_eq, ω, hq]; ring

def Rclosed (a s : ℝ) : ℝ := if s=0 then K.G2 a/2 else K.G a (a+s)/s^2

theorem Rclosed_eq_R (a s : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hs : s∈domain a) :
    K.Rclosed a s=K.R a s := by
  by_cases h : s=0
  · subst s; simp [Rclosed,K.R_zero]
  · rw [Rclosed,if_neg h,K.R_nonzero_eq a s ha.1 ha.2 hs h]

theorem Rclosed_continuous (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) :
    Continuous (K.Rclosed a) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hz : s=0
  · subst s
    have h0 : (0:ℝ)∈domain a := ⟨by linarith [ha.1],by linarith [ha.2]⟩
    have hEq : K.Rclosed a =ᶠ[𝓝 0] K.R a := by
      filter_upwards [Ioo_mem_nhds h0.1 h0.2] with x hx
      exact K.Rclosed_eq_R a x ha hx
    exact (K.R_deriv a 0 ha.1 ha.2 h0).continuousAt.congr hEq.symm
  · have hEq : K.Rclosed a =ᶠ[𝓝 s] (fun x => K.G a (a+x)/x^2) := by
      have he : ({0}ᶜ : Set ℝ)∈𝓝 s := isOpen_compl_singleton.mem_nhds (by simpa using hz)
      filter_upwards [he] with x hx
      exact if_neg (by simpa using hx)
    have hc : ContinuousAt (fun x : ℝ => K.G a (a+x)/x^2) s :=
      ((K.G_cont a).continuousAt.comp (by fun_prop : ContinuousAt (fun x:ℝ => a+x) s)).div
      (continuousAt_id.pow 2) (pow_ne_zero _ hz)
    exact hc.congr hEq.symm

theorem h_min (x : ℝ) (hx0 : 0<x) (hx1 : x<1) : 4≤h x := by
  have hz : 0<x*(1-x) := mul_pos hx0 (sub_pos.mpr hx1)
  have he : h x=1/(x*(1-x)) := by unfold h; field_simp [hx0.ne',(sub_pos.mpr hx1).ne']; ring
  rw [he]
  apply (le_div_iff₀ hz).2
  nlinarith [sq_nonneg (x-1/2)]

theorem R_lower (a s : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hs : s∈domain a) :
    2*K.ω≤K.R a s := by
  have hw : 0≤K.ω := by unfold ω; linarith [K.q_le_one]
  let f : ℝ→ℝ := fun r => 4*K.ω*(1-r)
  let g : ℝ→ℝ := fun r => (1-r)*K.G2 (a+r*s)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : ContinuousOn g (uIcc (0:ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).mul (K.G2_cont_seg a s ha.1 ha.2 hs)
  have hpoint : ∀ r∈Icc (0:ℝ) 1, f r≤g r := by
    intro r hr
    have hx:=seg a s r ha.1 ha.2 hs hr
    have hc := K.curvature2 _ hx.1 hx.2
    rw [← K.G2_eq_F2] at hc
    have hh := le_trans (mul_le_mul_of_nonneg_left (h_min _ hx.1 hx.2) hw) hc
    dsimp [f,g]
    rw [show 4*K.ω*(1-r)=(1-r)*(K.ω*4) by ring]
    exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hr.2)
  have H := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (show IntervalIntegrable f volume 0 1 from hf.intervalIntegrable 0 1) (show IntervalIntegrable g volume 0 1 from hg.intervalIntegrable) hpoint
  change (∫ r in (0:ℝ)..1, 4*K.ω*(1-r))≤K.R a s at H
  have hI : IntervalIntegrable (fun r:ℝ=>r) volume 0 1 := continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    hI, intervalIntegral.integral_const, integral_id] at H
  norm_num at H
  linarith

theorem Rclosed_lower (a s : ℝ) (ha : a∈Ioo (0:ℝ) 1)
    (hs : s∈Icc (-a) (1-a)) : 2*K.ω≤K.Rclosed a s := by
  have hc : IsClosed {x : ℝ | 2*K.ω≤K.Rclosed a x} :=
    isClosed_le continuous_const (K.Rclosed_continuous a ha)
  have hsub : domain a⊆{x : ℝ | 2*K.ω≤K.Rclosed a x} := by
    intro x hx
    rw [Set.mem_setOf_eq,K.Rclosed_eq_R a x ha hx]
    exact K.R_lower a x ha hx
  have hcl : closure (domain a)⊆{x : ℝ | 2*K.ω≤K.Rclosed a x} := closure_minimal hsub hc
  apply hcl
  rw [domain,closure_Ioo (by linarith : -a≠1-a)]
  exact hs

theorem Rclosed_optimizer_gap (a z x : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (hz : z∈domain a) (root : K.R1 a z=0) (hx : x∈Icc (-a) (1-a)) :
    K.Rclosed a z+(4/3:ℝ)*K.ω*(x-z)^2≤K.Rclosed a x := by
  have hc : IsClosed {y : ℝ | K.Rclosed a z+(4/3:ℝ)*K.ω*(y-z)^2≤K.Rclosed a y} :=
    isClosed_le (by fun_prop) (K.Rclosed_continuous a ha)
  have hsub : domain a⊆{y : ℝ | K.Rclosed a z+(4/3:ℝ)*K.ω*(y-z)^2≤K.Rclosed a y} := by
    intro y hy
    rw [Set.mem_setOf_eq,K.Rclosed_eq_R a z ha hz,K.Rclosed_eq_R a y ha hy]
    linarith [K.optimizer_gap a z y ha hω hz hy root]
  have hcl := closure_minimal hsub hc
  apply hcl
  rw [domain,closure_Ioo (by linarith : -a≠1-a)]
  exact hx

def admissible (a : ℝ) : Set ℝ :=
  {s | s∈Icc (-a) (1-a) ∧ 0<K.G a (a+s)}

def actualRatio (a s : ℝ) : ℝ := (K.decrement a s)^2/(2*K.G a (a+s))

def optimalCoefficient (a : ℝ) : ℝ := sSup (K.actualRatio a '' K.admissible a)

theorem admissible_nonzero (a s : ℝ) (hs : s∈K.admissible a) : s≠0 := by
  intro he; subst s
  have hh:=hs.2
  rw [add_zero,K.G_ref] at hh
  linarith

theorem nonzero_admissible (a s : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (hs : s∈Icc (-a) (1-a)) (hn : s≠0) : s∈K.admissible a := by
  refine ⟨hs,?_⟩
  have hr := K.Rclosed_lower a s ha hs
  have hrpos : 0<K.Rclosed a s := by linarith
  rw [Rclosed,if_neg hn] at hrpos
  exact (div_pos_iff.mp hrpos).resolve_right (fun hh => not_lt_of_ge (sq_nonneg s) hh.2) |>.1

theorem ratio_eq (a s : ℝ) (hn : s≠0) (hg : 0<K.G a (a+s)) :
    K.actualRatio a s=2*K.ω^2/K.Rclosed a s := by
  unfold actualRatio
  rw [K.decrement_eq,Rclosed,if_neg hn]
  rw [mul_pow,mul_pow,sq_abs]
  field_simp [hn,hg.ne'] <;> ring

theorem coefficient_isLUB (a z : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (hz : z∈domain a) (root : K.R1 a z=0) :
    IsLUB (K.actualRatio a '' K.admissible a) (2*K.ω^2/K.Rclosed a z) := by
  have hzcl : z∈Icc (-a) (1-a) := ⟨hz.1.le,hz.2.le⟩
  have hrz : 0<K.Rclosed a z := by linarith [K.Rclosed_lower a z ha hzcl]
  refine ⟨?_ , ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hy
    have hnx := K.admissible_nonzero a x hx
    rw [K.ratio_eq a x hnx hx.2]
    have hrx : 0<K.Rclosed a x := by linarith [K.Rclosed_lower a x ha hx.1]
    have hle : K.Rclosed a z≤K.Rclosed a x := by
      linarith [K.Rclosed_optimizer_gap a z x ha hω hz root hx.1,
        mul_nonneg (by positivity : 0≤(4/3:ℝ)*K.ω) (sq_nonneg (x-z))]
    exact div_le_div_of_nonneg_left (by positivity) hrz hle
  · intro u hu
    by_cases hn : z=0
    · subst z
      by_contra hnu
      have hlt : u < 2*K.ω^2/K.Rclosed a 0 := lt_of_not_ge hnu
      let Q : ℝ→ℝ := fun s => 2*K.ω^2/K.Rclosed a s
      have hQ : ContinuousAt Q 0 :=
        continuousAt_const.div (K.Rclosed_continuous a ha).continuousAt hrz.ne'
      have he : ∀ᶠ x in 𝓝 (0:ℝ), u<Q x := hQ.tendsto.eventually (lt_mem_nhds hlt)
      obtain ⟨ε,hε,heps⟩ := Metric.eventually_nhds_iff_ball.mp he
      let x := min (ε/2) ((1-a)/2)
      have hx0 : 0<x := by have h1a:=sub_pos.mpr ha.2; dsimp [x]; positivity
      have hxe : x<ε := by dsimp [x]; linarith [min_le_left (ε/2) ((1-a)/2)]
      have hxcl : x∈Icc (-a) (1-a) := ⟨by linarith [ha.1],by
        dsimp [x]; linarith [min_le_right (ε/2) ((1-a)/2),ha.2]⟩
      have hxa := K.nonzero_admissible a x ha hω hxcl hx0.ne'
      have hsmall : x∈Metric.ball (0:ℝ) ε := by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hx0] using hxe
      have hh := heps x hsmall
      have hu' := hu (mem_image_of_mem _ hxa)
      rw [K.ratio_eq a x hx0.ne' hxa.2] at hu'
      exact not_lt_of_ge hu' hh
    · have hza := K.nonzero_admissible a z ha hω hzcl hn
      have hu' := hu (mem_image_of_mem _ hza)
      rwa [K.ratio_eq a z hn hza.2] at hu'

theorem coefficient_formula (a z : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (hz : z∈domain a) (root : K.R1 a z=0) :
    K.optimalCoefficient a=2*K.ω^2/K.R a z := by
  have hnonempty : (K.actualRatio a '' K.admissible a).Nonempty := by
    let x := (1-a)/2
    have hx : 0<x := by have h1a:=sub_pos.mpr ha.2; dsimp [x]; positivity
    have hxcl : x∈Icc (-a) (1-a) := ⟨by linarith [ha.1],by dsimp [x]; linarith [ha.2]⟩
    exact ⟨_,mem_image_of_mem _ (K.nonzero_admissible a x ha hω hxcl hx.ne')⟩
  unfold optimalCoefficient
  rw [(K.coefficient_isLUB a z ha hω hz root).csSup_eq hnonempty,
    K.Rclosed_eq_R a z ha hz]

theorem coefficient_attainment (a z x : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (hz : z∈domain a) (root : K.R1 a z=0) (hx : x∈K.admissible a) :
    K.actualRatio a x=K.optimalCoefficient a ↔ x=z := by
  have hnx := K.admissible_nonzero a x hx
  have hzcl : z∈Icc (-a) (1-a) := ⟨hz.1.le,hz.2.le⟩
  have hrz : 0<K.Rclosed a z := by linarith [K.Rclosed_lower a z ha hzcl]
  have hrx : 0<K.Rclosed a x := by linarith [K.Rclosed_lower a x ha hx.1]
  rw [K.coefficient_formula a z ha hω hz root,← K.Rclosed_eq_R a z ha hz,
    K.ratio_eq a x hnx hx.2]
  constructor
  · intro he
    by_contra hne
    have hgap:=K.Rclosed_optimizer_gap a z x ha hω hz root hx.1
    have hp : 0<(4/3:ℝ)*K.ω*(x-z)^2 := by positivity
    have hl : K.Rclosed a z<K.Rclosed a x := by linarith
    have hh := div_lt_div_of_pos_left (by positivity : 0<2*K.ω^2) hrz hl
    linarith
  · intro h; subst x; rfl

theorem tangent_only (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (hXi : K.Xi a=0) :
    K.optimalCoefficient a=4*K.ω^2/K.G2 a ∧
      (∀ x∈K.admissible a, K.actualRatio a x≠K.optimalCoefficient a) := by
  have h0 : (0:ℝ)∈domain a := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hroot : K.R1 a 0=0 := by rw [K.R1_zero,hXi]; ring
  constructor
  · rw [K.coefficient_formula a 0 ha hω h0 hroot,K.R_zero]
    ring
  · intro x hx he
    exact K.admissible_nonzero a x hx ((K.coefficient_attainment a 0 x ha hω h0 hroot hx).1 he)


end Experiment
end TraceEntropy.Binary


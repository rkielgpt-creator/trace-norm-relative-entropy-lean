module
public import TraceNormV2ExplicitProofAux
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace TraceEntropy.Quantum

theorem reciprocal_power_integrable (a:ℝ) (ha:0<a) (k:ℕ) (hk:2≤k) :
    IntegrableOn (fun s:ℝ => 1/(s+a)^k) (Ioi 0) := by
  have hk':(1:ℝ)<(k:ℝ):=by exact_mod_cast (show 1<k by omega)
  have h:=integrableOn_add_rpow_Ioi_of_lt (a:=-(k:ℝ)) (m:=a) (c:=0) (by linarith) (by linarith)
  refine h.congr_fun (fun s hs=>?_) measurableSet_Ioi
  have hp:0<s+a:=by linarith [show 0<s from hs]
  change (s+a)^(-(k:ℝ))=1/(s+a)^k
  rw [Real.rpow_neg hp.le,Real.rpow_natCast,one_div]

theorem reciprocal_square_integral (a:ℝ) (ha:0<a) :
    ∫ s:ℝ in Ioi 0,1/(s+a)^2=1/a := by
  have hD (s:ℝ) (hs:s∈Ici 0) : HasDerivAt (fun u:ℝ=>-(u+a)⁻¹) (1/(s+a)^2) s := by
    have hp:0<s+a:=by linarith [show 0≤s from hs]
    have hd:HasDerivAt (fun u:ℝ=>u+a) 1 s:=by simpa using (hasDerivAt_id s).add_const a
    have hi:= (hd.inv hp.ne').neg
    convert hi using 1 <;> simp [id_eq,Function.comp_def] <;> field_simp [hp.ne'] <;> ring
  have hlim:Tendsto (fun s:ℝ=>-(s+a)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ a tendsto_id)).neg
  simpa [one_div] using integral_Ioi_of_hasDerivAt_of_tendsto' hD (reciprocal_power_integrable a ha 2 le_rfl) hlim

theorem reciprocal_cubic_integral (a:ℝ) (ha:0<a) :
    ∫ s:ℝ in Ioi 0,1/(s+a)^3=1/(2*a^2) := by
  have hD (s:ℝ) (hs:s∈Ici 0) : HasDerivAt (fun u:ℝ=>-1/(2*(u+a)^2)) (1/(s+a)^3) s := by
    have hp:0<s+a:=by linarith [show 0≤s from hs]
    have hd:HasDerivAt (fun u:ℝ=>u+a) 1 s:=by simpa using (hasDerivAt_id s).add_const a
    have hh := ((hd.pow 2).const_mul 2).inv (by positivity : 2*(s+a)^2≠0)
    convert hh.neg using 1
    · funext u
      change -1/(2*(u+a)^2)=-(2*(u+a)^2)⁻¹
      simp [div_eq_mul_inv]
    · simp [one_div] <;> field_simp [hp.ne'] <;> ring
  have hlim:Tendsto (fun s:ℝ=>-1/(2*(s+a)^2)) atTop (𝓝 0) := by
    have h:Tendsto (fun s:ℝ=>(s+a)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ a tendsto_id)
    have h':Tendsto (fun s:ℝ=>(-1/2:ℝ)*(s+a)⁻¹^2) atTop (𝓝 0) := by simpa using (h.pow 2).const_mul (-1/2:ℝ)
    apply h'.congr'
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp [show s+a≠0 by linarith] <;> ring
  have h:=integral_Ioi_of_hasDerivAt_of_tendsto' hD (reciprocal_power_integrable a ha 3 (by norm_num)) hlim
  simpa only [zero_add,zero_sub,neg_div,neg_neg] using h


def logKernel (a s:ℝ) := (1+s)⁻¹-(a+s)⁻¹

theorem logKernel_integrable (a:ℝ) (ha:0<a) : IntegrableOn (logKernel a) (Ioi 0) := by
  let m:=min 1 a
  have hm:0<m:=lt_min (by norm_num) ha
  have hI:IntegrableOn (fun s=>|a-1| * (1/(s+m)^2)) (Ioi 0):=
    (reciprocal_power_integrable m hm 2 le_rfl).const_mul _
  apply hI.mono'
  · have hm':Measurable (logKernel a):=by unfold logKernel;fun_prop
    exact hm'.aestronglyMeasurable
  rw [ae_restrict_iff' measurableSet_Ioi]
  apply ae_of_all
  intro s hs
  have h0:0<s:=hs
  have h1:0<1+s:=by linarith
  have h2:0<a+s:=by linarith
  have hm':0<s+m:=by linarith
  have he:logKernel a s=(a-1)/((1+s)*(a+s)):=by unfold logKernel;field_simp [h1.ne',h2.ne'];ring
  rw [Real.norm_eq_abs,he,abs_div,abs_of_pos (mul_pos h1 h2),←mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply one_div_le_one_div_of_le (by positivity)
  have hma:m≤a:=min_le_right _ _
  have hm1:m≤1:=min_le_left _ _
  nlinarith [mul_nonneg (show 0≤1-m by linarith) (show 0≤s+a by linarith),mul_nonneg (show 0≤a-m by linarith) hm'.le]

theorem logKernel_integral (a:ℝ) (ha:0<a) : ∫ s:ℝ in Ioi 0,logKernel a s=Real.log a := by
  have hD (s:ℝ) (hs:s∈Ici 0) : HasDerivAt (fun u:ℝ=>Real.log (1+u)-Real.log (a+u)) (logKernel a s) s := by
    have h1:0<1+s:=by linarith [show 0≤s from hs]
    have h2:0<a+s:=by linarith [show 0≤s from hs]
    have d1:HasDerivAt (fun u:ℝ=>1+u) 1 s:=by simpa using (hasDerivAt_id s).const_add 1
    have d2:HasDerivAt (fun u:ℝ=>a+u) 1 s:=by simpa using (hasDerivAt_id s).const_add a
    change HasDerivAt ((fun u:ℝ=>Real.log (1+u))-(fun u:ℝ=>Real.log (a+u))) (logKernel a s) s
    simpa [logKernel,Function.comp_def] using ((Real.hasDerivAt_log h1.ne').comp s d1).sub ((Real.hasDerivAt_log h2.ne').comp s d2)
  have hratio:Tendsto (fun s:ℝ=>(1+s)/(a+s)) atTop (𝓝 1) := by
    have h:= (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ a tendsto_id)).const_mul (1-a)
    have h':Tendsto (fun s:ℝ=>1+(1-a)*(s+a)⁻¹) atTop (𝓝 1) := by
      simpa [Function.comp_def] using h.const_add 1
    apply h'.congr'
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp [show a+s≠0 by linarith,show s+a≠0 by linarith] <;> ring
  have hl: Tendsto (fun s:ℝ=>Real.log (1+s)-Real.log (a+s)) atTop (𝓝 0) := by
    have h:=(Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hratio
    rw [Real.log_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with s hs
    change Real.log ((1+s)/(a+s))=_
    rw [Real.log_div (by linarith : 1+s≠0) (by linarith : a+s≠0)]
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hD (logKernel_integrable a ha) hl

/-- Scalar trace integrands for x log x and its first derivative, each
integrable individually (so no subtraction of divergent integrals). -/
def entropyKernel (a s:ℝ) := a*logKernel a s
def entropyDerivativeKernel (a s:ℝ) := logKernel a s+a/(a+s)^2

theorem entropyKernel_integrable (a:ℝ) (ha:0<a) : IntegrableOn (entropyKernel a) (Ioi 0) :=
  (logKernel_integrable a ha).const_mul a

theorem entropyKernel_integral (a:ℝ) (ha:0<a) : ∫ s:ℝ in Ioi 0,entropyKernel a s=a*Real.log a := by
  change (∫ s:ℝ in Ioi 0,a*logKernel a s)=_
  rw [integral_const_mul,logKernel_integral a ha]

theorem entropyDerivativeKernel_integrable (a:ℝ) (ha:0<a) : IntegrableOn (entropyDerivativeKernel a) (Ioi 0) := by
  refine (logKernel_integrable a ha).add ?_
  have hI:IntegrableOn (fun s:ℝ=>a*(1/(s+a)^2)) (Ioi 0):=(reciprocal_power_integrable a ha 2 le_rfl).const_mul a
  exact hI.congr_fun (fun s _=>by simp [add_comm,div_eq_mul_inv]) measurableSet_Ioi

theorem entropyDerivativeKernel_integral (a:ℝ) (ha:0<a) :
    ∫ s:ℝ in Ioi 0,entropyDerivativeKernel a s=Real.log a+1 := by
  have hI0:IntegrableOn (fun s:ℝ=>a*(1/(s+a)^2)) (Ioi 0):=(reciprocal_power_integrable a ha 2 le_rfl).const_mul a
  have hI:IntegrableOn (fun s=>a/(a+s)^2) (Ioi 0):=
    hI0.congr_fun (fun s _=>by simp [add_comm,div_eq_mul_inv]) measurableSet_Ioi
  unfold entropyDerivativeKernel
  rw [integral_add (logKernel_integrable a ha) hI,logKernel_integral a ha]
  have he:(fun s:ℝ=>a/(a+s)^2)=fun s=>a*(1/(s+a)^2):=by funext s;ring
  rw [he,integral_const_mul,reciprocal_square_integral a ha]
  field_simp [ha.ne']

theorem entropyDerivativeKernel_identity (a s:ℝ) (ha:0<a) (hs:0<s) :
    entropyDerivativeKernel a s=(1+s)⁻¹-s/(a+s)^2 := by
  unfold entropyDerivativeKernel logKernel
  field_simp [show 1+s≠0 by linarith,show a+s≠0 by linarith] <;> ring

end TraceEntropy.Quantum

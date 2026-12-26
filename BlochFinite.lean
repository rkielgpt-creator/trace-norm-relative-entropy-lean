module
public import TraceNormV2ExplicitProofAux
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import BlochDephasing
@[expose] public section

open scoped BigOperators Topology
open Real Set Filter

noncomputable section
namespace TraceEntropy.Bloch

theorem finiteWitness_radius : radius finiteWitness=1 := by
  unfold radius finiteWitness
  norm_num [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤31)]

theorem entropy_z15 : Real.log 2-φ (15/16)=(5/32)*Real.log 2+(31/32)*Real.log (32/31) := by
  unfold φ
  have h1 : Real.log (31/16:ℝ)=Real.log 2-Real.log (32/31) := by
    rw [← Real.log_div (by norm_num : (2:ℝ)≠0) (by norm_num : (32/31:ℝ)≠0)]
    norm_num
  have h2 : Real.log (1/16:ℝ)= -4*Real.log 2 := by
    rw [show (1/16:ℝ)=(2^4)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  norm_num
  rw [h1,h2]
  ring

theorem finite_production_upper : production (7/2) (1/1000) finiteWitness<4507/32000 := by
  let s:=Real.tanh (7/2)
  let d:=s-15/16
  have hd : d∈Ioo (0:ℝ) (1/16) := ⟨by dsimp [d,s]; linarith [tanh_seven_half_gt],
    by dsimp [d,s]; linarith [Real.tanh_lt_one (7/2:ℝ)]⟩
  have hz : outZ (7/2) (1/1000) (15/16)=(15/16)+d/1000 := by unfold outZ; dsimp [d,s]; ring
  have hmon := φ_strictMono (show (15/16:ℝ)∈Icc 0 1 by norm_num)
      (show 15/16+d/1000∈Icc (0:ℝ) 1 from ⟨by linarith [hd.1],by linarith [hd.2]⟩)
      (by linarith [hd.1] : (15/16:ℝ)<15/16+d/1000)
  have hlog2 : Real.log 2<7/10 := by linarith [Real.log_two_lt_d9]
  have hlog32 : Real.log (32/31)<1/31 := by
    have h:=Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<32/31) (by norm_num : (32/31:ℝ)≠1)
    norm_num at h; linarith
  have hphi : Real.log 2-φ (15/16)<9/64 := by rw [entropy_z15]; linarith
  unfold production
  rw [finiteWitness_radius,φ_one]
  change Real.log 2-φ (outZ (7/2) (1/1000) (15/16))+(7/2)*(1/1000)*d<_
  rw [hz]
  linarith [hd.2]

theorem finite_production_pos : 0<production (7/2) (1/1000) finiteWitness := by
  have hh : (0:ℝ)<7/2 := by norm_num
  have he : (1/1000:ℝ)∈Icc 0 1 := by norm_num
  have hp := popDef_lower (7/2) (1/1000) finiteWitness.2 hh he (z_mem _ finiteWitness_mem)
  have hc := cohDef_lower finiteWitness finiteWitness_mem
  have hu : 0<finiteWitness.1^2/2 := by unfold finiteWitness; positivity
  rw [production_split]
  nlinarith [hu,hc,hp,show 0≤(1/1000:ℝ)*(Real.tanh (7/2)-finiteWitness.2)^2/2 by positivity]

/-- Exact numerical certificate of Theorem 8.1 for the actual loss model. -/
theorem finite_primitive_separation :
    LambdaCoefficient (7/2) (1/1000)>8125/27042 ∧
    (8125/27042:ℝ)>2/7 ∧ 2/7>resetCoefficient (7/2) := by
  have hh : (0:ℝ)<7/2 := by norm_num
  have hE : (1/1000:ℝ)∈Icc 0 1 := by norm_num
  have hl := finite_loss_sq
  have hS := finite_production_upper
  have hSp := finite_production_pos
  have hratio : (8125/27042:ℝ)<ratio (7/2) (1/1000) finiteWitness := by
    unfold ratio
    apply (lt_div_iff₀ (by positivity : 0<2*production (7/2) (1/1000) finiteWitness)).2
    nlinarith [hl,hS]
  have hc : ratio (7/2) (1/1000) finiteWitness≤LambdaCoefficient (7/2) (1/1000) := by
    unfold LambdaCoefficient
    exact le_csSup (Lambda_bdd _ _ hh hE) (Or.inr ⟨finiteWitness,finiteWitness_mem,hSp,rfl⟩)
  refine ⟨hratio.trans_le hc,by norm_num,?_⟩
  rw [reset_coefficient _ hh]
  exact (div_lt_iff₀ hh).2 (by linarith [Real.tanh_lt_one (7/2:ℝ)])

def tangentRadius (s u v z t : ℝ) : ℝ := Real.sqrt ((t*u)^2+(t*v)^2+(s+t*z)^2)
def radiusPrime (s u v z t : ℝ) : ℝ := ((u^2+v^2+z^2)*t+s*z)/tangentRadius s u v z t

theorem tangentRadius_zero (s u v z : ℝ) (hs : 0<s) : tangentRadius s u v z 0=s := by
  simp [tangentRadius,Real.sqrt_sq_eq_abs,abs_of_pos hs]

theorem tangentRadius_cont (s u v z : ℝ) : Continuous (tangentRadius s u v z) := by
  unfold tangentRadius; fun_prop

theorem radiusPrime_zero (s u v z : ℝ) (hs : 0<s) :
    radiusPrime s u v z 0=z := by
  unfold radiusPrime
  rw [tangentRadius_zero s u v z hs]
  field_simp [hs.ne'] <;> ring

theorem tangentRadius_deriv (s u v z t : ℝ) (hr : 0<tangentRadius s u v z t) :
    HasDerivAt (tangentRadius s u v z) (radiusPrime s u v z t) t := by
  have hf : HasDerivAt (fun t:ℝ=>(t*u)^2+(t*v)^2+(s+t*z)^2)
      (2*((u^2+v^2+z^2)*t+s*z)) t := by
    convert (((hasDerivAt_id t).mul_const u).pow 2).add
      ((((hasDerivAt_id t).mul_const v).pow 2).add
      (((hasDerivAt_const t s).add ((hasDerivAt_id t).mul_const z)).pow 2)) using 1
    · funext t; simp [id] <;> ring
    · simp [id] <;> ring
  have hnonzero : ((t*u)^2+(t*v)^2+(s+t*z)^2)≠0 := by
    intro he; unfold tangentRadius at hr; rw [he,Real.sqrt_zero] at hr; linarith
  have h := (Real.hasDerivAt_sqrt hnonzero).comp t hf
  convert h using 1
  · funext t; rfl
  · unfold radiusPrime tangentRadius
    field_simp [show Real.sqrt ((t*u)^2+(t*v)^2+(s+t*z)^2)≠0 from hr.ne'] <;> ring

theorem radiusPrime_deriv_zero (s u v z : ℝ) (hs : 0<s) :
    HasDerivAt (radiusPrime s u v z) ((u^2+v^2)/s) 0 := by
  have hr : 0<tangentRadius s u v z 0 := by rwa [tangentRadius_zero s u v z hs]
  have hR:=tangentRadius_deriv s u v z 0 hr
  have hN:=((hasDerivAt_id (0:ℝ)).const_mul (u^2+v^2+z^2)).add (hasDerivAt_const 0 (s*z))
  have h:=hN.div hR hr.ne'
  convert h using 1
  · funext t; simp [radiusPrime,id]
  · rw [radiusPrime_zero s u v z hs,tangentRadius_zero s u v z hs]
    simp [id]
    field_simp [hs.ne'] <;> ring

def inputTangentEntropy (h u v z t : ℝ) : ℝ :=
    quantumRelEntropy h (t*u) (t*v) (Real.tanh h+t*z)

def Qbkm (h u v z : ℝ) : ℝ :=
    h/Real.tanh h*(u^2+v^2)+z^2/(1-(Real.tanh h)^2)

/-- The actual directional relative-entropy Hessian in equation (6) at τ. -/
theorem actual_BKM_Hessian (h u v z : ℝ) (hh : 0<h) :
    deriv (deriv (inputTangentEntropy h u v z)) 0=Qbkm h u v z := by
  let s:=Real.tanh h
  have hs:=tanh_mem h hh
  have hs0 : 0<s := hs.1
  have hs1 : s<1 := hs.2
  have hR0 := tangentRadius_zero s u v z hs0
  have hR' : radiusPrime s u v z 0=z := radiusPrime_zero s u v z hs0
  have he : inputTangentEntropy h u v z=(fun t=>φ (tangentRadius s u v z t)-φ s-h*t*z) := by
    funext t
    unfold inputTangentEntropy
    rw [quantumRelEntropy_formula h (t*u) (t*v) (Real.tanh h+t*z) hh]
    unfold tangentRadius
    dsimp [s]
    ring
  rw [he]
  have hev : ∀ᶠ t in 𝓝 (0:ℝ),tangentRadius s u v z t∈Ioo (0:ℝ) 1 :=
    (tangentRadius_cont s u v z).continuousAt.eventually (Ioo_mem_nhds (by rwa [hR0]) (by rwa [hR0]))
  let f1 := fun t=>Real.artanh (tangentRadius s u v z t)*radiusPrime s u v z t-h*z
  have hde : deriv (fun t=>φ (tangentRadius s u v z t)-φ s-h*t*z)=ᶠ[𝓝 0] f1 := by
    filter_upwards [hev] with t ht
    have hr:=tangentRadius_deriv s u v z t ht.1
    have hg := (φ_deriv _ ⟨by linarith [ht.1],ht.2⟩).comp t hr
    have hn := ((hg.sub (hasDerivAt_const t (φ s))).sub (((hasDerivAt_id t).const_mul h).mul_const z))
    have hn' : HasDerivAt (fun t=>φ (tangentRadius s u v z t)-φ s-h*t*z) (f1 t) t := by
      convert hn using 1
      · funext y; simp [Function.comp_def,id] <;> ring
      · simp [f1,id] <;> ring
    exact hn'.deriv
  have hr := tangentRadius_deriv s u v z 0 (by rwa [hR0])
  have har := artanh_deriv (tangentRadius s u v z 0) (by rw [hR0]; exact ⟨by linarith [hs0],hs1⟩)
  have hd := (((har.comp 0 hr).mul (radiusPrime_deriv_zero s u v z hs0)).sub (hasDerivAt_const 0 (h*z))).congr_of_eventuallyEq hde
  rw [hd.deriv]
  unfold Qbkm
  simp only [Function.comp_apply]
  rw [hR0,hR']
  dsimp [s]
  rw [Real.artanh_tanh]
  ring

def tangentEnergy (h ε u v z : ℝ) : ℝ :=
  h/Real.tanh h*(u^2+v^2)+ε*(2-ε)*z^2/(1-(Real.tanh h)^2)

def tangentLoss (ε u v z : ℝ) : ℝ :=
  Real.sqrt (u^2+v^2+z^2)-(1-ε)*|z|

theorem tangentEnergy_actual (h ε u v z : ℝ) :
    Qbkm h u v z-Qbkm h 0 0 ((1-ε)*z)=tangentEnergy h ε u v z := by
  unfold Qbkm tangentEnergy
  ring

theorem tangentLoss_sq_bound (ε u v z : ℝ) (he : ε∈Icc (0:ℝ) 1) :
    (tangentLoss ε u v z)^2≤u^2+v^2+ε^2*z^2 := by
  let r:=Real.sqrt (u^2+v^2+z^2)
  have hr : r^2=u^2+v^2+z^2 := Real.sq_sqrt (by positivity)
  have hrn : 0≤r := Real.sqrt_nonneg _
  have hz : |z|≤r := by nlinarith [sq_abs z,abs_nonneg z,sq_nonneg u,sq_nonneg v]
  have h0 : 0≤(1-ε) * |z| * (r-|z|) := mul_nonneg (mul_nonneg (sub_nonneg.mpr he.2) (abs_nonneg _)) (sub_nonneg.mpr hz)
  unfold tangentLoss
  nlinarith [sq_abs z,h0]

def tangentCoefficient (h ε : ℝ) : ℝ := sSup
    {r:ℝ|∃ u v z:ℝ,0<tangentEnergy h ε u v z ∧
      r=(tangentLoss ε u v z)^2/tangentEnergy h ε u v z}

theorem tangent_exact (h ε : ℝ) (hh : 0<h) (he : ε∈Ioo (0:ℝ) 1) :
    tangentCoefficient h ε=Real.tanh h/h := by
  let s:=Real.tanh h
  have hs:=tanh_mem h hh
  have hs0 := hs.1
  have hs1 := hs.2
  have he0 := he.1
  have he1 := he.2
  have he2 : 0<2-ε := by linarith
  have hden : 0<1-s^2 := by dsimp [s]; nlinarith [mul_pos (sub_pos.mpr hs.2) (show 0<1+Real.tanh h by positivity)]
  have har : h<s/(1-s^2) := by
    have hh' := artanh_lt_rational s hs
    simpa [s,Real.artanh_tanh] using hh'
  have hineq : ε^2≤s/h*(ε*(2-ε)/(1-s^2)) := by
    have h0 : 1-s^2<s/h := by
      have hh' := (lt_div_iff₀ hden).mp har
      exact (lt_div_iff₀ hh).2 (by nlinarith)
    have h1 : ε*(2-ε)/(1-s^2)>0 := by positivity
    have hmul := mul_lt_mul_of_pos_right h0 h1
    have hcancel : (1-s^2)*(ε*(2-ε)/(1-s^2))=ε*(2-ε) := by field_simp [hden.ne'] <;> ring
    rw [hcancel] at hmul
    nlinarith [mul_nonneg he.1.le (sub_nonneg.mpr he.2.le)]
  have hL : IsLUB {r:ℝ|∃ u v z:ℝ,0<tangentEnergy h ε u v z∧
       r=(tangentLoss ε u v z)^2/tangentEnergy h ε u v z} (s/h) := by
    refine ⟨?_,?_⟩
    · rintro r ⟨u,v,z,hE,rfl⟩
      apply (div_le_iff₀ hE).2
      have hl := tangentLoss_sq_bound ε u v z ⟨he.1.le,he.2.le⟩
      have hm := mul_le_mul_of_nonneg_right hineq (sq_nonneg z)
      have hcalc : s/h*tangentEnergy h ε u v z=
        u^2+v^2+(s/h*(ε*(2-ε)/(1-s^2)))*z^2 := by
        unfold tangentEnergy
        dsimp [s] at *
        field_simp [hh.ne',hs.1.ne',hden.ne'] <;> ring
      rw [hcalc]
      linarith
    · intro c hc
      have hE : 0<tangentEnergy h ε 1 0 0 := by unfold tangentEnergy; simp <;> positivity
      have hr : (tangentLoss ε 1 0 0)^2/tangentEnergy h ε 1 0 0=s/h := by
        unfold tangentLoss tangentEnergy
        norm_num [s] <;> field_simp [hh.ne',hs.1.ne'] <;> ring
      exact hc ⟨1,0,0,hE,hr.symm⟩
  unfold tangentCoefficient
  exact hL.csSup_eq ⟨_,⟨1,0,0,by unfold tangentEnergy; simp <;> positivity,rfl⟩⟩

end TraceEntropy.Bloch


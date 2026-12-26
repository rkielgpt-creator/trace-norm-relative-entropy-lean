module
public import TraceNormV2ExplicitProofAux
public import BlochUniform
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Basic
@[expose] public section

open Set Filter Real
open scoped Topology

noncomputable section
namespace TraceEntropy.Bloch

/-- Weighted Cauchy–Schwarz with a possibly zero population denominator. -/
theorem ratio_upper_coherence (h ε : ℝ) (hh : 0<h) (he : ε∈Icc (0:ℝ) 1)
    (w : ℝ×ℝ) (hw : w∈halfDisk) (hp : 0<production h ε w) :
    ratio h ε w≤coherenceQuotient (Real.tanh h) w+ε := by
  let A:=cohDef w
  let B:=popDef h ε w.2
  let a:=cohLoss (Real.tanh h) w
  let b:=popLoss (Real.tanh h) ε w.2
  have he0 := he.1
  have hcl := cohDef_lower w hw
  have hpl := popDef_lower h ε w.2 hh he (z_mem w hw)
  have hA : 0≤A := (by positivity : 0≤w.1^2/2).trans hcl
  have hB : 0≤B := (by positivity : 0≤ε*(Real.tanh h-w.2)^2/2).trans hpl
  have hb : 0≤b := by unfold b popLoss; positivity
  have hb2 : b^2≤2*ε*B := by
    unfold b popLoss
    rw [mul_pow,sq_abs]
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_left hpl (show 0≤2*ε by positivity)]
  have hsum : 0<A+B := by rw [←production_split]; exact hp
  unfold ratio
  rw [loss_split,production_split]
  change (a+b)^2/(2*(A+B))≤_
  by_cases hu : w.1=0
  · have ha0 : a=0 := by
      unfold a cohLoss refDistance
      rw [hu]
      simp [Real.sqrt_sq_eq_abs]
    have hA0 : A=0 := by
      unfold A cohDef radius; rw [hu]; simp [Real.sqrt_sq_eq_abs]
    rw [ha0,hA0,zero_add,zero_add,coherenceQuotient,if_pos hu,zero_add]
    apply (div_le_iff₀ (by linarith)).2
    nlinarith
  · have hap:=cohDef_pos w hw hu
    have hAp : 0<A := hap
    rw [coherenceQuotient,if_neg hu]
    change _≤a^2/(2*A)+ε
    by_cases hB0 : B=0
    · have hb0 : b=0 := by rw [hB0,mul_zero] at hb2; nlinarith
      rw [hB0,hb0,add_zero,add_zero]
      linarith [he.1]
    have hBp : 0<B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hsum2 : 0<2*(A+B) := by positivity
    have hh : (a+b)^2*(A*B)≤(A+B)*(a^2*B+b^2*A) := by nlinarith [sq_nonneg (B*a-A*b)]
    have hc :
        (a+b)^2/(2*(A+B))≤a^2/(2*A)+b^2/(2*B) := by
      apply (div_le_iff₀ hsum2).2
      have hmul : 0<2*A*(2*B) := by positivity
      apply le_of_mul_le_mul_right _ hmul
      field_simp [hAp.ne',hBp.ne'] <;> nlinarith [hh]
    have hlast : b^2/(2*B)≤ε := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith
    exact hc.trans (add_le_add_right hlast _)

theorem tanh_tendsto_one : Tendsto Real.tanh atTop (𝓝 1) := by
  have he : Tendsto (fun h:ℝ=>Real.exp (-2*h)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun x:ℝ=>2*x) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_id
    have hn := tendsto_neg_atTop_atBot.comp hmul
    simpa [Function.comp_def,neg_mul] using Real.tendsto_exp_atBot.comp hn
  have heq (x:ℝ) : Real.tanh x=(1-Real.exp (-2*x))/(1+Real.exp (-2*x)) := by
    rw [Real.tanh_eq,show -2*x= -x-x by ring,Real.exp_sub]
    have hp := Real.exp_pos x
    have hn := Real.exp_pos (-x)
    field_simp [hp.ne',show Real.exp x+Real.exp (-x)≠0 by positivity,
      show 1+Real.exp (-x)/Real.exp x≠0 by positivity] <;> ring
  have h1 : Tendsto (fun _:ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hh := (h1.sub he).div (h1.add he) (by norm_num : (1:ℝ)+0≠0)
  exact (by simpa using hh.congr (fun x=>(heq x).symm))

theorem epsilon_tendsto_zero (ε : ℝ→ℝ) (hε : Tendsto (fun h=>h*ε h) atTop (𝓝 0)) :
    Tendsto ε atTop (𝓝 0) := by
  have hi : Tendsto (fun h:ℝ=>h⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hh := hε.mul hi
  have he : (fun h:ℝ=>(h*ε h)*h⁻¹)=ᶠ[atTop] ε := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
    field_simp [hh.ne']
  simpa using hh.congr' he

theorem L_positive_witness : 0<L (1,0) := by
  have hw : ((1:ℝ),(0:ℝ))∈halfDisk := by simp [halfDisk]
  have hu : (1:ℝ)≠0 := by norm_num
  have hp:=cohDef_pos (1,0) hw hu
  unfold L coherenceQuotient
  rw [if_neg hu]
  have hl : 0<cohLoss 1 (1,0) := by
    unfold cohLoss refDistance
    norm_num
    have h:=Real.sq_sqrt (by norm_num:(0:ℝ)≤2)
    nlinarith [Real.sqrt_nonneg 2]
  positivity

theorem Lstar_pos : 0<Lstar := by
  obtain ⟨w,hw,hm,hmax⟩:=Lstar_attained
  exact L_positive_witness.trans_le (hmax (1,0) (by simp [halfDisk]))

theorem point_ratio_limit (ε : ℝ→ℝ) (hε : Tendsto (fun h=>h*ε h) atTop (𝓝 0))
    (w : ℝ×ℝ) (hw : w∈halfDisk) (hu : w.1≠0) :
    Tendsto (fun h=>ratio h (ε h) w) atTop (𝓝 (L w)) := by
  have hε0 := epsilon_tendsto_zero ε hε
  have hs:=tanh_tendsto_one
  have hout : Tendsto (fun h=>outZ h (ε h) w.2) atTop (𝓝 w.2) := by
    unfold outZ
    have h1 : Tendsto (fun _:ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hz : Tendsto (fun _:ℝ => w.2) atTop (𝓝 w.2) := tendsto_const_nhds
    simpa using (((h1.sub hε0).mul hz).add (hε0.mul hs))
  have hφ := φ_cont.continuousAt.tendsto.comp hout
  have hz : Tendsto (fun _:ℝ => w.2) atTop (𝓝 w.2) := tendsto_const_nhds
  have h1 : Tendsto (fun _:ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h2 : Tendsto (fun _:ℝ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hrad : Tendsto (fun _:ℝ => φ (radius w)) atTop (𝓝 (φ (radius w))) := tendsto_const_nhds
  have hu2 : Tendsto (fun _:ℝ => w.1^2) atTop (𝓝 (w.1^2)) := tendsto_const_nhds
  have hpop := hε.mul (hs.sub hz)
  have hProd : Tendsto (fun h=>production h (ε h) w) atTop (𝓝 (cohDef w)) := by
    unfold production cohDef
    rw [φ_abs]
    simpa [Function.comp_def] using (hrad.sub hφ).add hpop
  have hR : Tendsto (fun h=>refDistance (Real.tanh h) w) atTop (𝓝 (refDistance 1 w)) := by
    unfold refDistance
    have he := (hu2.add ((hs.sub hz).pow 2))
    exact Real.continuous_sqrt.continuousAt.tendsto.comp he
  have hab : Tendsto (fun h=>|Real.tanh h-w.2|) atTop (𝓝 |1-w.2|) :=
    continuous_abs.continuousAt.tendsto.comp (hs.sub hz)
  have hLoss : Tendsto (fun h=>loss h (ε h) w) atTop (𝓝 (cohLoss 1 w)) := by
    unfold loss cohLoss
    simpa using hR.sub ((h1.sub hε0).mul hab)
  have hp := cohDef_pos w hw hu
  have h := (hLoss.pow 2).div (h2.mul hProd) (show (2:ℝ)*cohDef w≠0 by positivity)
  simpa [ratio,L,coherenceQuotient,hu,Pi.div_def] using h

/-- Exact almost-dephasing theorem (64) with its stated varying ε regime. -/
theorem almost_dephasing_limit (ε : ℝ→ℝ)
    (he : ∀ᶠ h in atTop,ε h∈Ioo (0:ℝ) 1)
    (hε : Tendsto (fun h=>h*ε h) atTop (𝓝 0)) :
    Tendsto (fun h=>LambdaCoefficient h (ε h)) atTop (𝓝 Lstar) ∧
      Tendsto (fun h=>1/h*(LambdaCoefficient h (ε h)/resetCoefficient h)) atTop (𝓝 Lstar) := by
  have hε0:=epsilon_tendsto_zero ε hε
  have hs:=tanh_tendsto_one
  obtain ⟨w,hw,hwL,hmax⟩:=Lstar_attained
  have hu : w.1≠0 := by
    intro h
    have hl0 : L w=0 := by simp [L,coherenceQuotient,h]
    rw [hwL] at hl0
    exact Lstar_pos.ne' hl0
  have hp := cohDef_pos w hw hu
  have hpoint := point_ratio_limit ε hε w hw hu
  rw [hwL] at hpoint
  have hprodPos : ∀ᶠ h in atTop,0<production h (ε h) w := by
    filter_upwards [eventually_gt_atTop (0:ℝ),he] with h hh he'
    rw [production_split]
    have hpop:=popDef_lower h (ε h) w.2 hh ⟨he'.1.le,he'.2.le⟩ (z_mem w hw)
    have he0 := he'.1.le
    have hp0 : 0≤popDef h (ε h) w.2 := (by positivity : 0≤ε h*(Real.tanh h-w.2)^2/2).trans hpop
    exact add_pos_of_pos_of_nonneg hp hp0
  have hlim : Tendsto (fun h=>LambdaCoefficient h (ε h)) atTop (𝓝 Lstar) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      have hpt:=hpoint.eventually_const_lt hb
      filter_upwards [hpt,eventually_gt_atTop (0:ℝ),he,hprodPos] with h ht hh hε' hpos
      have hL : ratio h (ε h) w≤LambdaCoefficient h (ε h) := by
        unfold LambdaCoefficient
        exact le_csSup (Lambda_bdd _ _ hh ⟨hε'.1.le,hε'.2.le⟩) (Or.inr ⟨w,hw,hpos,rfl⟩)
      exact ht.trans_le hL
    · intro b hb
      let η := (b-Lstar)/4
      have hη : 0<η := by dsimp [η]; positivity
      obtain ⟨δ,hδ,huniform⟩ := Q_uniform_at_one η hη
      have hnear := hs.eventually_const_lt (show 1-δ<1 by linarith)
      have hεnear := hε0.eventually_lt_const hη
      filter_upwards [eventually_gt_atTop (0:ℝ),he,hnear,hεnear] with h hh he' hnh hε'
      have hbnd : LambdaCoefficient h (ε h)≤Lstar+2*η := by
        unfold LambdaCoefficient
        apply csSup_le ⟨0,mem_insert _ _⟩
        intro v hv
        rcases hv with hv0|⟨q,hq,hProd,rfl⟩
        · rw [hv0]; linarith [Lstar_pos]
        · have hQ := huniform (Real.tanh h) ⟨(tanh_mem h hh).1.le,(Real.tanh_lt_one h).le⟩ hnh q hq
          have ht := ratio_upper_coherence h (ε h) hh ⟨he'.1.le,he'.2.le⟩ q hq hProd
          have hq' := (abs_lt.mp hQ).2
          linarith [hmax q hq]
      exact hbnd.trans_lt (by dsimp [η]; linarith)
  refine ⟨hlim,?_⟩
  have h2 : (fun h:ℝ=>1/h*(LambdaCoefficient h (ε h)/resetCoefficient h))
      =ᶠ[atTop] (fun h=>LambdaCoefficient h (ε h)/Real.tanh h) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
    rw [reset_coefficient h hh]
    field_simp [hh.ne',(tanh_mem h hh).1.ne'] <;> ring
  have h := hlim.div hs (by norm_num : (1:ℝ)≠0)
  simpa using h.congr' h2.symm

def H2 (p : ℝ) : ℝ := -p*Real.log p-(1-p)*Real.log (1-p)

theorem Lstar_explicit_witness : (27-2*Real.sqrt 26)/(338*H2 (1/26))≤Lstar := by
  let w : ℝ×ℝ := (5/13,12/13)
  have hw : w∈halfDisk := by norm_num [w,halfDisk]
  have hu : w.1≠0 := by norm_num [w]
  have hp := cohDef_pos w hw hu
  have hr : radius w=1 := by norm_num [w,radius]
  have hcoh : cohDef w=H2 (1/26) := by
    rw [cohDef,hr,φ_one]
    unfold H2 φ
    norm_num [w]
    have h1 : Real.log (25/13:ℝ)=Real.log 2+Real.log (25/26) := by
      rw [← Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (25/26:ℝ)≠0)]; norm_num
    have h2 : Real.log (1/13:ℝ)=Real.log 2+Real.log (1/26) := by
      rw [← Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (1/26:ℝ)≠0)]; norm_num
    rw [h1,h2]
    ring
  have hR : refDistance 1 w=Real.sqrt 26/13 := by
    unfold refDistance
    dsimp [w]
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    calc
      _ = (26:ℝ)/169 := by norm_num
      _ = _ := by
        calc
          _ = (Real.sqrt 26)^2/169 := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤26)]
          _ = _ := by ring
  have hL : L w=(27-2*Real.sqrt 26)/(338*H2 (1/26)) := by
    rw [L,coherenceQuotient,if_neg hu,cohLoss,hR,hcoh]
    dsimp [w]
    norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1-12/13)]
    have hHp : H2 (1/26)≠0 := by rw [←hcoh]; exact hp.ne'
    field_simp [hHp]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤26)]
  obtain ⟨v,hv,hvL,hmax⟩:=Lstar_attained
  rw [←hL]
  exact hmax w hw

end TraceEntropy.Bloch


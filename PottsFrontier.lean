module
public import TraceNormV2ExplicitProofAux
public import PottsBinary
@[expose] public section

open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary TraceEntropy.Binary.Experiment

noncomputable section
namespace TraceEntropy.Potts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Completely forgetful binary experiment, realizing the actual input KL. -/
def reset : Experiment Unit where
  p0 := fun _=>1
  p1 := fun _=>1
  p0_nonneg := fun _=>by norm_num
  p1_nonneg := fun _=>by norm_num
  sum_p0 := by simp
  sum_p1 := by simp
  support := fun _=>by norm_num

theorem reset_G (a t : ℝ) : reset.G a (a+t)=Mixture.g a t := by
  rw [Experiment.G_eq_actual]
  simp [Mixture.g, Experiment.outputKL, Experiment.ν, reset, rel]

theorem reset_G2 (x : ℝ) : reset.G2 x=h x := by
  rw [Experiment.G2_eq_F2]
  simp [Experiment.F2,Experiment.δ,reset]

def baseNorm (a t : ℝ) : ℝ := ∫ r in (0:ℝ)..1,(1-r)*h (a+r*t)

theorem baseNorm_eq (a t : ℝ) : baseNorm a t=reset.R a t := by
  simp [baseNorm,Experiment.R,reset_G2]

theorem baseNorm_zero (a : ℝ) : baseNorm a 0=h a/2 := by
  rw [baseNorm_eq,reset.R_zero,reset_G2]

theorem baseNorm_mul (a t : ℝ) (ha : a∈Set.Ioo (0:ℝ) 1) (ht : t∈Experiment.domain a) :
    t^2*baseNorm a t=Mixture.g a t := by
  rw [baseNorm_eq,reset.R_mul_eq_G a t ha.1 ha.2 ht,reset_G]

theorem scaled_domain (a t ρ : ℝ) (ha : a∈Set.Ioo (0:ℝ) 1) (ht : t∈Experiment.domain a)
    (hρ : ρ∈Set.Icc (0:ℝ) 1) : ρ*t∈Experiment.domain a := by
  have hp := Experiment.seg a t ρ ha.1 ha.2 ht hρ
  exact ⟨by linarith [hp.1],by linarith [hp.2]⟩

theorem h_segment_cont (a t : ℝ) (ha : a∈Set.Ioo (0:ℝ) 1) (ht : t∈Experiment.domain a) :
    ContinuousOn (fun r=>h (a+r*t)) (Set.Icc (0:ℝ) 1) := by
  have hc := reset.G2_cont_seg a t ha.1 ha.2 ht
  simpa [reset_G2,uIcc_of_le (by norm_num:(0:ℝ)≤1)] using hc

def cutWeight (ρ r : ℝ) : ℝ := 1-max ρ r

theorem cutWeight_cont (ρ : ℝ) : Continuous (cutWeight ρ) := by
  unfold cutWeight
  exact continuous_const.sub (continuous_const.max continuous_id)

theorem cutWeight_nonneg (ρ r : ℝ) (hρ : ρ≤1) (hr : r≤1) : 0≤cutWeight ρ r :=
  sub_nonneg.mpr (max_le hρ hr)

theorem cutWeight_pos (ρ r : ℝ) (hρ : ρ<1) (hr : r<1) : 0<cutWeight ρ r :=
  sub_pos.mpr (max_lt hρ hr)

/-- Exact change of variables producing the triangular, truncated weight. -/
theorem cut_kernel (a t ρ : ℝ) (ha : a∈Set.Ioo (0:ℝ) 1) (ht : t∈Experiment.domain a)
    (hρ : ρ∈Set.Icc (0:ℝ) 1) :
    baseNorm a t-ρ^2*baseNorm a (ρ*t)=∫ r in (0:ℝ)..1,cutWeight ρ r*h (a+r*t) := by
  let H : ℝ→ℝ := fun r=>h (a+r*t)
  have hc : ContinuousOn H (Set.Icc (0:ℝ) 1) := h_segment_cont a t ha ht
  have hsubL : Set.Icc (0:ℝ) ρ ⊆ Set.Icc 0 1 := fun r hr=>⟨hr.1,hr.2.trans hρ.2⟩
  have hsubR : Set.Icc ρ (1:ℝ) ⊆ Set.Icc 0 1 := fun r hr=>⟨hρ.1.trans hr.1,hr.2⟩
  have hC1 : ContinuousOn (fun r=> (1-r)*H r) (Set.Icc (0:ℝ) 1) :=
    (continuous_const.sub continuous_id).continuousOn.mul hc
  have hC2 : ContinuousOn (fun r=> (ρ-r)*H r) (Set.Icc (0:ℝ) ρ) :=
    (continuous_const.sub continuous_id).continuousOn.mul (hc.mono hsubL)
  have hC3 : ContinuousOn (fun r=>cutWeight ρ r*H r) (Set.Icc (0:ℝ) 1) :=
    (cutWeight_cont ρ).continuousOn.mul hc
  have he : ρ^2*baseNorm a (ρ*t)=∫ r in (0:ℝ)..ρ,(ρ-r)*H r := by
    have hs := intervalIntegral.smul_integral_comp_mul_left
      (a:=(0:ℝ)) (b:=(1:ℝ)) (fun r=>(ρ-r)*H r) ρ
    simp only [mul_zero,mul_one,smul_eq_mul] at hs
    rw [← hs,baseNorm,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp [H]
    ring_nf
  rw [he]
  change (∫ r in (0:ℝ)..1,(1-r)*H r) - (∫ r in (0:ℝ)..ρ,(ρ-r)*H r) =
    ∫ r in (0:ℝ)..1,cutWeight ρ r*H r
  have hA := (hC1.mono hsubL).intervalIntegrable_of_Icc (μ := volume) hρ.1
  have hB := (hC1.mono hsubR).intervalIntegrable_of_Icc (μ := volume) hρ.2
  have hC := hC2.intervalIntegrable_of_Icc (μ := volume) hρ.1
  have hD := (hC3.mono hsubL).intervalIntegrable_of_Icc (μ := volume) hρ.1
  have hE := (hC3.mono hsubR).intervalIntegrable_of_Icc (μ := volume) hρ.2
  rw [← intervalIntegral.integral_add_adjacent_intervals hA hB,
      ← intervalIntegral.integral_add_adjacent_intervals hD hE]
  have hL : (∫ r in (0:ℝ)..ρ,(1-r)*H r) - (∫ r in (0:ℝ)..ρ,(ρ-r)*H r)=
      ∫ r in (0:ℝ)..ρ,cutWeight ρ r*H r := by
    rw [← intervalIntegral.integral_sub hA hC]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hρ.1] at hr
    change (1-r)*H r-(ρ-r)*H r = (1-max ρ r)*H r
    rw [max_eq_left hr.2]
    ring
  have hR : (∫ r in ρ..(1:ℝ),(1-r)*H r)=∫ r in ρ..(1:ℝ),cutWeight ρ r*H r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hρ.2] at hr
    change (1-r)*H r = (1-max ρ r)*H r
    rw [max_eq_right hr.1]
  linarith

namespace Mixture
variable (M : Mixture ι)
def W (r : ℝ) : ℝ := ∑ j,M.w j*cutWeight (M.ρ j) r

theorem W_cont : Continuous M.W :=
  continuous_finsetSum _ fun j _=>continuous_const.mul (cutWeight_cont (M.ρ j))

theorem W_nonneg (r : ℝ) (hr : r≤1) : 0≤M.W r :=
  Finset.sum_nonneg fun j _=>mul_nonneg (M.w_pos j).le (cutWeight_nonneg _ _ (M.ρ_le j) hr)

theorem W_pos (r : ℝ) (hr : r<1) : 0<M.W r := by
  obtain ⟨j,hj⟩ := M.nonident
  apply Finset.sum_pos'
  · intro i hi
    exact mul_nonneg (M.w_pos i).le (cutWeight_nonneg _ _ (M.ρ_le i) hr.le)
  · exact ⟨j,mem_univ _,mul_pos (M.w_pos j) (cutWeight_pos _ _ hj hr)⟩

theorem Q_norm_difference (a t : ℝ) (ha : a∈Set.Ioo (0:ℝ) 1)
    (ht : t∈Experiment.domain a) :
    M.Q a t=baseNorm a t-∑ j,M.w j*M.ρ j^2*baseNorm a (M.ρ j*t) := by
  by_cases h0 : t=0
  · subst t
    unfold Q moment
    simp only [if_true,mul_zero,baseNorm_zero,← Finset.sum_mul]
    ring
  · unfold Q
    rw [if_neg h0]
    apply (div_eq_iff (pow_ne_zero _ h0)).2
    unfold G
    rw [← baseNorm_mul a t ha ht]
    have hG : ∀ j,g a (M.ρ j*t)=(M.ρ j*t)^2*baseNorm a (M.ρ j*t) := by
      intro j
      exact (baseNorm_mul a _ ha (scaled_domain a t _ ha ht ⟨M.ρ_nonneg j,M.ρ_le j⟩)).symm
    simp_rw [hG,mul_pow]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j hj; ring

/-- Exact positive-weight representation (paper equation 42), throughout the interior. -/
theorem Q_repr (a t : ℝ) (ha : a∈Set.Ioo (0:ℝ) 1) (ht : t∈Experiment.domain a) :
    M.Q a t=∫ r in (0:ℝ)..1,M.W r*h (a+r*t) := by
  rw [M.Q_norm_difference a t ha ht]
  have hrw : baseNorm a t - ∑ j,M.w j*M.ρ j^2*baseNorm a (M.ρ j*t)
       = ∑ j,M.w j*(baseNorm a t-M.ρ j^2*baseNorm a (M.ρ j*t)) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,M.w_sum,one_mul,mul_assoc]
  rw [hrw]
  simp_rw [cut_kernel a t _ ha ht ⟨M.ρ_nonneg _,M.ρ_le _⟩,← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro r hr; simp [W,Finset.sum_mul,mul_assoc]
  · intro j hj
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (0:ℝ)≤1)
    exact continuousOn_const.mul ((cutWeight_cont _).continuousOn.mul (h_segment_cont a t ha ht))

theorem W_integral : (∫ r in (0:ℝ)..1,M.W r)=(1-M.moment 2)/2 := by
  have ha : (1/2:ℝ)∈Set.Ioo 0 1 := by norm_num
  have ht : (0:ℝ)∈Experiment.domain (1/2) := by norm_num [Experiment.domain]
  have he := M.Q_repr (1/2) 0 ha ht
  simp only [Q, if_true, mul_zero, add_zero] at he
  have hh : h (1/2)=4 := by norm_num [h]
  rw [hh,intervalIntegral.integral_mul_const] at he
  linarith

theorem h_eq (x : ℝ) (hx : x∈Set.Ioo (0:ℝ) 1) : h x=1/(1/4-(x-1/2)^2) := by
  have hne : 1/4-(x-1/2)^2≠0 := by
    have he : 1/4-(x-1/2)^2=x*(1-x) := by ring
    rw [he]
    exact mul_ne_zero hx.1.ne' (sub_pos.mpr hx.2).ne'
  rw [show 1/4-(x-1/2)^2=x*(1-x) by ring]
  unfold h
  field_simp [hx.1.ne',(sub_pos.mpr hx.2).ne'] <;> ring

theorem central_comparison (a₁ a₂ t : ℝ) (h1 : 0<a₁) (h12 : a₁<a₂)
    (h2 : a₂≤1/2) (ht : t∈Set.Ico (0:ℝ) (1-a₁)) :
    M.Q a₂ (((1/2-a₂)/(1/2-a₁))*t)<M.Q a₁ t := by
  let κ := (1/2-a₂)/(1/2-a₁)
  have hk0 : 0≤κ := by dsimp [κ]; exact div_nonneg (by linarith) (by linarith)
  have hk1 : κ<1 := by dsimp [κ]; apply (div_lt_one (by linarith)).2; linarith
  have ha1 : a₁∈Set.Ioo (0:ℝ) 1 := ⟨h1,by linarith⟩
  have ha2 : a₂∈Set.Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have ht1 : t∈Experiment.domain a₁ := ⟨by linarith [ht.1],ht.2⟩
  have hkrel : a₂-1/2=κ*(a₁-1/2) := by
    have hd : 1/2-a₁≠0 := by linarith
    have hk : κ*(1/2-a₁)=1/2-a₂ := div_mul_cancel₀ _ hd
    linarith
  have ht2 : κ*t∈Experiment.domain a₂ := by
    constructor
    · nlinarith [mul_nonneg hk0 ht.1]
    · have hb : κ/2<1/2 := by linarith
      have hm := mul_le_mul_of_nonneg_left ht.2.le hk0
      have he' : κ*(1-a₁)=κ/2-(a₂-1/2) := by linarith [hkrel]
      linarith
  rw [M.Q_repr a₂ (κ*t) ha2 ht2,M.Q_repr a₁ t ha1 ht1]
  have hc1 := M.W_cont.continuousOn.mul (h_segment_cont a₁ t ha1 ht1)
  have hc2 := M.W_cont.continuousOn.mul (h_segment_cont a₂ (κ*t) ha2 ht2)
  have he : ∀ r : ℝ, a₂+r*(κ*t)-1/2=κ*(a₁+r*t-1/2) := by intro r; nlinarith
  have hle : ∀ r∈Set.Icc (0:ℝ) 1,h (a₂+r*(κ*t))≤h (a₁+r*t) := by
    intro r hr
    have hp1 := Experiment.seg a₁ t r ha1.1 ha1.2 ht1 hr
    have hp2 := Experiment.seg a₂ (κ*t) r ha2.1 ha2.2 ht2 hr
    rw [h_eq _ hp2,h_eq _ hp1,he]
    have hn : 0<1/4-(a₁+r*t-1/2)^2 := by nlinarith [mul_pos hp1.1 (sub_pos.mpr hp1.2)]
    have hn' : 0<1/4-(κ*(a₁+r*t-1/2))^2 := by rw [← he]; nlinarith [mul_pos hp2.1 (sub_pos.mpr hp2.2)]
    apply div_le_div_of_nonneg_left (by norm_num) hn
    nlinarith [mul_nonneg (sub_nonneg.mpr (show κ^2≤1 by nlinarith)) (sq_nonneg (a₁+r*t-1/2))]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num) hc2 hc1
  · intro r hr
    have hr' : r∈Set.Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
    exact mul_le_mul_of_nonneg_left (hle r hr') (M.W_nonneg r hr.2)
  · refine ⟨0,by simp,?_⟩
    change M.W 0*h (a₂+0*(κ*t)) < M.W 0*h (a₁+0*t)
    simp only [zero_mul,add_zero]
    apply mul_lt_mul_of_pos_left _ (M.W_pos 0 (by norm_num))
    rw [h_eq _ ha2,h_eq _ ha1,hkrel]
    have hn : 0<1/4-(a₁-1/2)^2 := by nlinarith [mul_pos h1 (sub_pos.mpr ha1.2)]
    apply div_lt_div_of_pos_left (by norm_num) hn
    have hk : 0<1-κ^2 := by nlinarith
    nlinarith [mul_pos hk (sq_pos_of_ne_zero (show a₁-1/2≠0 by linarith))]

theorem moment_lower (a t : ℝ) (ha : a∈Set.Ioo (0:ℝ) 1)
    (ht : t∈Experiment.domain a) : 2*(1-M.moment 2)≤M.Q a t := by
  rw [M.Q_repr a t ha ht]
  have hc : ContinuousOn (fun r=>M.W r*h (a+r*t)) (Set.Icc (0:ℝ) 1) :=
    M.W_cont.continuousOn.mul (h_segment_cont a t ha ht)
  have hcc : ContinuousOn (fun r=>4*M.W r) (Set.Icc (0:ℝ) 1) :=
    continuousOn_const.mul M.W_cont.continuousOn
  have hh : (∫ r in (0:ℝ)..1,4*M.W r) ≤ ∫ r in (0:ℝ)..1,M.W r*h (a+r*t) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hcc.intervalIntegrable_of_Icc (by norm_num)) (hc.intervalIntegrable_of_Icc (by norm_num))
    intro r hr
    have hs := Experiment.seg a t r ha.1 ha.2 ht hr
    nlinarith [mul_le_mul_of_nonneg_left (Experiment.h_min _ hs.1 hs.2) (M.W_nonneg r hr.2)]
  rw [intervalIntegral.integral_const_mul,M.W_integral] at hh
  linarith

end Mixture
end TraceEntropy.Potts


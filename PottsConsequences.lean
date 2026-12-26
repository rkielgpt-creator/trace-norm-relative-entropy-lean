module
public import TraceNormV2ExplicitProofAux
public import PottsOptimizers
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary

noncomputable section
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cutWeight_first_moment (ρ : ℝ) (hρ : ρ∈Icc (0:ℝ) 1) :
    (∫ r in (0:ℝ)..1,r*cutWeight ρ r)=(1-ρ^3)/6 := by
  have hc : Continuous (fun r:ℝ=>r*cutWeight ρ r) :=
    continuous_id.mul (cutWeight_cont ρ)
  have hl : (∫ r in (0:ℝ)..ρ,r*cutWeight ρ r)=∫ r in (0:ℝ)..ρ,r*(1-ρ) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hρ.1] at hr
    change r*(1-max ρ r)=r*(1-ρ)
    rw [max_eq_left hr.2]
  have hr : (∫ r in ρ..(1:ℝ),r*cutWeight ρ r)=∫ r in ρ..(1:ℝ),r-r^2 := by
    apply intervalIntegral.integral_congr
    intro r hs
    rw [uIcc_of_le hρ.2] at hs
    change r*(1-max ρ r)=r-r^2
    rw [max_eq_right hs.1]
    ring
  have hI : IntervalIntegrable (fun r:ℝ=>r) volume ρ 1 := continuous_id.intervalIntegrable ρ 1
  have hP : IntervalIntegrable (fun r:ℝ=>r^2) volume ρ 1 := (continuous_pow 2).intervalIntegrable ρ 1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 ρ)
      (hc.intervalIntegrable ρ 1),hl,hr,
      intervalIntegral.integral_mul_const,integral_id,
      intervalIntegral.integral_sub hI hP,integral_id,integral_pow]
  ring

namespace Mixture
variable (M : Mixture ι)

theorem W_first_moment : (∫ r in (0:ℝ)..1,r*M.W r)=(1-M.moment 3)/6 := by
  unfold W moment
  simp_rw [Finset.mul_sum,show ∀ r j,r*(M.w j*cutWeight (M.ρ j) r)=
       M.w j*(r*cutWeight (M.ρ j) r) by intro r j; ring]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul,cutWeight_first_moment _
        ⟨M.ρ_nonneg _,M.ρ_le _⟩]
    calc
      _ = (∑ j,M.w j*(1-M.ρ j^3))/6 := by simp only [Finset.sum_div,mul_div]
      _ = _ := by simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,M.w_sum]
  · intro j hj
    exact (continuous_const.mul (continuous_id.mul (cutWeight_cont _))).intervalIntegrable 0 1

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- All minimizers of a fixed positive decrement are actual two-level laws on a winning chamber. -/
theorem frontier_all_minimizers (p : α→ℝ) (hp : probLaw p) (t : ℝ) (ht : 0<t)
    (hd : M.decrement p=2*M.β*t)
    (hmin : ∀ q : α→ℝ,probLaw q→M.decrement q=2*M.β*t→M.entropy p≤M.entropy q) :
    ∃ A : Finset α, eligible A t ∧ p=chamberLaw A t ∧
      ∀ B : Finset α, eligible B t→M.G (fraction A) t≤M.G (fraction B) t := by
  have hn : ∃ i,p i≠uniform α := by
    by_contra h
    push_neg at h
    have h0 : M.decrement p=0 := by rw [M.decrement_formula]; simp [h]
    rw [h0] at hd
    exact (ne_of_gt (mul_pos (mul_pos (by norm_num) M.β_pos) ht)) hd.symm
  let A:=hahn p
  have hA : A.Nonempty := hahn_nonempty p hp hn
  have hc : Aᶜ.Nonempty := hahn_compl_nonempty p hp
  have ha := frac_mem A hA hc
  have hmass : mass A p=fraction A+t := by
    rw [M.decrement_formula,abs_mass_hahn p hp] at hd
    change M.β*(2*(mass A p-fraction A))=2*M.β*t at hd
    have HH : (2*M.β)*(mass A p-fraction A-t)=0 := by linear_combination hd
    have he := (mul_eq_zero.mp HH).resolve_left (mul_ne_zero (by norm_num) M.β_pos.ne')
    linarith
  have ht' : t≤1-fraction A := by linarith [mass_le_one A p hp,hmass]
  have hval := M.chamber_entropy_value A hA hc t
  have hch := M.chamber_entropy_min A hA hc p hp t hmass
  have hpr := chamberLaw_prob A hA hc t ⟨ht.le,ht'⟩
  have hdec := M.chamber_decrement A hA hc t ⟨ht,ht'⟩
  have heq := le_antisymm hch.1 (hmin _ hpr hdec)
  have hpA := hch.2.mp heq
  have ha' : fraction A≤1/2 := by
    by_contra hgt
    have hb : fraction Aᶜ∈Ioo (0:ℝ) (1/2) := by
      rw [frac_compl]; exact ⟨by linarith [ha.2],by linarith [lt_of_not_ge hgt]⟩
    have hts : t≤1-fraction Aᶜ := by rw [frac_compl]; linarith [ht',lt_of_not_ge hgt]
    have hd' := M.complement_strict (fraction Aᶜ) t hb ⟨ht,by rw [frac_compl]; exact ht'⟩
    rw [frac_compl,show 1-(1-fraction A)=fraction A by ring] at hd'
    have hbmin := hmin (chamberLaw Aᶜ t) (chamberLaw_prob Aᶜ hc (by simpa using hA) t ⟨ht.le,hts⟩)
      (M.chamber_decrement Aᶜ hc (by simpa using hA) t ⟨ht,hts⟩)
    rw [M.chamber_entropy_value Aᶜ hc (by simpa using hA) t,frac_compl,←heq,hval] at hbmin
    linarith
  refine ⟨A,⟨hA,hc,ha',ht'⟩,hpA,?_⟩
  intro B hB
  have hBmin := hmin (chamberLaw B t) (chamberLaw_prob B hB.1 hB.2.1 t ⟨ht.le,hB.2.2.2⟩)
    (M.chamber_decrement B hB.1 hB.2.1 t ⟨ht,hB.2.2.2⟩)
  rwa [M.chamber_entropy_value B hB.1 hB.2.1 t,←heq,hval] at hBmin

theorem feasible_t_exists (hn : 2≤Fintype.card α) (t : ℝ) (ht : t≤1-uniform α) :
    ∃ A : Finset α,eligible A t := by
  let i : α := Classical.choice inferInstance
  let A : Finset α:={i}
  have hA : A.Nonempty := ⟨i,by simp [A]⟩
  have hc : Aᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; simp [A]; omega)
  have he : fraction A=uniform α := by simp [fraction,cardR,A]
  have hh : uniform α≤1/2 := by
    unfold uniform
    apply (div_le_iff₀ (show 0<(Fintype.card α:ℝ) by positivity)).2
    have hn' : (2:ℝ)≤Fintype.card α := by exact_mod_cast hn
    linarith
  exact ⟨A,⟨hA,hc,by rwa [he],by rwa [he]⟩⟩

theorem feasible_decrement_range (p : α→ℝ) (hp : probLaw p) :
    0≤M.decrement p ∧ M.decrement p≤2*M.β*(1-uniform α) := by
  have h0 : 0≤M.decrement p := by
    rw [M.decrement_formula]
    exact mul_nonneg M.β_pos.le (Finset.sum_nonneg fun i _=>abs_nonneg _)
  refine ⟨h0,?_⟩
  by_cases h : ∃ i,p i≠uniform α
  · let A := hahn p
    have hA : A.Nonempty := hahn_nonempty p hp h
    have hf : uniform α≤fraction A := by
      unfold fraction cardR
      have hc : (1:ℝ)≤A.card := by exact_mod_cast hA.card_pos
      simpa using mul_le_mul_of_nonneg_right hc (uniform_pos (α:=α)).le
    rw [M.decrement_formula,abs_mass_hahn p hp]
    have hh := mass_le_one A p hp
    have he : mass A p-fraction A≤1-uniform α := by linarith
    calc
      _ = 2*M.β*(mass A p-fraction A) := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) M.β_pos.le)
  · push_neg at h
    have hD0 : M.decrement p=0 := by rw [M.decrement_formula]; simp [h]
    rw [hD0]
    have hc : (1:ℝ)≤Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty α)
    have hh : uniform α≤1 := by
      unfold uniform
      exact (div_le_iff₀ (show 0<(Fintype.card α:ℝ) by positivity)).2 (by simpa using hc)
    exact mul_nonneg (mul_nonneg (by norm_num) M.β_pos.le) (sub_nonneg.mpr hh)

end Mixture

/-- Ordinary ternary Potts at retention one half. -/
def halfMixture : Mixture Unit where
  w:=fun _=>1
  ρ:=fun _=>1/2
  w_pos:=fun _=>by norm_num
  w_sum:=by simp
  ρ_nonneg:=fun _=>by norm_num
  ρ_le:=fun _=>by norm_num
  nonident:=⟨(),by norm_num⟩

theorem ternary_deficit : halfMixture.G (1/3) (1/3) =
    (1/3)*Real.log 2-(1/2)*Real.log (9/8) := by
  unfold Mixture.G Mixture.g Experiment.binaryKL rel
  simp [halfMixture]
  have h1 : Real.log (2/3)-Real.log (1/3)=Real.log 2 := by
    rw [← Real.log_div (by norm_num : (2/3:ℝ)≠0) (by norm_num : (1/3:ℝ)≠0)]
    norm_num
  have h2 : Real.log (1/3)-Real.log (2/3)= -Real.log 2 := by linarith
  have h3 : Real.log (1/2)-Real.log (1/3)=Real.log (3/2) := by
    rw [← Real.log_div (by norm_num : (1/2:ℝ)≠0) (by norm_num : (1/3:ℝ)≠0)]
    norm_num
  have h4 : Real.log (1/2)-Real.log (2/3)=Real.log (3/4) := by
    rw [← Real.log_div (by norm_num : (1/2:ℝ)≠0) (by norm_num : (2/3:ℝ)≠0)]
    norm_num
  have h5 : Real.log (3/2)+Real.log (3/4)=Real.log (9/8) := by
    rw [← Real.log_mul (by norm_num : (3/2:ℝ)≠0) (by norm_num : (3/4:ℝ)≠0)]
    norm_num
  have hlog : Real.log (1/3:ℝ) = -Real.log 3 := by rw [one_div,Real.log_inv]
  norm_num [halfMixture] at *
  linarith [hlog]

theorem ternary_exact_witness :
    let D := (1/3)*Real.log 2-(1/2)*Real.log (9/8)
    (8/27:ℝ)<1/(18*D) ∧ 1/(18*D)≤halfMixture.coefficient (Fin 3) := by
  dsimp only
  let a : ℝ:=1/3
  let t : ℝ:=1/3
  have ha : a∈Ioo (0:ℝ) 1 := by norm_num [a]
  have ht : t∈Icc (-a) (1-a) := by norm_num [a,t]
  have hq := halfMixture.Q_pos a t ha ht
  have hd : 0<halfMixture.G a t := by
    rw [halfMixture.G_eq_Q _ _ (by norm_num [t])]
    exact mul_pos (by norm_num [t]) hq
  have hD : 0<(1/3)*Real.log 2-(1/2)*Real.log (9/8) := by
    rw [←ternary_deficit]
    exact hd
  have hlog2 : Real.log 2<7/10 := by linarith [Real.log_two_lt_d9]
  have hlog9 : 1/9≤Real.log (9/8) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<9/8)
    norm_num at h
    linarith
  constructor
  · apply (lt_div_iff₀ (show 0<18*((1/3)*Real.log 2-(1/2)*Real.log (9/8)) by positivity)).2
    linarith
  · let M:=halfMixture
    obtain ⟨z,hz,hcoef,hzero,hmin⟩:=M.central_coefficient (α:=Fin 3) (by simp)
    have hc : Mixture.central (Fin 3)=a := by norm_num [Mixture.central,a]
    have ht' : t∈Icc (0:ℝ) (1-Mixture.central (Fin 3)) := by rw [hc]; norm_num [a,t]
    have hQ := (hmin t ht').1
    have hβ : M.β=1/2 := by norm_num [M,halfMixture,Mixture.β,Mixture.moment]
    have hzlo : -Mixture.central (Fin 3)≤z := by rw [hc]; dsimp [a]; linarith [hz.1]
    have hQz : 0<M.Q (Mixture.central (Fin 3)) z := M.Q_pos _ _ (by rwa [hc]) ⟨hzlo,hz.2.le⟩
    have htest : 2*M.β^2/M.Q (Mixture.central (Fin 3)) t=
       1/(18*((1/3)*Real.log 2-(1/2)*Real.log (9/8))) := by
      rw [hc,hβ]
      dsimp [a,t]
      rw [Mixture.Q,if_neg (by norm_num : (1/3:ℝ)≠0),ternary_deficit]
      field_simp [hD.ne'] <;> ring
    rw [← htest,hcoef]
    exact div_le_div_of_nonneg_left (by positivity) hQz hQ

end TraceEntropy.Potts


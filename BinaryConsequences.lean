module
public import TraceNormV2ExplicitProofAux
public import BinaryOptimizer
public import Mathlib.Tactic.FinCases
@[expose] public section

open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral

noncomputable section
namespace TraceEntropy.Binary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Experiment
variable (K : Experiment ι)

theorem disjoint_support (hq : K.q=1) : ∀ i, K.p0 i=0 ∨ K.p1 i=0 := by
  intro i
  by_contra! hi
  have h0:=lt_of_le_of_ne (K.p0_nonneg i) (Ne.symm hi.1)
  have h1:=lt_of_le_of_ne (K.p1_nonneg i) (Ne.symm hi.2)
  have hlt : ∑ j, max (K.δ j) 0 < ∑ j, K.p1 j := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact max_le (by unfold δ; linarith [K.p0_nonneg j]) (K.p1_nonneg j)
    · exact ⟨i,mem_univ _,max_lt (by unfold δ; linarith) h1⟩
  rw [K.sum_posδ,K.sum_p1,hq] at hlt
  exact (lt_irrefl 1) hlt

theorem coefficient_disjoint (a : ℝ) (hq : K.q=1) : K.optimalCoefficient a=0 := by
  have hr : ∀ s, K.actualRatio a s=0 := by intro s; simp [actualRatio,K.disjoint_case a s hq]
  unfold optimalCoefficient
  by_cases he : (K.admissible a).Nonempty
  · have hi : K.actualRatio a '' K.admissible a={0} := by
      ext y
      constructor
      · rintro ⟨s,hs,rfl⟩; simp [hr]
      · intro hy
        have hy' : y=0 := by simpa using hy
        obtain ⟨s,hs⟩ := he
        exact ⟨s,hs,by rw [hr,hy']⟩
    rw [hi,csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty] at he
    rw [he,Set.image_empty,Real.sSup_empty]

theorem nonzero_optimizer_full (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω)
    (hXi : K.Xi a≠0) :
    ∃! z : ℝ, z∈domain a ∧ z≠0 ∧
      K.R1 a z=0 ∧ z*K.G1 a (a+z)=2*K.G a (a+z) ∧
      K.optimalCoefficient a=2*K.ω^2*z^2/K.G a (a+z) ∧
      4*K.ω^2/K.G2 a<K.optimalCoefficient a := by
  obtain ⟨z,hz,huniq⟩ := K.optimizer_exists_unique a ha hω
  have hn : z≠0 := fun h=>hXi ((K.optimizer_sign a z ha hω hz.1 hz.2).1.mp h)
  have h0 : (0:ℝ)∈domain a := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hRz : 0<K.R a z := by linarith [K.R_lower a z ha hz.1]
  have hR0 : 0<K.R a 0 := by linarith [K.R_lower a 0 ha h0]
  have hg : 0<K.G a (a+z) := by
    rw [← K.R_mul_eq_G a z ha.1 ha.2 hz.1]
    exact mul_pos (sq_pos_of_ne_zero hn) hRz
  have hcoef := K.coefficient_formula a z ha hω hz.1 hz.2
  have hcf : K.optimalCoefficient a=2*K.ω^2*z^2/K.G a (a+z) := by
    rw [hcoef,K.R_nonzero_eq a z ha.1 ha.2 hz.1 hn]
    field_simp [hg.ne',hn] <;> ring
  have hlt := K.optimizer_strict_min a z ha hω hz.1 hz.2 0 h0 (Ne.symm hn)
  have hc := div_lt_div_of_pos_left (show 0<2*K.ω^2 by positivity) hRz hlt
  have hctan : 2*K.ω^2/K.R a 0=4*K.ω^2/K.G2 a := by
    rw [K.R_zero]; ring
  rw [hctan,←hcoef] at hc
  refine ⟨z,⟨hz.1,hn,hz.2,K.optimizer_stationary a z ha hz.1 hz.2 hn,hcf,hc⟩,?_⟩
  intro y hy
  exact huniq y ⟨hy.1,hy.2.2.1⟩

/-- The binary channel's explicit squared score correlation. -/
def etaSquared (a : ℝ) : ℝ := a*(1-a)*∑ i,K.δ i^2/K.ν a i

theorem tangent_denominator_identity (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) :
    K.G2 a=(1-K.etaSquared a)/(a*(1-a)) := by
  rw [K.G2_eq_F2]
  unfold F2 h etaSquared
  field_simp [ha.1.ne',(sub_pos.mpr ha.2).ne'] <;> ring

theorem tangent_correlation (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) :
    4*K.ω^2/K.G2 a=4*K.ω^2*a*(1-a)/(1-K.etaSquared a) := by
  have h0 : (0:ℝ)∈domain a := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hJ : 0<K.G2 a := by
    have hh := K.R_lower a 0 ha h0
    rw [K.R_zero] at hh
    linarith
  rw [K.tangent_denominator_identity a ha]
  have he : 1-K.etaSquared a≠0 := by
    intro hz
    rw [K.tangent_denominator_identity a ha,hz,zero_div] at hJ
    exact (lt_irrefl 0) hJ
  field_simp [ha.1.ne',(sub_pos.mpr ha.2).ne',he] <;> ring

end Experiment

open Experiment

/-- Three-symbol sharpness example in equation (32). -/
def sharpExperiment (w : ℝ) (hw : w∈Ioo (0:ℝ) 1) : Experiment (Fin 3) where
  p0 := fun i=>if i=0 then w else if i=1 then 1-w else 0
  p1 := fun i=>if i=0 then w else if i=2 then 1-w else 0
  p0_nonneg := by intro i; fin_cases i <;> simp <;> linarith [hw.1,hw.2]
  p1_nonneg := by intro i; fin_cases i <;> simp <;> linarith [hw.1,hw.2]
  sum_p0 := by simp [Fin.sum_univ_succ] <;> ring
  sum_p1 := by simp [Fin.sum_univ_succ] <;> ring
  support := by intro i; fin_cases i <;> simp <;> linarith [hw.1,hw.2]

theorem rel_scale (w z c : ℝ) (hw : 0<w) (hc : 0<c) : rel (w*z) (w*c)=w*rel z c := by
  by_cases hz : z=0
  · simp [hz,rel]
  · unfold rel
    rw [Real.log_mul hw.ne' hz,Real.log_mul hw.ne' hc.ne']
    ring

theorem sharp_G (w a x : ℝ) (hw : w∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) 1) :
    (sharpExperiment w hw).G a x=w*Experiment.binaryKL a x := by
  rw [Experiment.G_eq_actual]
  unfold Experiment.outputKL Experiment.binaryKL
  have hν (i : Fin 3) (y : ℝ) : (sharpExperiment w hw).ν y i =
    if i=0 then w else if i=1 then (1-w)*(1-y) else (1-w)*y := by
    fin_cases i <;> simp [sharpExperiment,Experiment.ν] <;> ring
  simp_rw [hν]
  have hr1:=rel_scale (1-w) x a (sub_pos.mpr hw.2) ha.1
  have hr2:=rel_scale (1-w) (1-x) (1-a) (sub_pos.mpr hw.2) (sub_pos.mpr ha.2)
  have hwrel : rel w w=0 := by simp [rel]
  simp [Fin.sum_univ_succ,hr1,hr2,hwrel] <;> ring

theorem sharp_ω (w : ℝ) (hw : w∈Ioo (0:ℝ) 1) : (sharpExperiment w hw).ω=w := by
  unfold Experiment.ω Experiment.q Experiment.δ
  simp [sharpExperiment,Fin.sum_univ_succ,abs_of_nonneg (sub_nonneg.mpr hw.2.le),abs_of_nonpos]
  rw [abs_of_nonpos (by linarith [hw.2] : w-1≤0)]
  ring

theorem sharp_fourth (w x : ℝ) (hw : w∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) :
    (sharpExperiment w hw).G4 x=w*h₂ x := by
  rw [Experiment.G4_eq_F4]
  unfold Experiment.F4 h₂ Experiment.δ Experiment.ν
  simp [sharpExperiment,Fin.sum_univ_succ]
  field_simp [hw.1.ne',(sub_pos.mpr hw.2).ne',hx.1.ne',(sub_pos.mpr hx.2).ne'] <;> ring

end TraceEntropy.Binary


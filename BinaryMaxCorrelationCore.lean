module
public import TraceNormV2ExplicitProofAux
public import BinaryCore
public import Mathlib.Tactic
@[expose] public section

open scoped BigOperators
open Finset Set

noncomputable section
namespace TraceEntropy.Binary
variable {ι : Type*} [Fintype ι]
namespace Experiment
variable (K : Experiment ι)

/-- Actual input mean and variance under the Bernoulli(a) reference. -/
def inputMean (a f0 f1:ℝ):ℝ:=(1-a)*f0+a*f1

def inputVariance (a f0 f1:ℝ):ℝ:=
  (1-a)*(f0-inputMean a f0 f1)^2+a*(f1-inputMean a f0 f1)^2

/-- Actual output mean and variance under the marginal ν_a. -/
def outputMean (a:ℝ) (g:ι→ℝ):ℝ:=∑ i,K.ν a i*g i

def outputVariance (a:ℝ) (g:ι→ℝ):ℝ:=
  ∑ i,K.ν a i*(g i-K.outputMean a g)^2

/-- Covariance from the actual joint law (1-a)P0, aP1. The centered
input function is arbitrary at both binary input symbols, and the
centered output function is arbitrary on the whole finite alphabet. -/
def binaryCovariance (a f0 f1:ℝ) (g:ι→ℝ):ℝ:=
  ∑ i,((1-a)*K.p0 i*(f0-inputMean a f0 f1)+
      a*K.p1 i*(f1-inputMean a f0 f1))*(g i-K.outputMean a g)

def squaredCorrelation (a f0 f1:ℝ) (g:ι→ℝ):ℝ:=
  (K.binaryCovariance a f0 f1 g)^2/
    (inputVariance a f0 f1*K.outputVariance a g)

/-- Squared maximal correlation over every nonconstant input and
nonconstant output function, with zero for an empty admissible set.
Squaring permits either covariance sign without changing the maximum. -/
def squaredMaximalCorrelation (a:ℝ):ℝ:=
  sSup (insert 0 {v:ℝ|∃ f0 f1:ℝ,∃ g:ι→ℝ,
    0 < inputVariance a f0 f1∧0<K.outputVariance a g∧
    v=K.squaredCorrelation a f0 f1 g})

theorem input_variance_formula (a f0 f1:ℝ):
    inputVariance a f0 f1=a*(1-a)*(f1-f0)^2:=by
  unfold inputVariance inputMean
  ring

theorem covariance_formula (a f0 f1:ℝ) (g:ι→ℝ):
    K.binaryCovariance a f0 f1 g=
      a*(1-a)*(f1-f0)*(∑ i,K.δ i*(g i-K.outputMean a g)):=by
  unfold binaryCovariance inputMean δ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def outputScore (a:ℝ) (i:ι):ℝ:=K.δ i/K.ν a i

def scoreEnergy (a:ℝ):ℝ:=∑ i,(K.δ i)^2/K.ν a i

theorem score_energy_nonneg (a:ℝ) (ha:a∈Ioo (0:ℝ) 1):0≤K.scoreEnergy a:=by
  unfold scoreEnergy
  exact Finset.sum_nonneg fun i _=>div_nonneg (sq_nonneg _) (K.ν_pos a ha.1 ha.2 i).le

theorem score_mean_zero (a:ℝ) (ha:a∈Ioo (0:ℝ) 1):K.outputMean a (K.outputScore a)=0:=by
  unfold outputMean outputScore
  calc
    _=∑ i,K.δ i:=by
      apply Finset.sum_congr rfl
      intro i _
      field_simp [(K.ν_pos a ha.1 ha.2 i).ne']
    _=0:=K.sum_δ

theorem score_variance (a:ℝ) (ha:a∈Ioo (0:ℝ) 1):
    K.outputVariance a (K.outputScore a)=K.scoreEnergy a:=by
  unfold outputVariance
  rw [K.score_mean_zero a ha]
  simp only [sub_zero]
  unfold outputScore scoreEnergy
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(K.ν_pos a ha.1 ha.2 i).ne'] <;> ring

theorem score_covariance_sum (a:ℝ) (ha:a∈Ioo (0:ℝ) 1):
    (∑ i,K.δ i*(K.outputScore a i-K.outputMean a (K.outputScore a)))=K.scoreEnergy a:=by
  rw [K.score_mean_zero a ha]
  simp only [sub_zero]
  unfold outputScore scoreEnergy
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Weighted Cauchy-Schwarz on the actual output marginal. The proof
uses a sum of nonnegative squared residuals and permits arbitrary
centered real-valued output functions. -/
theorem weighted_score_bound (a:ℝ) (ha:a∈Ioo (0:ℝ) 1) (g:ι→ℝ)
    (hD:0<K.outputVariance a g):
    (∑ i,K.δ i*(g i-K.outputMean a g))^2≤K.scoreEnergy a*K.outputVariance a g:=by
  let B:ℝ:=∑ i,K.δ i*(g i-K.outputMean a g)
  let D:ℝ:=K.outputVariance a g
  let c:ℝ:=B/D
  have hv:0≤∑ i,K.ν a i*(K.outputScore a i-c*(g i-K.outputMean a g))^2:=
    Finset.sum_nonneg fun i _=>mul_nonneg (K.ν_pos a ha.1 ha.2 i).le (sq_nonneg _)
  have he (i:ι):
      K.ν a i*(K.outputScore a i-c*(g i-K.outputMean a g))^2=
      (K.δ i)^2/K.ν a i-2*c*(K.δ i*(g i-K.outputMean a g))+
        c^2*(K.ν a i*(g i-K.outputMean a g)^2):=by
    unfold outputScore
    field_simp [(K.ν_pos a ha.1 ha.2 i).ne'] <;> ring
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at hv
  change 0≤K.scoreEnergy a-2*c*B+c^2*D at hv
  have hD':0<D:=hD
  have hk: -2*c*B+c^2*D= -(B^2/D):=by
    dsimp [c]
    field_simp [hD'.ne'] <;> ring
  have hv' : 0≤K.scoreEnergy a+(-2*c*B+c^2*D):=by linarith
  rw [hk] at hv'
  have hh : B^2/D≤K.scoreEnergy a:=by linarith
  exact (div_le_iff₀ hD').mp hh

theorem squared_correlation_upper_energy (a f0 f1:ℝ) (ha:a∈Ioo (0:ℝ) 1)
    (g:ι→ℝ) (hf:0 < inputVariance a f0 f1) (hg:0<K.outputVariance a g):
    K.squaredCorrelation a f0 f1 g≤(a*(1-a)*K.scoreEnergy a):=by
  unfold squaredCorrelation
  apply (div_le_iff₀ (mul_pos hf hg)).2
  rw [K.covariance_formula,input_variance_formula]
  have hb:=K.weighted_score_bound a ha g hg
  let B:ℝ:=∑ i,K.δ i*(g i-K.outputMean a g)
  let k:ℝ:=a*(1-a)*(f1-f0)
  change (k*B)^2≤(a*(1-a)*K.scoreEnergy a)*(a*(1-a)*(f1-f0)^2*K.outputVariance a g)
  calc
    _=k^2*B^2:=by ring
    _≤k^2*(K.scoreEnergy a*K.outputVariance a g):=mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _=_:=by unfold k;ring

/-- The etaSquared expression in equation (33) is literally squared
maximal correlation for the actual finite-output binary experiment,
not an independent scalar or an assumed identification. The extremizer
uses input values 0,1 and the score δ_y/ν_a(y), except in the zero case
where the inserted zero already supplies the maximal value. -/
theorem actual_squared_maximal_correlation_energy (a:ℝ) (ha:a∈Ioo (0:ℝ) 1):
    K.squaredMaximalCorrelation a=(a*(1-a)*K.scoreEnergy a):=by
  let S:Set ℝ:=insert 0 {v:ℝ|∃ f0 f1:ℝ,∃ g:ι→ℝ,
    0 < inputVariance a f0 f1∧0<K.outputVariance a g∧
    v=K.squaredCorrelation a f0 f1 g}
  have hS:S.Nonempty:=⟨0,Or.inl rfl⟩
  have hE0:0≤a*(1-a)*K.scoreEnergy a:=
    mul_nonneg (mul_nonneg ha.1.le (sub_nonneg.mpr ha.2.le)) (K.score_energy_nonneg a ha)
  have hU:∀ v∈S,v≤(a*(1-a)*K.scoreEnergy a):=by
    rintro v (rfl|⟨f0,f1,g,hf,hg,rfl⟩)
    · exact hE0
    · exact K.squared_correlation_upper_energy a f0 f1 ha g hf hg
  have hB:BddAbove S:=⟨(a*(1-a)*K.scoreEnergy a),hU⟩
  change sSup S=(a*(1-a)*K.scoreEnergy a)
  apply le_antisymm (csSup_le hS hU)
  rcases eq_or_lt_of_le (K.score_energy_nonneg a ha) with hzero|hpos
  · have hE:a*(1-a)*K.scoreEnergy a=0:=by
      rw [←hzero,mul_zero]
    rw [hE]
    exact le_csSup hB (Or.inl rfl)
  · have hf:0 < inputVariance a 0 1:=by
      rw [input_variance_formula]
      have hp:0<a*(1-a):=mul_pos ha.1 (sub_pos.mpr ha.2)
      simpa using hp
    have hg:0<K.outputVariance a (K.outputScore a):=by
      rw [K.score_variance a ha]
      exact hpos
    have hr:K.squaredCorrelation a 0 1 (K.outputScore a)=(a*(1-a)*K.scoreEnergy a):=by
      unfold squaredCorrelation
      rw [K.covariance_formula,K.score_covariance_sum a ha,K.score_variance a ha,input_variance_formula]
      change (a*(1-a)*(1-0)*K.scoreEnergy a)^2/
        (a*(1-a)*(1-0)^2*K.scoreEnergy a)=a*(1-a)*K.scoreEnergy a
      field_simp [ha.1.ne',(sub_pos.mpr ha.2).ne',hpos.ne'] <;> ring
    exact le_csSup hB (Or.inr ⟨0,1,K.outputScore a,hf,hg,hr.symm⟩)

end Experiment
end TraceEntropy.Binary

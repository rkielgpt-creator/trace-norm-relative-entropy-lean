module
public import TraceNormV2ExplicitProofAux
public import PottsCore
@[expose] public section

open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary TraceEntropy.Binary.Experiment

noncomputable section
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Mixture
variable (M : Mixture ι)

def flagMass (a x : ℝ) (j : ι) : ℝ := (1-M.ρ j)*a+M.ρ j*x
def flagRow (a x : ℝ) (i : ι×Bool) : ℝ :=
  M.w i.1 * (if i.2 then M.flagMass a x i.1 else 1-M.flagMass a x i.1)

theorem flagMass_mem (a x : ℝ) (ha : a∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1) (j : ι) :
    M.flagMass a x j∈Icc (0:ℝ) 1 := by
  have hρ := M.ρ_nonneg j
  have hρ' := M.ρ_le j
  unfold flagMass
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hρ') ha.1) (mul_nonneg hρ hx.1)
  · nlinarith [mul_nonneg (sub_nonneg.mpr hρ') (sub_nonneg.mpr ha.2),
      mul_nonneg hρ (sub_nonneg.mpr hx.2)]

theorem flagRow_nonneg (a x : ℝ) (ha : a∈Icc (0:ℝ) 1) (hx : x∈Icc (0:ℝ) 1)
    (i : ι×Bool) : 0≤M.flagRow a x i := by
  have h := M.flagMass_mem a x ha hx i.1
  unfold flagRow
  split
  · exact mul_nonneg (M.w_pos i.1).le h.1
  · exact mul_nonneg (M.w_pos i.1).le (sub_nonneg.mpr h.2)

theorem flagRow_sum (a x : ℝ) : ∑ i, M.flagRow a x i=1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,flagRow,Bool.false_eq_true,ite_true,ite_false]
  calc
    _ = ∑ j, M.w j := by apply Finset.sum_congr rfl; intro j hj; ring
    _ = 1 := M.w_sum

/-- The actual binary experiment obtained by coarse-graining a flagged Potts branch. -/
def experiment (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) : Experiment (ι×Bool) where
  p0 := M.flagRow a 0
  p1 := M.flagRow a 1
  p0_nonneg := M.flagRow_nonneg a 0 ⟨ha.1.le,ha.2.le⟩ (by simp)
  p1_nonneg := M.flagRow_nonneg a 1 ⟨ha.1.le,ha.2.le⟩ (by simp)
  sum_p0 := M.flagRow_sum a 0
  sum_p1 := M.flagRow_sum a 1
  support := by
    intro i
    have hρ := M.ρ_nonneg i.1
    have hρ' := M.ρ_le i.1
    have hw := M.w_pos i.1
    unfold flagRow flagMass
    split
    · rw [← mul_add]
      apply mul_pos hw
      by_cases h : M.ρ i.1=0
      · simp [h,ha.1]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hρ') ha.1.le,
          lt_of_le_of_ne hρ (Ne.symm h)]
    · rw [← mul_add]
      apply mul_pos hw
      by_cases h : M.ρ i.1=0
      · simp [h,ha.2]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hρ') (sub_nonneg.mpr ha.2.le),
          lt_of_le_of_ne hρ (Ne.symm h)]

theorem ν_flag (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (x : ℝ) (i : ι×Bool) :
    (M.experiment a ha).ν x i=M.flagRow a x i := by
  by_cases hb:i.2=true <;> simp [Experiment.ν,experiment,flagRow,flagMass,hb] <;> ring

theorem δ_flag (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (j : ι) (b : Bool) :
    (M.experiment a ha).δ (j,b)=if b then M.w j*M.ρ j else -(M.w j*M.ρ j) := by
  unfold Experiment.δ experiment flagRow flagMass
  cases b <;> simp <;> ring

theorem ω_eq_β (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) :
    (M.experiment a ha).ω=M.β := by
  unfold Experiment.ω Experiment.q β moment
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool,M.δ_flag]
  simp only [Bool.false_eq_true,ite_true,ite_false,abs_neg,pow_one]
  simp_rw [abs_of_nonneg (mul_nonneg (M.w_pos _).le (M.ρ_nonneg _))]
  simp_rw [← two_mul,← Finset.mul_sum]
  ring

theorem rel_mul (w z c : ℝ) (hw : 0<w) (hc : 0<c) : rel (w*z) (w*c)=w*rel z c := by
  by_cases hz : z=0
  · simp [rel,hz]
  · unfold rel
    rw [Real.log_mul hw.ne' hz, Real.log_mul hw.ne' hc.ne']
    ring

theorem flagMass_ref (a : ℝ) (j : ι) : M.flagMass a a j=a := by unfold flagMass; ring

theorem G_flag (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (t : ℝ) :
    (M.experiment a ha).G a (a+t)=M.G a t := by
  rw [Experiment.G_eq_actual]
  unfold G g Experiment.outputKL
  simp_rw [M.ν_flag,Fintype.sum_prod_type,Fintype.sum_bool,flagRow]
  simp only [Bool.false_eq_true,ite_true,ite_false]
  simp_rw [M.flagMass_ref,rel_mul _ _ _ (M.w_pos _) ha.1,rel_mul _ _ _ (M.w_pos _) (sub_pos.mpr ha.2)]
  have he : ∀ j, M.flagMass a (a+t) j=a+M.ρ j*t := by
    intro j; unfold flagMass; ring
  simp_rw [he, Experiment.binaryKL, mul_add]

theorem J_flag (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) :
    (M.experiment a ha).G2 a=(1-M.moment 2)*h a := by
  rw [Experiment.G2_eq_F2]
  unfold Experiment.F2 moment
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool,M.δ_flag,M.ν_flag,flagRow,M.flagMass_ref]
  simp only [Bool.false_eq_true,ite_true,ite_false,neg_sq]
  have he : ∀ j, (M.w j*M.ρ j)^2/(M.w j*a)+(M.w j*M.ρ j)^2/(M.w j*(1-a))
    =M.w j*M.ρ j^2*h a := by
    intro j; unfold h
    field_simp [ha.1.ne', (sub_pos.mpr ha.2).ne', (M.w_pos j).ne'] <;> ring
  simp_rw [he,← Finset.sum_mul]
  ring

theorem Xi_flag (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) :
    (M.experiment a ha).Xi a=(1-M.moment 3)*(-1/a^2+1/(1-a)^2) := by
  unfold Experiment.Xi moment
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool,M.δ_flag,M.ν_flag,flagRow,M.flagMass_ref]
  simp only [Bool.false_eq_true,ite_true,ite_false]
  have he : ∀ j, (M.w j*M.ρ j)^3/(M.w j*a)^2+(-(M.w j*M.ρ j))^3/(M.w j*(1-a))^2
    = M.w j*M.ρ j^3*(1/a^2-1/(1-a)^2) := by
    intro j
    field_simp [ha.1.ne',(sub_pos.mpr ha.2).ne',(M.w_pos j).ne'] <;> ring
  simp_rw [he,← Finset.sum_mul]
  ring

def Q (a t : ℝ) : ℝ := if t=0 then (1-M.moment 2)*h a/2 else M.G a t/t^2

theorem Q_eq_Rclosed (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (t : ℝ) :
    M.Q a t=(M.experiment a ha).Rclosed a t := by
  unfold Q Experiment.Rclosed
  by_cases ht : t=0
  · simp [ht,M.J_flag a ha]
  · simp [ht,M.G_flag a ha]

theorem Q_cont (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) : Continuous (M.Q a) := by
  have he : M.Q a=(M.experiment a ha).Rclosed a := funext (M.Q_eq_Rclosed a ha)
  rw [he]
  exact (M.experiment a ha).Rclosed_continuous a ha

theorem skew_negative (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hal : a<1/2) :
    (M.experiment a ha).Xi a<0 := by
  rw [M.Xi_flag a ha]
  apply mul_neg_of_pos_of_neg (sub_pos.mpr (M.moment_lt_one 3 (by decide)))
  have hp : 0<1-a := sub_pos.mpr ha.2
  have hb : a^2<(1-a)^2 := by nlinarith
  have hh := div_lt_div_of_pos_left (by norm_num:0<(1:ℝ)) (sq_pos_of_pos ha.1) hb
  rw [neg_div]
  linarith [hh]

theorem skew_zero (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hal : a=1/2) :
    (M.experiment a ha).Xi a=0 := by
  rw [M.Xi_flag a ha,hal]
  norm_num

theorem branch_optimum (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hal : a≤1/2) :
    ∃ z∈Ico (0:ℝ) (1-a), (M.experiment a ha).R1 a z=0 ∧
      (∀ t∈Icc (0:ℝ) (1-a), M.Q a z≤M.Q a t ∧ (M.Q a z=M.Q a t ↔ t=z)) ∧
      (z=0 ↔ a=1/2) := by
  let K := M.experiment a ha
  have hω : 0<K.ω := by dsimp [K]; rw [M.ω_eq_β]; exact M.β_pos
  obtain ⟨z,hz,huniq⟩ := K.optimizer_exists_unique a ha hω
  have hsign := K.optimizer_sign a z ha hω hz.1 hz.2
  have hsign' : z=0 ↔ a=1/2 := by
    constructor
    · intro hz0
      by_contra hh
      have hl := lt_of_le_of_ne hal hh
      have hn := M.skew_negative a ha hl
      rw [← show K.Xi a=(M.experiment a ha).Xi a from rfl] at hn
      exact (ne_of_lt hn) (hsign.1.mp hz0)
    · intro he
      exact hsign.1.mpr (M.skew_zero a ha he)
  have hz0 : 0≤z := by
    rcases lt_or_eq_of_le hal with hl|he
    · exact le_of_lt (hsign.2.1.mpr (M.skew_negative a ha hl))
    · rw [hsign'.mpr he]
  refine ⟨z,⟨hz0,hz.1.2⟩,hz.2,?_,hsign'⟩
  intro t ht
  have htcl : t∈Icc (-a) (1-a) := ⟨by linarith [ha.1,ht.1],ht.2⟩
  have hg := K.Rclosed_optimizer_gap a z t ha hω hz.1 hz.2 htcl
  rw [← M.Q_eq_Rclosed a ha,← M.Q_eq_Rclosed a ha] at hg
  have hn : 0≤(4/3:ℝ)*K.ω*(t-z)^2 := by positivity
  refine ⟨by linarith,?_⟩
  constructor
  · intro he
    by_contra hne
    have hp : 0<(4/3:ℝ)*K.ω*(t-z)^2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith
  · intro he; rw [he]

end Mixture
end TraceEntropy.Potts


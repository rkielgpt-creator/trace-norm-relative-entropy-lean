module
public import TraceNormV2ExplicitProofAux
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Trace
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

open Matrix Finset Set
open scoped BigOperators ComplexConjugate ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

abbrev QMat (I : Type*) := Matrix I I ℂ

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The real trace used in the relative entropy and Hermitian trace duality. -/
def rt (A : QMat I) : ℝ := A.trace.re

@[simp] theorem rt_zero : rt (0 : QMat I) = 0 := by simp [rt]
@[simp] theorem rt_add (A B : QMat I) : rt (A+B)=rt A+rt B := by simp [rt]
@[simp] theorem rt_neg (A : QMat I) : rt (-A)= -rt A := by simp [rt]
@[simp] theorem rt_sub (A B : QMat I) : rt (A-B)=rt A-rt B := by simp [rt]
@[simp] theorem rt_smul (c : ℝ) (A : QMat I) : rt (c • A)=c*rt A := by
  simp [rt,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]

theorem rt_mul_comm (A B : QMat I) : rt (A*B)=rt (B*A) := by
  exact congrArg Complex.re (Matrix.trace_mul_comm A B)

/-- A density matrix is literally PSD and trace one, not a scalar surrogate. -/
structure Density (I : Type*) [Fintype I] where
  mat : QMat I
  psd : mat.PosSemidef
  trace_one : mat.trace = 1

namespace Density
variable (ρ : Density I)
@[simp] theorem rt_one : rt ρ.mat = 1 := by simp [rt,ρ.trace_one]

def Faithful : Prop := ρ.mat.PosDef
theorem matHermitianCertificate : ρ.mat.IsHermitian := ρ.psd.isHermitian
end Density

variable {A : QMat I} (h : A.IsHermitian)

/-- Use one spectral basis for complex spectral functions. Unlike the real
CFC, this accepts the complex powers needed for the analytic strip proof. -/
def sp (f : ℝ → ℂ) : QMat I :=
  let U : QMat I := h.eigenvectorUnitary
  U * diagonal (f ∘ h.eigenvalues) * Uᴴ

private theorem UstarU : (h.eigenvectorUnitary : QMat I)ᴴ * h.eigenvectorUnitary = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self h.eigenvectorUnitary

private theorem UUstar : (h.eigenvectorUnitary : QMat I) * (h.eigenvectorUnitary : QMat I)ᴴ = 1 := by
  simpa only [Unitary.coe_star,Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self h.eigenvectorUnitary

theorem sp_apply (f:ℝ→ℂ) (i j:I) : sp h f i j =
    ∑ k,(h.eigenvectorUnitary:QMat I) i k*f (h.eigenvalues k)*star ((h.eigenvectorUnitary:QMat I) j k) := by
  unfold sp
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Function.comp_apply]

theorem sp_congr (f g : ℝ → ℂ) (he : ∀ i, f (h.eigenvalues i)=g (h.eigenvalues i)) :
    sp h f = sp h g := by
  unfold sp
  rw [show f ∘ h.eigenvalues = g ∘ h.eigenvalues from funext he]

theorem sp_id : sp h (fun a => (a:ℂ)) = A := by
  conv_rhs => rw [h.spectral_theorem]
  simp [sp,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]

@[simp] theorem sp_zero : sp h (fun _=>0)=0 := by simp [sp,Function.comp_def]
@[simp] theorem sp_one : sp h (fun _=>1)=1 := by simp [sp,Function.comp_def,UUstar]

theorem sp_add (f g : ℝ → ℂ) : sp h (fun a=>f a+g a)=sp h f+sp h g := by
  have hd : diagonal ((fun a=>f a+g a) ∘ h.eigenvalues)=diagonal (f ∘ h.eigenvalues)+diagonal (g ∘ h.eigenvalues) :=
    (Matrix.diagonal_add (f ∘ h.eigenvalues) (g ∘ h.eigenvalues)).symm
  unfold sp
  dsimp only
  rw [hd,Matrix.mul_add,Matrix.add_mul]

theorem sp_sub (f g : ℝ → ℂ) : sp h (fun a=>f a-g a)=sp h f-sp h g := by
  have hd : diagonal ((fun a=>f a-g a) ∘ h.eigenvalues)=diagonal (f ∘ h.eigenvalues)-diagonal (g ∘ h.eigenvalues) :=
    (Matrix.diagonal_sub (f ∘ h.eigenvalues) (g ∘ h.eigenvalues)).symm
  unfold sp
  dsimp only
  rw [hd,Matrix.mul_sub,Matrix.sub_mul]

theorem sp_mul (f g : ℝ → ℂ) : sp h f * sp h g = sp h (fun a=>f a*g a) := by
  unfold sp
  let U : QMat I := h.eigenvectorUnitary
  have hu : Uᴴ*U = 1 := UstarU h
  calc
    (U * diagonal (f ∘ h.eigenvalues) * Uᴴ) * (U * diagonal (g ∘ h.eigenvalues) * Uᴴ)
        = U * diagonal (f ∘ h.eigenvalues) * (Uᴴ*U) * diagonal (g ∘ h.eigenvalues) * Uᴴ := by noncomm_ring
    _ = U * diagonal ((fun a=>f a*g a) ∘ h.eigenvalues) * Uᴴ := by
      rw [hu,mul_one,Matrix.mul_assoc U,Matrix.diagonal_mul_diagonal] <;> rfl

theorem sp_star (f : ℝ → ℂ) : (sp h f)ᴴ = sp h (fun a=>star (f a)) := by
  simp [sp,Matrix.conjTranspose_mul,Matrix.diagonal_conjTranspose,Function.comp_def,Matrix.mul_assoc] <;> rfl

theorem sp_trace (f : ℝ → ℂ) : (sp h f).trace = ∑ i,f (h.eigenvalues i) := by
  unfold sp
  rw [Matrix.trace_mul_cycle,UstarU,one_mul,Matrix.trace_diagonal] <;> rfl

theorem sp_real_trace (f : ℝ → ℝ) : rt (sp h fun a=>(f a:ℂ)) = ∑ i,f (h.eigenvalues i) := by
  simp [rt,sp_trace,Complex.re_sum]

theorem sp_real_hermitian (f : ℝ → ℝ) : (sp h fun a=>(f a:ℂ)).IsHermitian := by
  change (sp h fun a=>(f a:ℂ))ᴴ = sp h fun a=>(f a:ℂ)
  rw [sp_star]
  apply sp_congr
  intro i; simp

theorem sp_real_psd (f : ℝ → ℝ) (hf : ∀ i,0≤f (h.eigenvalues i)) :
    (sp h fun a=>(f a:ℂ)).PosSemidef := by
  unfold sp
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  exact RCLike.ofReal_nonneg.mpr (hf i)

theorem sp_real_eq_cfc (f : ℝ→ℝ) : sp h (fun a=>(f a:ℂ)) = cfc f A := by
  rw [h.cfc_eq f,Matrix.IsHermitian.cfc]
  simp [sp,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def]

/-- Standard matrix logarithm of a faithful state. The same spectral formula
is totalized at zero, but all log reference matrices in entropy are faithful. -/
def matLog := sp h (fun a=>(Real.log a:ℂ))

def entropyTrace (A : QMat I) (ha : A.IsHermitian) : ℝ := rt (sp ha fun a=>((a*Real.log a:ℝ):ℂ))

def relativeEntropy (ρ τ : Density I) : ℝ :=
  entropyTrace ρ.mat ρ.matHermitianCertificate - rt (ρ.mat * matLog τ.matHermitianCertificate)

theorem entropyTrace_eq_sum (A : QMat I) (ha : A.IsHermitian) :
    entropyTrace A ha = ∑ i,ha.eigenvalues i*Real.log (ha.eigenvalues i) := by
  exact sp_real_trace ha (fun a=>a*Real.log a)

theorem entropyTrace_eq_log (A : QMat I) (ha : A.IsHermitian) :
    entropyTrace A ha = rt (A * matLog ha) := by
  unfold entropyTrace matLog
  calc
    rt (sp ha fun a=>((a*Real.log a:ℝ):ℂ)) =
      rt (sp ha (fun a=>(a:ℂ))*sp ha (fun a=>(Real.log a:ℂ))) := by
      rw [sp_mul]
      congr 1
      apply sp_congr
      intro i
      push_cast <;> rfl
    _ = rt (A*sp ha (fun a=>(Real.log a:ℂ))) := by rw [sp_id ha]

theorem relativeEntropy_self (ρ : Density I) : relativeEntropy ρ ρ=0 := by
  simp [relativeEntropy,entropyTrace_eq_log]

/-- Full Schatten one-norm specialized to Hermitian arguments, including
all density differences; spectral abs agrees with singular values. -/
def traceNorm (A : QMat I) (ha : A.IsHermitian) : ℝ := ∑ i,|ha.eigenvalues i|

theorem traceNorm_eq_cfc_abs (A:QMat I) (ha:A.IsHermitian):
    traceNorm A ha=rt (cfc (abs:ℝ→ℝ) A):=by
  rw [←sp_real_eq_cfc ha abs]
  exact (sp_real_trace ha abs).symm

def positivePart (A : QMat I) (ha:A.IsHermitian) := sp ha (fun a=>((max a 0:ℝ):ℂ))
def negativePart (A : QMat I) (ha:A.IsHermitian) := sp ha (fun a=>((max (-a) 0:ℝ):ℂ))

def helstrom (A : QMat I) (ha:A.IsHermitian) := sp ha (fun a=>if 0<a then 1 else 0)

theorem part_psd (A : QMat I) (ha:A.IsHermitian) :
    (positivePart A ha).PosSemidef ∧ (negativePart A ha).PosSemidef := by
  constructor <;> apply sp_real_psd <;> intro i <;> positivity

theorem part_diff (A : QMat I) (ha:A.IsHermitian) : positivePart A ha-negativePart A ha=A := by
  unfold positivePart negativePart
  rw [←sp_sub]
  calc
    _=sp ha (fun a=>(a:ℂ)) := by
      apply sp_congr
      intro i
      by_cases hp : 0≤ha.eigenvalues i
      · rw [max_eq_left hp,max_eq_right (by linarith : -ha.eigenvalues i≤0)]
        simp
      · rw [max_eq_right (le_of_not_ge hp),max_eq_left (by linarith : 0≤-ha.eigenvalues i)]
        simp
    _=A:=sp_id ha

theorem traceNorm_nonneg (A : QMat I) (ha:A.IsHermitian) : 0≤traceNorm A ha := by
  unfold traceNorm; positivity

theorem traceNorm_parts (A : QMat I) (ha:A.IsHermitian) :
    traceNorm A ha=rt (positivePart A ha)+rt (negativePart A ha) := by
  unfold traceNorm positivePart negativePart
  rw [sp_real_trace,sp_real_trace,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hp : 0≤ha.eigenvalues i
  · simp [abs_of_nonneg hp,max_eq_left hp,max_eq_right (by linarith : -ha.eigenvalues i≤0)]
  · simp [abs_of_nonpos (le_of_not_ge hp),max_eq_right (le_of_not_ge hp),
       max_eq_left (by linarith : 0≤-ha.eigenvalues i)]

theorem traceNorm_trace_zero (A : QMat I) (ha:A.IsHermitian) (ht:rt A=0) :
    rt (positivePart A ha)=traceNorm A ha/2 := by
  have he := congrArg rt (part_diff A ha)
  rw [rt_sub,ht] at he
  linarith [traceNorm_parts A ha]

/-- A half-space test is an effect, including every spectral projection. -/
def IsEffect (P : QMat I) : Prop := P.PosSemidef ∧ (1-P).PosSemidef

theorem helstrom_effect (A : QMat I) (ha:A.IsHermitian) : IsEffect (helstrom A ha) := by
  unfold IsEffect helstrom
  constructor
  · have he : sp ha (fun a=>if 0<a then 1 else 0)=
        sp ha (fun a=>((if 0<a then 1 else 0:ℝ):ℂ)) := by
      apply sp_congr
      intro i; split <;> norm_num
    rw [he]
    exact sp_real_psd ha (fun a=>if 0<a then 1 else 0) (fun i=>by split <;> norm_num)
  · have he : 1-sp ha (fun a=>if 0<a then 1 else 0)=
        sp ha (fun a=>((1-(if 0<a then 1 else 0):ℝ):ℂ)) := by
      rw [←sp_one ha,←sp_sub]
      apply sp_congr
      intro i; split <;> norm_num
    rw [he]
    apply sp_real_psd
    intro i; split <;> norm_num

theorem helstrom_projection (A : QMat I) (ha:A.IsHermitian) :
    helstrom A ha * helstrom A ha = helstrom A ha := by
  unfold helstrom
  rw [sp_mul]
  apply sp_congr
  intro i; split <;> norm_num

theorem helstrom_trace (A : QMat I) (ha:A.IsHermitian) :
    rt (helstrom A ha * A)=rt (positivePart A ha) := by
  unfold helstrom positivePart
  calc
    _=rt (sp ha (fun a=>if 0<a then 1 else 0)*sp ha (fun a=>(a:ℂ))) := by rw [sp_id ha]
    _=_ := by
      rw [sp_mul]
      congr 1
      apply sp_congr
      intro i
      by_cases hp:0<ha.eigenvalues i
      · simp [hp,max_eq_left hp.le]
      · simp [hp,max_eq_right (le_of_not_gt hp)]

/-- Trace paired with a PSD matrix is nonnegative: the actual spectral
square root converts the product trace to a positive conjugation trace. -/
theorem rt_psd_product_nonneg (A B : QMat I) (ha:A.PosSemidef) (hb:B.PosSemidef) : 0≤rt (A*B) := by
  let S:=sp ha.isHermitian (fun a=>(Real.sqrt a:ℂ))
  have hS : Sᴴ=S := sp_real_hermitian ha.isHermitian Real.sqrt
  have hSS : S*S=A := by
    calc
      S*S=sp ha.isHermitian (fun a=>(Real.sqrt a:ℂ)*Real.sqrt a) := sp_mul ha.isHermitian _ _
      _=sp ha.isHermitian (fun a=>(a:ℂ)) := by
        apply sp_congr
        intro i
        rw [←Complex.ofReal_mul,Real.mul_self_sqrt (ha.eigenvalues_nonneg i)]
      _=A:=sp_id ha.isHermitian
  have hp : (Sᴴ*B*S).PosSemidef := hb.conjTranspose_mul_mul_same S
  have he : rt (Sᴴ*B*S)=rt (A*B) := by
    unfold rt
    rw [Matrix.trace_mul_cycle,hS,hSS]
  rw [←he]
  exact (RCLike.nonneg_iff.mp hp.trace_nonneg).1

theorem effect_expect_bounds (P B : QMat I) (hp:IsEffect P) (hb:B.PosSemidef) :
    0≤rt (P*B) ∧ rt (P*B)≤rt B := by
  refine ⟨rt_psd_product_nonneg P B hp.1 hb,?_⟩
  have h := rt_psd_product_nonneg (1-P) B hp.2 hb
  rw [Matrix.sub_mul,one_mul,rt_sub] at h
  linarith

/-- The exact full trace norm dual on traceless Hermitian matrices. -/
theorem effect_trace_upper (A P : QMat I) (ha:A.IsHermitian) (ht:rt A=0) (hp:IsEffect P) :
    rt (P*A)≤traceNorm A ha/2 := by
  have hparts := part_psd A ha
  have hb := effect_expect_bounds P (positivePart A ha) hp hparts.1
  have hc := effect_expect_bounds P (negativePart A ha) hp hparts.2
  conv_lhs => rw [←part_diff A ha,Matrix.mul_sub,rt_sub]
  rw [←traceNorm_trace_zero A ha ht]
  linarith [hb.2,hc.1]

/-- An exact maximizing effect gives Helstrom's identity. -/
theorem helstrom_exact (A : QMat I) (ha:A.IsHermitian) (ht:rt A=0) :
    rt (helstrom A ha*A)=traceNorm A ha/2 := by
  rw [helstrom_trace,traceNorm_trace_zero A ha ht]

end TraceEntropy.Quantum

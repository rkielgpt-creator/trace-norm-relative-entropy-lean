module
public import TraceNormV2ExplicitProofAux
public import QuantumPowers
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section

open Matrix Finset Set
open scoped BigOperators ComplexConjugate ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Finite Hilbert-Schmidt identity and Cauchy for genuinely rectangular
complex matrices. This is all the norm interpolation used by the scalar
analytic recovery proof. -/
theorem hs_trace (A B:Matrix m n ℂ) : (Aᴴ*B).trace=∑ ij:m×n,star (A ij.1 ij.2)*B ij.1 ij.2 := by
  simp [Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem hs_sq (A:Matrix m n ℂ) : rt (Aᴴ*A)=∑ ij:m×n,‖A ij.1 ij.2‖^2 := by
  rw [rt,hs_trace]
  simp only [Complex.re_sum,Complex.star_def]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [mul_comm,Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq,←Complex.ofReal_pow]

theorem hs_cauchy (A B:Matrix m n ℂ) :
    Complex.normSq ((Aᴴ*B).trace)≤rt (Aᴴ*A)*rt (Bᴴ*B) := by
  rw [Complex.normSq_eq_norm_sq,hs_sq,hs_sq,hs_trace]
  let a:=fun ij:m×n=>‖A ij.1 ij.2‖
  let b:=fun ij:m×n=>‖B ij.1 ij.2‖
  have hN : ‖∑ ij:m×n,star (A ij.1 ij.2)*B ij.1 ij.2‖≤∑ ij:m×n,a ij*b ij := by
    simpa [a,b,norm_mul,norm_star] using norm_sum_le Finset.univ
      (fun ij:m×n=>star (A ij.1 ij.2)*B ij.1 ij.2)
  have h0 : 0≤∑ ij:m×n,a ij*b ij := by positivity
  exact ((sq_le_sq₀ (norm_nonneg _) h0).mpr hN).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b)

theorem isometry_mul [DecidableEq n] [DecidableEq p]
    (A:Matrix m n ℂ) (B:Matrix n p ℂ) (ha:Aᴴ*A=1) (hb:Bᴴ*B=1) :
    (A*B)ᴴ*(A*B)=1 := by
  rw [Matrix.conjTranspose_mul]
  calc Bᴴ*Aᴴ*(A*B)=Bᴴ*(Aᴴ*A)*B := by simp only [Matrix.mul_assoc]
    _=1 := by rw [ha,Matrix.mul_one,hb]

theorem hs_isometry_right [DecidableEq n] (A:Matrix m n ℂ) (B:QMat n)
    (ha:Aᴴ*A=1) : (A*B)ᴴ*(A*B)=Bᴴ*B := by
  rw [Matrix.conjTranspose_mul]
  calc Bᴴ*Aᴴ*(A*B)=Bᴴ*(Aᴴ*A)*B := by simp only [Matrix.mul_assoc]
    _=Bᴴ*B := by rw [ha,mul_one]

end TraceEntropy.Quantum

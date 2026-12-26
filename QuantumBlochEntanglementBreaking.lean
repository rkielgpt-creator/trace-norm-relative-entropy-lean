module
public import TraceNormV2ExplicitProofAux
public import QuantumBlochPhysical
public import QuantumRecoveryCP
public import Mathlib.LinearAlgebra.Matrix.Kronecker
@[expose] public section

open Matrix Set Finset
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker
noncomputable section
namespace TraceEntropy.Quantum
open TraceEntropy.Bloch

variable {J:Type*} [Fintype J] [DecidableEq J]

def computationalProjector (i:Fin 2):QMat (Fin 2):=diagR (fun j=>if i=j then 1 else 0)

theorem computationalProjector_psd (i:Fin 2):(computationalProjector i).PosSemidef:=by
  unfold computationalProjector diagR
  apply Matrix.PosSemidef.diagonal
  intro j
  apply RCLike.ofReal_nonneg.mpr
  change 0≤(if i=j then (1:ℝ) else 0)
  by_cases hi:i=j <;> simp [hi]

def systemDiagonalBlock (A:QMat (Fin 2×J)) (i:Fin 2):QMat J:=
  A.submatrix (fun j=>(i,j)) (fun j=>(i,j))

theorem systemDiagonalBlock_psd (A:QMat (Fin 2×J)) (hA:A.PosSemidef) (i:Fin 2):
    (systemDiagonalBlock A i).PosSemidef:=hA.submatrix _

/-- Finite cone of positive separable matrices, given by an explicit
finite sum of tensor products of actual PSD matrices. -/
def SeparablePositive (A:QMat (Fin 2×J)):Prop:=
  ∃ m:ℕ,∃ P:Fin m→QMat (Fin 2),∃ Q:Fin m→QMat J,
    (∀ i,(P i).PosSemidef)∧(∀ i,(Q i).PosSemidef)∧A=∑ i,P i ⊗ₖ Q i

theorem measurement_prepare_ancilla (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1) (A:QMat (Fin 2×J)):
    ancillaExtension ((lambdaChannel h ε he).apply) A=
      ∑ i:Fin 2,∑ k:Fin 2,(transition h ε i k • computationalProjector i) ⊗ₖ systemDiagonalBlock A k:=by
  ext ⟨a,j⟩ ⟨b,l⟩
  unfold ancillaExtension
  rw [lambdaChannel_apply]
  fin_cases a <;> fin_cases b <;>
    simp [TraceEntropy.Bloch.Λ,TraceEntropy.Bloch.τ,TraceEntropy.Bloch.ρ,ancillaBlock,systemDiagonalBlock,
      computationalProjector,diagR,tauWeight,transition,Matrix.sum_apply,Matrix.kronecker_apply,
      Fin.sum_univ_succ,Matrix.trace,Matrix.diagonal_apply,Complex.real_smul,Complex.ofReal_mul] <;> ring

/-- Literal entanglement-breaking assertion of the paper: for every
finite ancilla, applying the actual measurement-preparation Kraus
channel to that subsystem yields an explicit positive-separable sum. -/
theorem lambda_entanglement_breaking (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1) (A:QMat (Fin 2×J))
    (hA:A.PosSemidef):SeparablePositive (ancillaExtension ((lambdaChannel h ε he).apply) A):=by
  let e:Fin 4≃Fin 2×Fin 2:=(finProdFinEquiv (m:=2) (n:=2)).symm
  let P:Fin 4→QMat (Fin 2):=fun r=>transition h ε (e r).1 (e r).2 • computationalProjector (e r).1
  let Q:Fin 4→QMat J:=fun r=>systemDiagonalBlock A (e r).2
  refine ⟨4,P,Q,?_,?_,?_⟩
  · intro r
    exact (computationalProjector_psd _).smul (transition_nonneg h ε he _ _)
  · intro r
    exact systemDiagonalBlock_psd A hA _
  · rw [measurement_prepare_ancilla]
    calc
      _=∑ x:Fin 2×Fin 2,(transition h ε x.1 x.2 • computationalProjector x.1) ⊗ₖ systemDiagonalBlock A x.2 :=
        (Fintype.sum_prod_type (fun x:Fin 2×Fin 2=>(transition h ε x.1 x.2 • computationalProjector x.1) ⊗ₖ systemDiagonalBlock A x.2)).symm
      _=_ :=  (Fintype.sum_equiv e (fun r=>P r ⊗ₖ Q r) (fun x=>(transition h ε x.1 x.2 • computationalProjector x.1) ⊗ₖ systemDiagonalBlock A x.2) (by intro r;rfl)).symm

end TraceEntropy.Quantum

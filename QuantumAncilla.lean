module
public import TraceNormV2ExplicitProofAux
public import QuantumChannel
@[expose] public section

open Matrix Set Finset
open scoped BigOperators ComplexConjugate ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Ancillary extension in literal block coordinates. -/
def ancillaBlock (A:QMat (I×J)) (j k:J) : QMat I := fun a b=>A (a,j) (b,k)

def ancillaExtension (F:QMat I→QMat I) (A:QMat (I×J)) : QMat (I×J) :=
  fun a b=>F (ancillaBlock A a.2 b.2) a.1 b.1

/-- For a fixed conjugation matrix, the blockwise extension is literally
conjugation by that matrix tensor the identity. No asserted CP interface. -/
theorem ancilla_conjugation_eq (K:QMat I) (A:QMat (I×J)) :
    ancillaExtension (fun X=>K*X*Kᴴ) A=
      (Channel.lift K:QMat (I×J))*A*(Channel.lift K:QMat (I×J))ᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have hleft (b:I) (e:J) : ((Channel.lift K:QMat (I×J))*A) (i,j) (b,e)=
      ∑ a:I,K i a*A (a,j) (b,e) := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Channel.lift]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_eq_single j]
    · simp
    · intro f hf hne; simp [Ne.symm hne]
    · simp
  change (K*ancillaBlock A j l*Kᴴ) i k =
    ((Channel.lift K:QMat (I×J))*A*(Channel.lift K:QMat (I×J))ᴴ) (i,j) (k,l)
  rw [Matrix.mul_apply (M:=K*ancillaBlock A j l) (N:=Kᴴ),Matrix.mul_apply (M:=(Channel.lift K:QMat (I×J))*A) (N:=(Channel.lift K:QMat (I×J))ᴴ),Fintype.sum_prod_type]
  simp only [hleft,Matrix.conjTranspose_apply,Channel.lift]
  symm
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_eq_single l]
  · simp [Matrix.mul_apply,ancillaBlock]
  · intro e he hne; simp [Ne.symm hne]
  · simp

end TraceEntropy.Quantum

module
public import TraceNormV2ExplicitProofAux
public import QuantumAncilla
public import Mathlib.Data.Matrix.Basis
@[expose] public section

open Matrix Set Finset
open scoped BigOperators ComplexConjugate ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I:Type} [Fintype I] [DecidableEq I]

/-- Literal finite complete positivity of a complex linear map, defined
using the same matrix block extension as the explicit recovery map. -/
def CompletePositive (L:QMat I→ₗ[ℂ] QMat I):Prop:=
  ∀ (J:Type) [Fintype J] [DecidableEq J] (A:QMat (I×J)),A.PosSemidef→
    (ancillaExtension L A).PosSemidef

def TracePreserving (L:QMat I→ₗ[ℂ] QMat I):Prop:=∀ A,(L A).trace=A.trace

def choi (L:QMat I→ₗ[ℂ] QMat I):QMat (I×I):=
  fun (a,i) (b,j)=>L (Matrix.single i j 1) a b

def entangledVec : I×I→ℂ:=fun a=>if a.1=a.2 then 1 else 0

def entangledProjector : QMat (I×I):=vecMulVec entangledVec (star entangledVec)

theorem entangledProjector_psd : (entangledProjector:QMat (I×I)).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem entangled_block (i j:I):ancillaBlock entangledProjector i j=Matrix.single i j (1:ℂ):=by
  ext a b
  by_cases h1:a=i
  · subst a
    by_cases h2:b=j
    · subst b; simp [ancillaBlock,entangledProjector,Matrix.vecMulVec,entangledVec,Matrix.single_apply]
    · simp [ancillaBlock,entangledProjector,Matrix.vecMulVec,entangledVec,Matrix.single_apply,h2,Ne.symm h2]
  · by_cases h2:b=j
    · subst b; simp [ancillaBlock,entangledProjector,Matrix.vecMulVec,entangledVec,Matrix.single_apply,h1,Ne.symm h1]
    · simp [ancillaBlock,entangledProjector,Matrix.vecMulVec,entangledVec,Matrix.single_apply,h1,h2,Ne.symm h1,Ne.symm h2]

theorem choi_actual (L:QMat I→ₗ[ℂ] QMat I):choi L=ancillaExtension L entangledProjector:=by
  ext ⟨a,i⟩ ⟨b,j⟩
  unfold choi ancillaExtension
  rw [entangled_block]

theorem choi_psd (L:QMat I→ₗ[ℂ] QMat I) (hCP:CompletePositive L):(choi L).PosSemidef:=by
  rw [choi_actual]
  exact hCP I entangledProjector entangledProjector_psd

/-- Kraus operators reconstructed from the actual Choi eigenvectors,
using square roots of their nonnegative eigenvalues. -/
def choiK (L:QMat I→ₗ[ℂ] QMat I) (hCP:CompletePositive L) (r:I×I):QMat I:=
  let h:=(choi_psd L hCP).isHermitian
  fun a i=>(Real.sqrt (h.eigenvalues r):ℂ)*(h.eigenvectorUnitary:QMat (I×I)) (a,i) r

theorem choiK_entry (L:QMat I→ₗ[ℂ] QMat I) (hCP:CompletePositive L) (a b i j:I):
    ∑ r:I×I,choiK L hCP r a i*star (choiK L hCP r b j)=L (Matrix.single i j 1) a b:=by
  let h:=(choi_psd L hCP).isHermitian
  have H:=congrFun (congrFun (sp_id h) (a,i)) (b,j)
  rw [sp_apply] at H
  have he (r:I×I):
      choiK L hCP r a i*star (choiK L hCP r b j)=
      (h.eigenvectorUnitary:QMat (I×I)) (a,i) r*(h.eigenvalues r:ℂ)*star ((h.eigenvectorUnitary:QMat (I×I)) (b,j) r):=by
    change (Real.sqrt (h.eigenvalues r):ℂ)*(h.eigenvectorUnitary:QMat (I×I)) (a,i) r*
      star ((Real.sqrt (h.eigenvalues r):ℂ)*(h.eigenvectorUnitary:QMat (I×I)) (b,j) r)=_
    have hs:0≤h.eigenvalues r:=(choi_psd L hCP).eigenvalues_nonneg r
    rw [star_mul]
    have hreal : star (Real.sqrt (h.eigenvalues r):ℂ)=(Real.sqrt (h.eigenvalues r):ℂ) := by simp
    rw [hreal]
    calc
      _=(h.eigenvectorUnitary:QMat (I×I)) (a,i) r*(Real.sqrt (h.eigenvalues r):ℂ)^2*
        star ((h.eigenvectorUnitary:QMat (I×I)) (b,j) r) := by ring
      _=_ := by rw [←Complex.ofReal_pow,Real.sq_sqrt hs]
  simp_rw [he]
  exact H

theorem linear_matrix_units (L:QMat I→ₗ[ℂ] QMat I) (A:QMat I):
    L A=∑ i:I,∑ j:I,A i j • L (Matrix.single i j 1):=by
  have he (i j:I):Matrix.single i j (A i j)=A i j • Matrix.single i j (1:ℂ):=by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  conv_lhs=>rw [Matrix.matrix_eq_sum_single A]
  simp_rw [he,map_sum,map_smul]

theorem choiK_action (L:QMat I→ₗ[ℂ] QMat I) (hCP:CompletePositive L) (A:QMat I):
    ∑ r:I×I,choiK L hCP r*A*(choiK L hCP r)ᴴ=L A:=by
  let K:=choiK L hCP
  ext a b
  rw [linear_matrix_units]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.conjTranspose_apply]
  change (∑ r:I×I,∑ j:I,(∑ i:I,K r a i*A i j)*star (K r b j))=
    ∑ i:I,∑ j:I,A i j*L (Matrix.single i j 1) a b
  simp_rw [Finset.sum_mul]
  calc
    _=∑ j:I,∑ i:I,∑ r:I×I,K r a i*A i j*star (K r b j):=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
    _=∑ j:I,∑ i:I,A i j*(∑ r:I×I,K r a i*star (K r b j)):=by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _=∑ i:I,∑ j:I,A i j*L (Matrix.single i j 1) a b:=by
      simp_rw [show ∀ i j:I,(∑ r:I×I,K r a i*star (K r b j))=L (Matrix.single i j 1) a b from fun i j=>choiK_entry L hCP a b i j]
      rw [Finset.sum_comm]

theorem choiK_tp (L:QMat I→ₗ[ℂ] QMat I) (hCP:CompletePositive L) (hTP:TracePreserving L):
    ∑ r:I×I,(choiK L hCP r)ᴴ*choiK L hCP r=1:=by
  let K:=choiK L hCP
  ext i j
  have Htp:=hTP (Matrix.single j i 1)
  rw [←choiK_action L hCP] at Htp
  have htr (r:I×I):
      (K r*Matrix.single j i (1:ℂ)*(K r)ᴴ).trace=((K r)ᴴ*K r) i j:=by
    rw [Matrix.trace_mul_cycle,Matrix.trace_mul_single]
    simp
  change (∑ r:I×I,K r*Matrix.single j i (1:ℂ)*(K r)ᴴ).trace=(Matrix.single j i (1:ℂ)).trace at Htp
  rw [Matrix.trace_sum] at Htp
  simp_rw [htr] at Htp
  rw [Matrix.sum_apply]
  by_cases hij:i=j
  · subst j
    simpa [Matrix.trace_single_eq_same,Matrix.one_apply] using Htp
  · simpa [Matrix.one_apply,hij,Ne.symm hij] using Htp

/-- Standard Choi representation theorem, constructed rather than assumed:
every supplied completely positive trace-preserving finite-dimensional
linear map has actual finitely many Kraus operators. -/
def choiChannel (L:QMat I→ₗ[ℂ] QMat I) (hCP:CompletePositive L) (hTP:TracePreserving L):Channel I (I×I):=
  ⟨choiK L hCP,choiK_tp L hCP hTP⟩

theorem choiChannel_lin (L:QMat I→ₗ[ℂ] QMat I) (hCP:CompletePositive L) (hTP:TracePreserving L):
    (choiChannel L hCP hTP).lin=L:=by
  ext A i j
  exact congrFun (congrFun (choiK_action L hCP A) i) j

theorem finite_kraus_complete_positive {E:Type} [Fintype E] [DecidableEq E] (C:Channel I E):
    CompletePositive C.lin:=by
  intro J _ _ A hA
  have he:ancillaExtension C.lin A=
      ∑ e,(Channel.lift (C.K e):QMat (I×J))*A*(Channel.lift (C.K e):QMat (I×J))ᴴ:=by
    ext i j
    change (C.apply (ancillaBlock A i.2 j.2)) i.1 j.1 = _
    unfold Channel.apply
    rw [Matrix.sum_apply,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro e he
    exact congrFun (congrFun (ancilla_conjugation_eq (C.K e) A) i) j
  rw [he]
  apply Matrix.posSemidef_sum
  intro e he
  exact hA.mul_mul_conjTranspose_same _

theorem finite_choi_kraus_equivalence (L:QMat I→ₗ[ℂ]QMat I):
    CompletePositive L∧TracePreserving L↔∃ C:Channel I (I×I),C.lin=L:=by
  constructor
  · rintro ⟨hCP,hTP⟩
    exact ⟨choiChannel L hCP hTP,choiChannel_lin L hCP hTP⟩
  · rintro ⟨C,rfl⟩
    exact ⟨finite_kraus_complete_positive C,C.apply_trace⟩

def cptpState (L:QMat I→ₗ[ℂ] QMat I) (hCP:CompletePositive L) (hTP:TracePreserving L) (ρ:Density I):Density I:=
  ⟨L ρ.mat,by
    obtain ⟨C,hC⟩:=(finite_choi_kraus_equivalence L).mp ⟨hCP,hTP⟩
    rw [←hC]
    exact C.apply_psd _ ρ.psd,by rw [hTP,ρ.trace_one]⟩

theorem cptpState_eq_kraus (L:QMat I→ₗ[ℂ] QMat I) (hCP:CompletePositive L) (hTP:TracePreserving L) (ρ:Density I):
    cptpState L hCP hTP ρ=(choiChannel L hCP hTP).state ρ:=by
  change Density.mk (L ρ.mat) _ _=Density.mk ((choiChannel L hCP hTP).apply ρ.mat) _ _
  have H:=congrArg (fun T:QMat I→ₗ[ℂ] QMat I=>T ρ.mat) (choiChannel_lin L hCP hTP)
  simp only [Density.mk.injEq]
  exact H.symm

end TraceEntropy.Quantum

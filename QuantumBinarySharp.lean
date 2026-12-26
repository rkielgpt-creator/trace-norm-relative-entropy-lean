module
public import TraceNormV2ExplicitProofAux
public import QuantumEnvelope
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Matrix.Basis
@[expose] public section

open Matrix Finset Set
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator ComplexOrder
open TraceEntropy.Binary TraceEntropy.Binary.Experiment TraceEntropy.Universal
noncomputable section
namespace TraceEntropy.Quantum

variable {I:Type*} [Fintype I] [DecidableEq I]

def diagR (d:I→ℝ) : QMat I := diagonal (fun i=>(d i:ℂ))

/-- Actual diagonal functional calculus, via the eigenvector equation.
An entry of the unitary linking two differing eigenvalues must vanish.
This avoids any extra continuous functional calculus instance on product types. -/
theorem diagR_cfc (d:I→ℝ) (f:ℝ→ℝ) : cfc f (diagR d)=diagR (fun i=>f (d i)) := by
  let A:=diagR d
  have ha:A.IsHermitian:=by
    unfold A diagR Matrix.IsHermitian
    simp [Matrix.diagonal_conjTranspose,Function.comp_def]
  let U:QMat I:=ha.eigenvectorUnitary
  let D:QMat I:=diagonal (fun j=>(ha.eigenvalues j:ℂ))
  have hU:U*Uᴴ=1:=by simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self ha.eigenvectorUnitary
  have hU':Uᴴ*U=1:=by simpa only [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self ha.eigenvectorUnitary
  have hA:A=U*D*Uᴴ:=by
    have hh:=sp_id ha
    change U*D*Uᴴ=A at hh
    exact hh.symm
  have hAU:A*U=U*D:=by
    calc
      _=(U*D*Uᴴ)*U:=by rw [hA]
      _=U*D*(Uᴴ*U):=by noncomm_ring
      _=_:=by rw [hU',mul_one]
  have hfd:diagR (fun i=>f (d i))*U=U*diagonal (fun j=>(f (ha.eigenvalues j):ℂ)):=by
    ext i j
    simp only [diagR,Matrix.diagonal_mul,Matrix.mul_diagonal]
    have hh:=congrArg (fun M:QMat I=>M i j) hAU
    simp only [A,diagR,D,Matrix.diagonal_mul,Matrix.mul_diagonal] at hh
    by_cases hz:U i j=0
    · simp [hz]
    have he:(d i:ℂ)=(ha.eigenvalues j:ℂ):=mul_right_cancel₀ hz (hh.trans (mul_comm _ _))
    have he':d i=ha.eigenvalues j:=Complex.ofReal_inj.mp he
    rw [he',mul_comm]
  change cfc f A=diagR (fun i=>f (d i))
  rw [←sp_real_eq_cfc ha f]
  change U*diagonal (fun j=>(f (ha.eigenvalues j):ℂ))*Uᴴ=diagR (fun i=>f (d i))
  rw [←hfd,mul_assoc,hU,mul_one]

theorem diagR_trace (d:I→ℝ) : rt (diagR d)=∑ i,d i := by
  simp [rt,diagR,Complex.re_sum]

theorem diagR_mul (d e:I→ℝ) : diagR d*diagR e=diagR (fun i=>d i*e i) := by
  simp [diagR,Matrix.diagonal_mul_diagonal,Complex.ofReal_mul]

theorem diagR_sub (d e:I→ℝ) : diagR d-diagR e=diagR (fun i=>d i-e i) := by
  simp [diagR,←Matrix.diagonal_sub,Complex.ofReal_sub]

theorem diagR_hermitian (d:I→ℝ) : (diagR d).IsHermitian := by
  unfold diagR Matrix.IsHermitian
  simp [Matrix.diagonal_conjTranspose,Function.comp_def]

theorem traceNorm_diagR (d:I→ℝ) (h:(diagR d).IsHermitian) : traceNorm (diagR d) h=∑ i,|d i| := by
  calc traceNorm (diagR d) h=rt (sp h fun a=>((|a|:ℝ):ℂ)) := (sp_real_trace h abs).symm
    _=rt (cfc (abs:ℝ→ℝ) (diagR d)) := by rw [sp_real_eq_cfc]
    _=∑ i,|d i| := by rw [diagR_cfc,diagR_trace]

/-- Binary law with probability x on one of its two outcomes, embedded as
an actual diagonal density matrix. -/
def binMass (x:ℝ) (i:Fin 2) : ℝ := if i=0 then x else 1-x

def binDensity (x:ℝ) (hx:x∈Icc (0:ℝ) 1) : Density (Fin 2) where
  mat:=diagR (binMass x)
  psd:=by
    apply Matrix.PosSemidef.diagonal
    intro i
    apply RCLike.ofReal_nonneg.mpr
    change 0≤binMass x i
    by_cases hi:i=0
    · simpa [binMass,hi] using hx.1
    · simpa [binMass,hi] using sub_nonneg.mpr hx.2
  trace_one:=by
    rw [diagR,Matrix.trace_diagonal,Fin.sum_univ_two]
    change (x:ℂ)+((1-x:ℝ):ℂ)=1
    push_cast <;> ring

theorem binFaithful (x:ℝ) (hx:x∈Ioo (0:ℝ) 1) :
    (binDensity x ⟨hx.1.le,hx.2.le⟩).Faithful := by
  apply Matrix.PosDef.diagonal
  intro i
  apply RCLike.ofReal_pos.mpr
  change 0<binMass x i
  by_cases hi:i=0
  · simpa [binMass,hi] using hx.1
  · simpa [binMass,hi] using sub_pos.mpr hx.2

theorem bin_distance (x q:ℝ) (hx:x∈Icc (0:ℝ) 1) (hq:q∈Icc (0:ℝ) 1) :
    distance (binDensity x hx) (binDensity q hq)=2*|x-q| := by
  unfold distance
  rw [traceNorm_eq_cfc_abs]
  simp only [binDensity]
  rw [diagR_sub,diagR_cfc,diagR_trace]
  rw [Fin.sum_univ_two]
  change |x-q|+|(1-x)-(1-q)|=2*|x-q|
  rw [show (1-x)-(1-q)=-(x-q) by ring,abs_neg]
  ring

theorem bin_entropy (x q:ℝ) (hx:x∈Icc (0:ℝ) 1) (hq:q∈Ioo (0:ℝ) 1) :
    relativeEntropy (binDensity x hx) (binDensity q ⟨hq.1.le,hq.2.le⟩)=binaryKL q x := by
  rw [←Dmat_eq]
  unfold Dmat matLog
  rw [sp_real_eq_cfc]
  simp only [binDensity,diagR_cfc,diagR_mul,diagR_trace]
  simp [Fin.sum_univ_succ,binMass,binaryKL,rel] <;> ring

/-- Finite explicit Kraus reset on the two-dimensional diagonal reference.
The four matrix units carry the actual square-root reference weights. -/
def binaryResetK (q:ℝ) (e:Fin 2×Fin 2) : QMat (Fin 2) :=
  Matrix.single e.1 e.2 ((Real.sqrt (binMass q e.1)):ℂ)

theorem binaryResetK_tp (q:ℝ) (hq:q∈Icc (0:ℝ) 1) :
    ∑ e:Fin 2×Fin 2,(binaryResetK q e)ᴴ*binaryResetK q e=(1:QMat (Fin 2)) := by
  have hmass (i:Fin 2):0≤binMass q i := by
    fin_cases i <;> simp [binMass] <;> linarith [hq.1,hq.2]
  have hK (e:Fin 2×Fin 2):(binaryResetK q e)ᴴ*binaryResetK q e=
      Matrix.single e.2 e.2 (binMass q e.1:ℂ) := by
    unfold binaryResetK
    rw [Matrix.conjTranspose_single]
    have hreal:star (Real.sqrt (binMass q e.1):ℂ)=(Real.sqrt (binMass q e.1):ℂ):=by simp
    rw [hreal,Matrix.single_mul_single_same,←Complex.ofReal_mul,Real.mul_self_sqrt (hmass e.1)]
  simp_rw [hK]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Matrix.single_apply,Matrix.one_apply,binMass] <;>
    push_cast <;> ring

def binaryReset (q:ℝ) (hq:q∈Icc (0:ℝ) 1) : Channel (Fin 2) (Fin 2×Fin 2) :=
  ⟨binaryResetK q,binaryResetK_tp q hq⟩

theorem binaryReset_action (q:ℝ) (hq:q∈Icc (0:ℝ) 1) (A:QMat (Fin 2)) :
    (binaryReset q hq).apply A=A.trace • diagR (binMass q) := by
  have hmass (i:Fin 2):0≤binMass q i := by
    fin_cases i <;> simp [binMass] <;> linarith [hq.1,hq.2]
  have hK (e:Fin 2×Fin 2):binaryResetK q e*A*(binaryResetK q e)ᴴ=
      Matrix.single e.1 e.1 ((binMass q e.1:ℂ)*A e.2 e.2) := by
    unfold binaryResetK
    rw [Matrix.conjTranspose_single]
    have hreal:star (Real.sqrt (binMass q e.1):ℂ)=(Real.sqrt (binMass q e.1):ℂ):=by simp
    rw [hreal,Matrix.single_mul_mul_single]
    congr 1
    calc
      _=((Real.sqrt (binMass q e.1):ℂ)*(Real.sqrt (binMass q e.1):ℂ))*A e.2 e.2 := by ring
      _=_:=by rw [←Complex.ofReal_mul,Real.mul_self_sqrt (hmass e.1)]
  change (∑ e:Fin 2×Fin 2,binaryResetK q e*A*(binaryResetK q e)ᴴ)=_
  simp_rw [hK]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Matrix.single_apply,Matrix.trace,
      Matrix.diag_apply,diagR,binMass,Matrix.diagonal_apply,smul_eq_mul] <;> ring

theorem binaryReset_state (q:ℝ) (hq:q∈Icc (0:ℝ) 1) (ρ:Density (Fin 2)) :
    (binaryReset q hq).state ρ=binDensity q hq := by
  have hext (ρ σ:Density (Fin 2)) (hm:ρ.mat=σ.mat):ρ=σ:=by
    cases ρ
    cases σ
    simpa only [Density.mk.injEq] using hm
  apply hext
  change (binaryReset q hq).apply ρ.mat=diagR (binMass q)
  rw [binaryReset_action,ρ.trace_one,one_smul]

theorem binaryReset_fixes (q:ℝ) (hq:q∈Icc (0:ℝ) 1) : Fixes (binaryReset q hq) (binDensity q hq) := by
  unfold Fixes
  rw [binaryReset_action,(binDensity q hq).trace_one,one_smul] <;> rfl

/-- A faithful binary reference realizes the exact binary envelope at every
admissible distance, including zero. -/
theorem binary_reference_for_distance (V:ℝ) (hV:V∈Ico (0:ℝ) 2) :
    ∃ q:ℝ,q∈Ioo (0:ℝ) 1∧q+V/2∈Icc (0:ℝ) 1∧TraceEntropy.Universal.L V=binaryKL q (q+V/2) := by
  by_cases hz:V=0
  · refine ⟨1/2,by norm_num,by rw [hz]; norm_num,?_⟩
    simp [hz,L_zero,binaryKL,rel]
  have hv:=lt_of_le_of_ne hV.1 (Ne.symm hz)
  obtain ⟨q,hq,h⟩:=L_attained V hv hV.2
  exact ⟨q,⟨hq.1,by linarith [hq.2]⟩,⟨by linarith [hq.1],by linarith [hq.2]⟩,h⟩

theorem binMass_law (x:ℝ) (hx:x∈Icc (0:ℝ) 1):TraceEntropy.Universal.law (binMass x):=by
  constructor
  · intro i
    fin_cases i <;> simp [binMass] <;> linarith [hx.1,hx.2]
  · rw [Fin.sum_univ_two]
    change x+(1-x)=1
    ring

theorem binMass_faithful (q:ℝ) (hq:q∈Ioo (0:ℝ) 1):∀ i,0<binMass q i:=by
  intro i
  fin_cases i <;> simp [binMass] <;> linarith [hq.1,hq.2]

theorem binMass_distance (x q:ℝ):TraceEntropy.Universal.absDistance (binMass x) (binMass q)=2*|x-q|:=by
  rw [TraceEntropy.Universal.absDistance,Fin.sum_univ_two]
  change |x-q|+|(1-x)-(1-q)|=2*|x-q|
  rw [show (1-x)-(1-q)=-(x-q) by ring,abs_neg]
  ring

theorem binMass_kl (x q:ℝ):TraceEntropy.Universal.kl (binMass x) (binMass q)=binaryKL q x:=by
  rw [TraceEntropy.Universal.kl,Fin.sum_univ_two] <;> rfl

/-- This is the actual finite law realizing (3), rather than only a
minimum of a scalar objective defined to be the envelope. -/
theorem binary_law_envelope_sharp (V:ℝ) (hV:V∈Ico (0:ℝ) 2):
    ∃ p q:Fin 2→ℝ,TraceEntropy.Universal.law p∧TraceEntropy.Universal.law q∧
      (∀ i,0<q i)∧TraceEntropy.Universal.absDistance p q=V∧TraceEntropy.Universal.kl p q=TraceEntropy.Universal.L V:=by
  obtain ⟨q,hq,hx,hL⟩:=binary_reference_for_distance V hV
  refine ⟨binMass (q+V/2),binMass q,binMass_law _ hx,binMass_law _ ⟨hq.1.le,hq.2.le⟩,
    binMass_faithful q hq,?_,?_⟩
  · rw [binMass_distance,show q+V/2-q=V/2 by ring,abs_of_nonneg (by linarith [hV.1])]
    ring
  · rw [binMass_kl,←hL]

/-- All finite alphabet KL values at exactly the specified L1 separation.
Finite divergence means the reference has no zero where input mass is positive.
All finite alphabets are represented by Fin n. Infinite-divergence pairs do
not change the infimum. -/
def allFiniteKLValues (V:ℝ):Set ℝ := {v | ∃ n:ℕ,∃ p q:Fin n→ℝ,
  TraceEntropy.Universal.law p∧TraceEntropy.Universal.law q∧(∀i,q i=0→p i=0)∧
  TraceEntropy.Universal.absDistance p q=V∧v=TraceEntropy.Universal.kl p q}

/-- Literal equation (3): infimum over every finite alphabet equals the
binary envelope, and the preceding theorem realizes it with two symbols. -/
theorem exact_finite_kl_inf (V:ℝ) (hV:V∈Ico (0:ℝ) 2):
    sInf (allFiniteKLValues V)=TraceEntropy.Universal.L V := by
  obtain ⟨p,q,hp,hq,hpos,hD,hL⟩:=binary_law_envelope_sharp V hV
  have hm:TraceEntropy.Universal.L V∈allFiniteKLValues V:=
    ⟨2,p,q,hp,hq,fun i hi=>False.elim ((hpos i).ne' hi),hD,hL.symm⟩
  have hg:IsGLB (allFiniteKLValues V) (TraceEntropy.Universal.L V):=by
    constructor
    · rintro v ⟨n,p,q,hp,hq,hz,hd,rfl⟩
      have h:=finite_kl_envelope p q hp hq hz (by rw [hd];exact hV.2)
      rwa [hd] at h
    · intro a ha
      exact ha hm
  exact hg.csInf_eq ⟨_,hm⟩

/-- Full attainment clause of Theorem 2.1, for every V in [0,2).
It is an actual finite-dimensional reset channel with faithful density
reference, not a scalar model pretending to be a quantum state. -/
theorem universal_envelope_sharp (V:ℝ) (hV:V∈Ico (0:ℝ) 2) :
    ∃ (C:Channel (Fin 2) (Fin 2×Fin 2)) (τ ρ:Density (Fin 2)),
      τ.Faithful∧Fixes C τ∧Delta C τ ρ=V∧Sigma C τ ρ=TraceEntropy.Universal.L V := by
  obtain ⟨q,hq,hx,hL⟩:=binary_reference_for_distance V hV
  let hqc : q∈Icc (0:ℝ) 1:=⟨hq.1.le,hq.2.le⟩
  let C:=binaryReset q hqc
  let τ:=binDensity q hqc
  let ρ:=binDensity (q+V/2) hx
  refine ⟨C,τ,ρ,binFaithful q hq,binaryReset_fixes q hqc,?_,?_⟩
  · unfold Delta C τ ρ
    rw [binaryReset_state,bin_distance,bin_distance]
    simp [abs_of_nonneg (by linarith [hV.1]:0≤V/2)] <;> ring
  · unfold Sigma C τ ρ
    rw [binaryReset_state,relativeEntropy_self,sub_zero,bin_entropy _ _ hx hq,←hL]

end TraceEntropy.Quantum

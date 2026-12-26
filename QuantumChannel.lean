module
public import TraceNormV2ExplicitProofAux
public import QuantumSpectral
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.Deriv.Basic
@[expose] public section

open Matrix Finset Set
open scoped BigOperators ComplexConjugate ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A finite-dimensional channel is specified by actual finite Kraus
matrices with an exact trace-preserving sum. This is a concrete CPTP
representation, not an assumption of entropy monotonicity or recovery. -/
structure Channel (I E : Type*) [Fintype I] [DecidableEq I] [Fintype E] where
  K : E → QMat I
  krausTP : ∑ e, (K e)ᴴ*K e = 1

namespace Channel
variable (C : Channel I E)

def apply (A:QMat I) : QMat I := ∑ e,C.K e*A*(C.K e)ᴴ

def adjoint (A:QMat I) : QMat I := ∑ e,(C.K e)ᴴ*A*C.K e

@[simp] theorem apply_zero : C.apply 0=0 := by simp [apply]
@[simp] theorem apply_add (A B:QMat I) : C.apply (A+B)=C.apply A+C.apply B := by
  simp [apply,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
@[simp] theorem apply_sub (A B:QMat I) : C.apply (A-B)=C.apply A-C.apply B := by
  simp [apply,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]
@[simp] theorem apply_smul (c:ℂ) (A:QMat I) : C.apply (c • A)=c • C.apply A := by
  simp [apply,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

@[simp] theorem adjoint_zero : C.adjoint 0=0 := by simp [adjoint]
@[simp] theorem adjoint_add (A B:QMat I) : C.adjoint (A+B)=C.adjoint A+C.adjoint B := by
  simp [adjoint,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
@[simp] theorem adjoint_sub (A B:QMat I) : C.adjoint (A-B)=C.adjoint A-C.adjoint B := by
  simp [adjoint,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]
@[simp] theorem adjoint_smul (c:ℂ) (A:QMat I) : C.adjoint (c • A)=c • C.adjoint A := by
  simp [adjoint,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem apply_psd (A:QMat I) (hA:A.PosSemidef) : (C.apply A).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro e he
  exact hA.mul_mul_conjTranspose_same (C.K e)

theorem adjoint_psd (A:QMat I) (hA:A.PosSemidef) : (C.adjoint A).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro e he
  exact hA.conjTranspose_mul_mul_same (C.K e)

@[simp] theorem adjoint_one : C.adjoint 1=1 := by
  simpa [adjoint] using C.krausTP

theorem apply_trace (A:QMat I) : (C.apply A).trace=A.trace := by
  unfold apply
  rw [Matrix.trace_sum]
  calc
    ∑ e,(C.K e*A*(C.K e)ᴴ).trace = ∑ e,((C.K e)ᴴ*C.K e*A).trace := by
      apply Finset.sum_congr rfl
      intro e he
      exact Matrix.trace_mul_cycle (C.K e) A (C.K e)ᴴ
    _ = ((∑ e,(C.K e)ᴴ*C.K e)*A).trace := by
      rw [Matrix.sum_mul,Matrix.trace_sum]
    _ = A.trace := by rw [C.krausTP,one_mul]

theorem trace_dual (A B:QMat I) : (C.apply A*B).trace=(A*C.adjoint B).trace := by
  unfold apply adjoint
  rw [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro e he
  calc
    (C.K e*A*(C.K e)ᴴ*B).trace = (C.K e*(A*((C.K e)ᴴ*B))).trace := by noncomm_ring
    _=(A*((C.K e)ᴴ*B)*C.K e).trace := Matrix.trace_mul_comm _ _
    _=(A*((C.K e)ᴴ*B*C.K e)).trace := by noncomm_ring

def lin : QMat I→ₗ[ℂ] QMat I where
  toFun := C.apply
  map_add' := C.apply_add
  map_smul' := C.apply_smul

def adjLin : QMat I→ₗ[ℂ] QMat I where
  toFun := C.adjoint
  map_add' := C.adjoint_add
  map_smul' := C.adjoint_smul

/-- Kraus action on density matrices by actual positivity and trace laws. -/
def state (ρ:Density I) : Density I := ⟨C.apply ρ.mat,C.apply_psd _ ρ.psd,by rw [C.apply_trace,ρ.trace_one]⟩

/-- The finite Stinespring isometry is reconstructed from the Kraus entries. -/
def V : Matrix (I×E) I ℂ := fun p j => C.K p.2 p.1 j

def lift (A:QMat I) : QMat (I×E) := fun p q => if p.2=q.2 then A p.1 q.1 else 0

theorem VstarV : C.Vᴴ*C.V=1 := by
  calc
    C.Vᴴ*C.V=∑ e,(C.K e)ᴴ*C.K e := by
      ext i j
      simp [V,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    _=1 := C.krausTP

@[simp] theorem lift_zero : lift (0:QMat I) = (0:QMat (I×E)) := by ext i j; simp [lift]
@[simp] theorem lift_one : lift (1:QMat I) = (1:QMat (I×E)) := by
  ext i j
  rcases i with ⟨i,e⟩; rcases j with ⟨j,f⟩
  by_cases h:e=f <;> by_cases hij:i=j <;> simp [lift,h,hij,Matrix.one_apply,Prod.ext_iff]

theorem lift_add (A B:QMat I) : (lift (A+B):QMat (I×E))=lift A+lift B := by ext i j; by_cases h:i.2=j.2 <;> simp [lift,h]
theorem lift_smul (c:ℂ) (A:QMat I) : (lift (c • A):QMat (I×E))=c • lift A := by
  ext i j; by_cases h:i.2=j.2 <;> simp [lift,h]
theorem lift_star (A:QMat I) : (lift A:QMat (I×E))ᴴ=lift Aᴴ := by
  ext i j; by_cases h:i.2=j.2 <;> simp [lift,h,eq_comm,Matrix.conjTranspose_apply]

theorem lift_mul (A B:QMat I) : (lift (A*B):QMat (I×E))=lift A * lift B := by
  ext ⟨i,e⟩ ⟨j,f⟩
  simp only [lift,Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases h:e=f
  · subst f
    simp only [if_pos rfl]
    apply Finset.sum_congr rfl
    intro k hk
    symm
    rw [Finset.sum_eq_single e]
    · simp
    · intro l hl hne
      simp [hne,Ne.symm hne]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    apply Finset.sum_eq_zero
    intro l hl
    by_cases h1:e=l
    · have h2 : l≠f := fun h2=>h (h1.trans h2)
      simp [h1,h2]
    · simp [h1]

/-- A lifted observable acts on each Kraus block independently. -/
theorem liftV_apply (A:QMat I) (i j:I) (e:E) :
    ((lift A:QMat (I×E))*C.V) (i,e) j=(A*C.K e) i j := by
  simp only [V,lift,Matrix.mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_eq_single e]
  · simp
  · intro l hl hne
    simp [Ne.symm hne]
  · simp

/-- The lifted observable and the Kraus adjoint are exactly the same. -/
theorem V_lift (A:QMat I) : C.Vᴴ * (lift A:QMat (I×E)) * C.V = C.adjoint A := by
  ext i j
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [liftV_apply,Matrix.conjTranspose_apply,V]
  unfold adjoint
  simp only [Matrix.sum_apply]
  calc
    (∑ k:I,∑ e:E,star (C.K e k i)*(A*C.K e) k j)
        =∑ e:E,∑ k:I,star (C.K e k i)*(A*C.K e) k j:=Finset.sum_comm
    _=∑ e:E,((C.K e)ᴴ*A*C.K e) i j:=by
      apply Finset.sum_congr rfl
      intro e he
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]

end Channel

/-- The positive trace-preserving maps used for the trace-norm contraction
lemma. Both the given Kraus channel and the averaged rotated Petz map will
instantiate this interface by actual constructions. No entropy/recovery
axiom or norm-contraction assumption is a field. -/
structure PositiveTP (I : Type*) [Fintype I] [DecidableEq I] where
  lin : QMat I→ₗ[ℂ] QMat I
  positive : ∀ A, A.PosSemidef → (lin A).PosSemidef
  trace_preserving : ∀ A, (lin A).trace=A.trace

namespace Channel
variable (C:Channel I E)
def positiveTP : PositiveTP I := ⟨C.lin,C.apply_psd,C.apply_trace⟩
end Channel

namespace PositiveTP
variable (F : PositiveTP I)

theorem map_hermitian (A : QMat I) (ha:A.IsHermitian) : (F.lin A).IsHermitian := by
  have h := part_psd A ha
  have h1 := F.positive _ h.1
  have h2 := F.positive _ h.2
  rw [←part_diff A ha,map_sub]
  exact h1.isHermitian.sub h2.isHermitian

theorem map_rt (A:QMat I) : rt (F.lin A)=rt A := congrArg Complex.re (F.trace_preserving A)

def state (ρ : Density I) : Density I := ⟨F.lin ρ.mat,F.positive _ ρ.psd,by rw [F.trace_preserving,ρ.trace_one]⟩

/-- Trace contraction is proved from positivity and trace preservation,
using the exact Helstrom effect, not assumed for the recovery map. -/
theorem traceNorm_contract (A : QMat I) (ha:A.IsHermitian) (ht:rt A=0) :
    traceNorm (F.lin A) (F.map_hermitian A ha) ≤ traceNorm A ha := by
  let B:=F.lin A
  let hb:=F.map_hermitian A ha
  let P:=helstrom B hb
  have hbt : rt B=0 := (F.map_rt A).trans ht
  have hp := helstrom_effect B hb
  have hpos := part_psd A ha
  have hpp := F.positive _ hpos.1
  have hpn := F.positive _ hpos.2
  have h1 := effect_expect_bounds P (F.lin (positivePart A ha)) hp hpp
  have h2 := effect_expect_bounds P (F.lin (negativePart A ha)) hp hpn
  have h := helstrom_exact B hb hbt
  change rt (P*F.lin A)=traceNorm (F.lin A) (F.map_hermitian A ha)/2 at h
  have hc : rt (P*F.lin A) = rt (P*F.lin (positivePart A ha))-rt (P*F.lin (negativePart A ha)) := by
    conv_lhs => rw [←part_diff A ha,map_sub,Matrix.mul_sub,rt_sub]
  rw [F.map_rt] at h1
  linarith [h,hc,h1.2,h2.1,traceNorm_trace_zero A ha ht]
end PositiveTP

/-- Triangle for Hermitian traceless displacements, exactly the domain
needed in trace-norm loss. -/
theorem traceNorm_triangle (A B:QMat I) (ha:A.IsHermitian) (hb:B.IsHermitian)
    (hta:rt A=0) (htb:rt B=0) :
    traceNorm (A+B) (ha.add hb) ≤ traceNorm A ha + traceNorm B hb := by
  let H:=ha.add hb
  let P:=helstrom (A+B) H
  have ht : rt (A+B)=0 := by simp [hta,htb]
  have hp := helstrom_effect (A+B) H
  have he := helstrom_exact (A+B) H ht
  have h1 := effect_trace_upper A P ha hta hp
  have h2 := effect_trace_upper B P hb htb hp
  change rt (P*(A+B))=traceNorm (A+B) H/2 at he
  rw [Matrix.mul_add,rt_add] at he
  linarith

/-- Distances, loss and relative-entropy production of the literal paper. -/
def distance (ρ σ:Density I) : ℝ := traceNorm (ρ.mat-σ.mat) (ρ.matHermitianCertificate.sub σ.matHermitianCertificate)

theorem distance_nonneg (ρ σ:Density I) : 0≤distance ρ σ := traceNorm_nonneg _ _

theorem distance_triangle (ρ σ ω:Density I) : distance ρ σ≤distance ρ ω+distance ω σ := by
  have h1 := ρ.psd.isHermitian.sub ω.psd.isHermitian
  have h2 := ω.psd.isHermitian.sub σ.psd.isHermitian
  have ht1 : rt (ρ.mat-ω.mat)=0 := by simp
  have ht2 : rt (ω.mat-σ.mat)=0 := by simp
  have h:=traceNorm_triangle (ρ.mat-ω.mat) (ω.mat-σ.mat) h1 h2 ht1 ht2
  have he : (ρ.mat-ω.mat)+(ω.mat-σ.mat)=ρ.mat-σ.mat := by abel
  simpa only [distance,he] using h

theorem distance_contract (F:PositiveTP I) (ρ σ : Density I) :
    distance (F.state ρ) (F.state σ)≤distance ρ σ := by
  have ht : rt (ρ.mat-σ.mat)=0 := by simp
  have h := F.traceNorm_contract (ρ.mat-σ.mat) (ρ.psd.isHermitian.sub σ.psd.isHermitian) ht
  simpa only [distance,PositiveTP.state,map_sub] using h

def Delta (C:Channel I E) (τ ρ:Density I) : ℝ := distance ρ τ-distance (C.state ρ) τ

def Sigma (C:Channel I E) (τ ρ:Density I) : ℝ := relativeEntropy ρ τ-relativeEntropy (C.state ρ) τ

def Fixes (C:Channel I E) (τ:Density I) : Prop := C.apply τ.mat=τ.mat

theorem fixed_state (C:Channel I E) (τ:Density I) (h:Fixes C τ) : C.state τ=τ := by
  cases τ
  simp only [Fixes,Channel.state,Density.mk.injEq] at h ⊢
  exact h

theorem Delta_nonneg (C:Channel I E) (τ ρ:Density I) (h:Fixes C τ) : 0≤Delta C τ ρ := by
  have hc:=distance_contract C.positiveTP ρ τ
  have hfix: C.positiveTP.state τ=τ := fixed_state C τ h
  rw [hfix] at hc
  exact sub_nonneg.mpr hc

/-- Paper Definition (2), with the prescribed empty admissible set value. -/
def coefficientSet (C:Channel I E) (τ:Density I) : Set ℝ :=
  {v | v=0 ∨ ∃ ρ:Density I,0<Sigma C τ ρ ∧ v=(Delta C τ ρ)^2/(2*Sigma C τ ρ)}

def coefficient (C:Channel I E) (τ:Density I) : ℝ := sSup (coefficientSet C τ)

end TraceEntropy.Quantum

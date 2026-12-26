module
public import TraceNormV2ExplicitProofAux
public import QuantumTangentCoefficient
public import QuantumUnitalTangent
public import CompositionCore
@[expose] public section

open Matrix Set Finset
open scoped BigOperators ComplexConjugate ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I E F:Type*} [Fintype I] [DecidableEq I]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

def composeK (C:Channel I E) (D:Channel I F) (e:E×F):QMat I:=D.K e.2*C.K e.1

theorem composeK_tp (C:Channel I E) (D:Channel I F) :
    ∑ e:E×F,(composeK C D e)ᴴ*composeK C D e=(1:QMat I):=by
  unfold composeK
  rw [Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_mul]
  have he (e:E): (∑ f:F,((C.K e)ᴴ*(D.K f)ᴴ)*(D.K f*C.K e))=
    (C.K e)ᴴ*C.K e:=by
    calc
      _=∑ f:F,(C.K e)ᴴ*((D.K f)ᴴ*D.K f)*C.K e:=by
        apply Finset.sum_congr rfl
        intro f hf;noncomm_ring
      _=(C.K e)ᴴ*(∑ f:F,(D.K f)ᴴ*D.K f)*C.K e:=by rw [Matrix.mul_sum,Matrix.sum_mul]
      _=_:=by rw [D.krausTP,mul_one]
  simp_rw [he]
  exact C.krausTP

def composeChannel (C:Channel I E) (D:Channel I F):Channel I (E×F):=
  ⟨composeK C D,composeK_tp C D⟩

theorem composeChannel_apply (C:Channel I E) (D:Channel I F) (A:QMat I) :
    (composeChannel C D).apply A=D.apply (C.apply A):=by
  change (∑ e:E×F,(D.K e.2*C.K e.1)*A*(D.K e.2*C.K e.1)ᴴ)=
    ∑ f:F,D.K f*(∑ e:E,C.K e*A*(C.K e)ᴴ)*(D.K f)ᴴ
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul]
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro e he
  noncomm_ring

theorem composeChannel_state (C:Channel I E) (D:Channel I F) (ρ:Density I) :
    (composeChannel C D).state ρ=D.state (C.state ρ):=by
  exact density_eq_of_mat (composeChannel_apply C D ρ.mat)

theorem composeChannel_fixed (C:Channel I E) (D:Channel I F) (τ:Density I)
    (hC:Fixes C τ) (hD:Fixes D τ):Fixes (composeChannel C D) τ:=by
  unfold Fixes at *
  rw [composeChannel_apply,hC,hD]

theorem physical_loss_telescope (C:Channel I E) (D:Channel I F) (τ ρ:Density I) :
    Delta (composeChannel C D) τ ρ=Delta C τ ρ+Delta D τ (C.state ρ) ∧
    Sigma (composeChannel C D) τ ρ=Sigma C τ ρ+Sigma D τ (C.state ρ):=by
  unfold Delta Sigma
  rw [composeChannel_state]
  constructor <;> ring

/-- Paper equation (69) on actual finite Kraus channels and their literal
common fixed density. Generic coefficient control is instantiated by the
proved recovery inequality, not assumed. -/
theorem physical_coefficient_composition (C:Channel I E) (D:Channel I F) (τ:Density I)
    (hC:Fixes C τ) (hD:Fixes D τ) (hτ:τ.Faithful):
    coefficient (composeChannel C D) τ≤min 1 (coefficient C τ+coefficient D τ):=by
  let CD:=composeChannel C D
  have hCD:=composeChannel_fixed C D τ hC hD
  have hCc:=coefficient_nonneg_le_one C τ hC hτ
  have hDc:=coefficient_nonneg_le_one D τ hD hτ
  have hCDc:=coefficient_nonneg_le_one CD τ hCD hτ
  apply le_min hCDc.2
  have hN:(coefficientSet CD τ).Nonempty:=⟨0,Or.inl rfl⟩
  apply csSup_le hN
  rintro v (rfl|⟨ρ,hρ,rfl⟩)
  · exact add_nonneg hCc.1 hDc.1
  · apply (div_le_iff₀ (by positivity)).2
    rw [(physical_loss_telescope C D τ ρ).1,(physical_loss_telescope C D τ ρ).2]
    have hPC:0≤Sigma C τ ρ:=by nlinarith [universal_coefficient_bound C τ ρ hC hτ,sq_nonneg (Delta C τ ρ)]
    have hPD:0≤Sigma D τ (C.state ρ):=by nlinarith [universal_coefficient_bound D τ (C.state ρ) hD hτ,sq_nonneg (Delta D τ (C.state ρ))]
    have h:=TraceEntropy.Composition.weighted_loss_sum (Delta C τ ρ) (Delta D τ (C.state ρ))
      (Sigma C τ ρ) (Sigma D τ (C.state ρ)) (coefficient C τ) (coefficient D τ)
      hPC hPD hCc.1 hDc.1 (coefficient_controls C τ ρ hC hτ) (coefficient_controls D τ (C.state ρ) hD hτ)
    convert h using 1 <;> ring

theorem bExtract_bLin (x:BlochVec):bExtract (bLin x)=x:=by
  unfold bLin b0
  rw [bExtract_sub,bExtract_bMat,bExtract_bMat,sub_zero]

theorem composed_bloch_map (C:Channel (Fin 2) E) (D:Channel (Fin 2) F)
    (hC:Fixes C maximallyMixed) (hD:Fixes D maximallyMixed):
    blochT (composeChannel C D)=(blochT D).comp (blochT C):=by
  apply LinearMap.ext
  intro x
  change bExtract ((composeChannel C D).apply (bLin x))=blochT D (blochT C x)
  rw [composeChannel_apply,show C.apply (bLin x)=bLin (blochT C x) from bLin_map C hC x]
  rfl

theorem leastSingular_scaling (C:Channel (Fin 2) E) (x:BlochVec):
    leastSingular C*bNorm x≤bNorm (blochT C x):=by
  by_cases hz:bNorm x=0
  · simp [hz,bNorm_nonneg]
  have hp:0<bNorm x:=lt_of_le_of_ne (bNorm_nonneg x) (Ne.symm hz)
  obtain ⟨n,hn,he⟩:=bVector_normalized x hp
  obtain ⟨m,hm,hmin,hforall⟩:=leastSingular_attained C
  have hi:=hforall n hn
  have hscale:bNorm (blochT C x)=bNorm x*bNorm (blochT C n):=by
    calc
      _=bNorm (blochT C (bNorm x • n)):=congrArg (fun y=>bNorm (blochT C y)) he
      _=_:=by rw [LinearMap.map_smul,bNorm_smul,abs_of_pos hp]
  rw [hscale,mul_comm (leastSingular C)]
  exact mul_le_mul_of_nonneg_left hi hp.le

theorem physical_leastSingular_composition (C:Channel (Fin 2) E) (D:Channel (Fin 2) F)
    (hC:Fixes C maximallyMixed) (hD:Fixes D maximallyMixed):
    leastSingular C*leastSingular D≤leastSingular (composeChannel C D):=by
  obtain ⟨x,hx,hmin,_⟩:=leastSingular_attained (composeChannel C D)
  have hn:bNorm x=1:=hx
  have hCx:=leastSingular_scaling C x
  rw [hn,mul_one] at hCx
  have hDx:=leastSingular_scaling D (blochT C x)
  rw [←hmin,composed_bloch_map C D hC hD,LinearMap.comp_apply]
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hCx (leastSingular_mem D hD).1).trans hDx

/-- Paper equation (70), with the actual composition channel and
computed least-singular behavior, not independent assumed multipliers. -/
theorem physical_unital_composition (C:Channel (Fin 2) E) (D:Channel (Fin 2) F)
    (hC:Fixes C maximallyMixed) (hD:Fixes D maximallyMixed):
    coefficient (composeChannel C D) maximallyMixed≤
      (coefficient C maximallyMixed+coefficient D maximallyMixed)/
        (1+coefficient C maximallyMixed*coefficient D maximallyMixed):=by
  rw [unital_coefficient (composeChannel C D) (composeChannel_fixed C D maximallyMixed hC hD),
    unital_coefficient C hC,unital_coefficient D hD]
  exact TraceEntropy.Composition.unital_composition_bound (leastSingular C) (leastSingular D)
    (leastSingular (composeChannel C D)) (leastSingular_mem C hC).1 (leastSingular_mem D hD).1
    (physical_leastSingular_composition C D hC hD)

end TraceEntropy.Quantum

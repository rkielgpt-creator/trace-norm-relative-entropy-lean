module
public import TraceNormV2ExplicitProofAux
public import PottsSelection
public import ClassicalCore
@[expose] public section

open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary
open TraceEntropy.Classical

noncomputable section
namespace TraceEntropy.Potts
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M:Mixture ι)
variable {α:Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Literal joint output entry (35), including the revealed flag j. -/
def flaggedEntry (x:α) (o:ι×α):ℝ:=
  M.w o.1*(M.ρ o.1*(if x=o.2 then 1 else 0)+(1-M.ρ o.1)*uniform α)

theorem flaggedEntry_nonneg (x:α) (o:ι×α):
    0≤M.flaggedEntry x o:=by
  unfold flaggedEntry
  apply mul_nonneg (M.w_pos o.1).le
  apply add_nonneg
  · apply mul_nonneg (M.ρ_nonneg o.1)
    split_ifs <;> norm_num
  · exact mul_nonneg (sub_nonneg.mpr (M.ρ_le o.1)) (uniform_pos (α:=α)).le

theorem flaggedEntry_rowSum (x:α):
    ∑ o:ι×α,M.flaggedEntry x o=1:=by
  rw [Fintype.sum_prod_type]
  have he (j:ι):(∑ y:α,M.flaggedEntry x (j,y))=M.w j:=by
    change (∑ y:α,M.w j*(M.ρ j*(if x=y then (1:ℝ) else 0)+(1-M.ρ j)*uniform α))=M.w j
    rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
    have hI:(∑ y:α,if x=y then (1:ℝ) else 0)=1:=by simp
    have hU:(∑ _y:α,(1-M.ρ j)*uniform α)=1-M.ρ j:=by
      rw [←Finset.mul_sum,sum_uniform,mul_one]
    rw [hI,hU]
    ring
  simp_rw [he]
  exact M.w_sum

theorem flagged_joint_out (p:α→ℝ) (hp:probLaw p) (j:ι) (y:α):
    ∑ x,p x*M.flaggedEntry x (j,y)=M.w j*M.pottsOutput j p y:=by
  calc
    _=M.w j*(∑ x:α,(M.ρ j*(if x=y then p x else 0)+
        (1-M.ρ j)*uniform α*p x)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h:x=y <;> simp [flaggedEntry,h] <;> ring
    _=_:=by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hp.2]
      simp [pottsOutput,mul_comm,mul_assoc]

theorem uniform_probLaw : probLaw (fun _ : α=>uniform α):=by
  exact ⟨fun _=>(uniform_pos (α:=α)).le,sum_uniform⟩

theorem pottsOutput_uniform (j:ι) (y:α):
    M.pottsOutput j (fun _ : α=>uniform α) y=uniform α:=by
  unfold pottsOutput
  ring

/-- The actual finite stochastic channel on the complete revealed
joint alphabet ι×α, with uniform faithful input reference. -/
def flaggedChannel (α:Type*) [Fintype α] [DecidableEq α] [Nonempty α]:
    FixedChannel α (ι×α) where
  K:=M.flaggedEntry
  K_nonneg:=M.flaggedEntry_nonneg
  row_sum:=M.flaggedEntry_rowSum
  μ:=fun _=>uniform α
  μ_pos:=fun _=>uniform_pos
  μ_sum:=sum_uniform
  output_support:=by
    intro o
    rw [M.flagged_joint_out (fun _=>uniform α) uniform_probLaw o.1 o.2,
      M.pottsOutput_uniform]
    exact mul_pos (M.w_pos o.1) uniform_pos

theorem flagged_channel_out (p:α→ℝ) (hp:probLaw p) (j:ι) (y:α):
    (M.flaggedChannel α).out p (j,y)=M.w j*M.pottsOutput j p y:=
  M.flagged_joint_out p hp j y

theorem flagged_channel_ν (j:ι) (y:α):
    (M.flaggedChannel α).ν (j,y)=M.w j*uniform α:=by
  change (M.flaggedChannel α).out (fun _=>uniform α) (j,y)=M.w j*uniform α
  rw [M.flagged_channel_out _ uniform_probLaw j y]
  exact congrArg (M.w j*·) (M.pottsOutput_uniform j y)

/-- Equation (37) is exact for the actual revealed joint alphabet:
the reference and input outputs carry the same flag masses, so
both trace-distance and relative entropy split with the flag weights. -/
theorem actual_flagged_channel_losses (p:α→ℝ) (hp:probLaw p):
    (M.flaggedChannel α).Delta p=M.decrement p∧
    (M.flaggedChannel α).Sigma p=M.entropy p:=by
  constructor
  · unfold FixedChannel.Delta decrement
    change (∑ x,|p x-uniform α|)-(∑ o:ι×α,
      |(M.flaggedChannel α).out p o-(M.flaggedChannel α).ν o|)=_
    rw [Fintype.sum_prod_type]
    simp_rw [M.flagged_channel_out p hp,M.flagged_channel_ν,←mul_sub,
      abs_mul,abs_of_pos (M.w_pos _),←Finset.mul_sum]
  · unfold FixedChannel.Sigma entropy
    change (∑ x,rel (p x) (uniform α))-(∑ o:ι×α,
      rel ((M.flaggedChannel α).out p o) ((M.flaggedChannel α).ν o))=_
    rw [Fintype.sum_prod_type]
    simp_rw [M.flagged_channel_out p hp,M.flagged_channel_ν,
      rel_mul _ _ _ (M.w_pos _) (uniform_pos (α:=α)),←Finset.mul_sum]

end Mixture
end TraceEntropy.Potts

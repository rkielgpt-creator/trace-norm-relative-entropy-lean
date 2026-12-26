module
public import TraceNormV2ExplicitProofAux
public import PottsActualFlagCore
public import PottsZeroFrontier
public import ClassicalCone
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

/-- The revealed joint channel has exactly the coefficient optimized
in Theorem 5.2: the actual law set and both losses agree, including the
zero convention, and the existing optimal-ratio result supplies the
positive least upper bound. -/
theorem actual_flagged_channel_coefficient (hn:2≤Fintype.card α):
    (M.flaggedChannel α).coefficient=M.coefficient α:=by
  let F:=M.flaggedChannel α
  let S:Set ℝ:={v:ℝ|∃ p:α→ℝ,M.admissible p∧v=M.actualRatio p}
  have he:F.ratioValues=insert 0 S:=by
    ext v
    unfold FixedChannel.ratioValues S
    constructor
    · rintro (rfl|⟨p,hp,hS,rfl⟩)
      · exact Or.inl rfl
      have h:=M.actual_flagged_channel_losses p hp
      refine Or.inr ⟨p,⟨hp,?_⟩,?_⟩
      · rw [←h.2];exact hS
      · unfold FixedChannel.actualRatio actualRatio
        rw [h.1,h.2]
    · rintro (rfl|⟨p,hp,rfl⟩)
      · exact Or.inl rfl
      have h:=M.actual_flagged_channel_losses p hp.1
      refine Or.inr ⟨p,hp.1,?_,?_⟩
      · rw [h.2];exact hp.2
      · unfold FixedChannel.actualRatio actualRatio
        rw [h.1,h.2]
  obtain ⟨z,hz,hcoef,_,hmin⟩:=M.central_coefficient (α:=α) hn
  have ha:central α∈Ioo (0:ℝ) 1:=
    ⟨(central_mem (α:=α) hn).1,by linarith [(central_mem (α:=α) hn).2]⟩
  have hq:0<M.Q (central α) z:=M.Q_pos _ _ ha ⟨by linarith [ha.1,hz.1],hz.2.le⟩
  have hp:0≤2*M.β^2/M.Q (central α) z:=by positivity
  have hS:IsLUB S (2*M.β^2/M.Q (central α) z):=
    M.central_ratio_isLUB hn z hz hmin
  have hS0:IsLUB (insert 0 S) (2*M.β^2/M.Q (central α) z):=by
    refine ⟨?_,?_⟩
    · rintro x (rfl|hx)
      · exact hp
      · exact hS.1 hx
    · intro u hu
      exact hS.2 (fun r hr=>hu (Or.inr hr))
  change sSup F.ratioValues=M.coefficient α
  rw [he,hcoef]
  exact hS0.csSup_eq ⟨0,Or.inl rfl⟩

/-- Literal actual-channel version of displayed (40), including all
feasible decrements and the complete minimizer characterization. -/
theorem actual_flagged_frontier (hn:2≤Fintype.card α) (δ:ℝ)
    (hδ:δ∈Icc (0:ℝ) (2*M.β*(1-uniform α))):
    ∃ A:Finset α,eligible A (δ/(2*M.β))∧
      (∀ B:Finset α,eligible B (δ/(2*M.β))→M.G (fraction A) (δ/(2*M.β))≤M.G (fraction B) (δ/(2*M.β)))∧
      FixedChannel.Law (chamberLaw A (δ/(2*M.β)))∧(M.flaggedChannel α).Delta (chamberLaw A (δ/(2*M.β)))=δ∧
      (M.flaggedChannel α).Sigma (chamberLaw A (δ/(2*M.β)))=M.G (fraction A) (δ/(2*M.β))∧
      (∀ p:α→ℝ,FixedChannel.Law p→(M.flaggedChannel α).Delta p=δ→(M.flaggedChannel α).Sigma (chamberLaw A (δ/(2*M.β)))≤(M.flaggedChannel α).Sigma p)∧
      (∀ p:α→ℝ,FixedChannel.Law p→(M.flaggedChannel α).Delta p=δ→
        (∀ q:α→ℝ,FixedChannel.Law q→(M.flaggedChannel α).Delta q=δ→(M.flaggedChannel α).Sigma p≤(M.flaggedChannel α).Sigma q)→
        ∃ B:Finset α,eligible B (δ/(2*M.β))∧p=chamberLaw B (δ/(2*M.β))∧
          ∀ C:Finset α,eligible C (δ/(2*M.β))→M.G (fraction B) (δ/(2*M.β))≤M.G (fraction C) (δ/(2*M.β))):=by
  obtain ⟨A,hA,hmin,hpr,hD,hE,hglobal,hall⟩:=M.frontier_complete_all_decrements hn δ hδ
  have h:=M.actual_flagged_channel_losses (chamberLaw A (δ/(2*M.β))) hpr
  refine ⟨A,hA,hmin,hpr,h.1.trans hD,h.2.trans hE,?_,?_⟩
  · intro p hp hd
    have hp' := M.actual_flagged_channel_losses p hp
    rw [h.2,hp'.2]
    exact hglobal p hp (hp'.1.symm.trans hd)
  · intro p hp hd hopt
    have hp' := M.actual_flagged_channel_losses p hp
    refine hall p hp (hp'.1.symm.trans hd) ?_
    intro q hq hdq
    have hq' := M.actual_flagged_channel_losses q hq
    rw [←hp'.2,←hq'.2]
    exact hopt q hq (hq'.1.trans hdq)

end Mixture
end TraceEntropy.Potts

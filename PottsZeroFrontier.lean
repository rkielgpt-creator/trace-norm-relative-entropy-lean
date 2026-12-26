module
public import TraceNormV2ExplicitProofAux
public import PottsConsequences
@[expose] public section

open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary

noncomputable section
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M : Mixture ι)
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- The zero-decrement endpoint of the exact flagged-Potts frontier:
the uniform law is the unique feasible law, its entropy deficit is zero,
and every admissible two-level branch agrees with it. -/
theorem zero_frontier_exact (hn : 2≤Fintype.card α) :
    ∃ A : Finset α, eligible A 0 ∧ probLaw (chamberLaw A 0) ∧
      M.decrement (chamberLaw A 0)=0 ∧ M.entropy (chamberLaw A 0)=0 ∧
      (∀ B : Finset α, eligible B 0→M.G (fraction B) 0=0) ∧
      (∀ p:α→ℝ, probLaw p→M.decrement p=0→p=chamberLaw A 0 ∧ M.entropy p=0) := by
  have hn' : (2:ℝ)≤Fintype.card α := by exact_mod_cast hn
  have hq : 0<(Fintype.card α:ℝ) := by positivity
  have hu : uniform α≤1 := by
    unfold uniform
    exact (div_le_iff₀ hq).2 (by linarith)
  obtain ⟨A,hA⟩:=feasible_t_exists hn (0:ℝ) (sub_nonneg.mpr hu)
  have hpoint : ∀ (B:Finset α) (i:α), chamberLaw B 0 i=uniform α := by
    intro B i
    simp [chamberLaw]
  have hpr : probLaw (chamberLaw A 0) :=
    chamberLaw_prob A hA.1 hA.2.1 0 ⟨le_rfl,hA.2.2.2⟩
  have hD : M.decrement (chamberLaw A 0)=0 := by
    rw [M.decrement_formula]
    simp [hpoint]
  have hE : M.entropy (chamberLaw A 0)=0 :=
    M.entropy_uniform _ (hpoint A)
  refine ⟨A,hA,hpr,hD,hE,?_,?_⟩
  · intro B hB
    rw [←M.chamber_entropy_value B hB.1 hB.2.1 0]
    exact M.entropy_uniform _ (hpoint B)
  · intro p _ hp
    have hpu:=M.zero_decrement_uniform p hp
    exact ⟨funext (fun i=>(hpu i).trans (hpoint A i).symm),M.entropy_uniform p hpu⟩

/-- Equation (40) and the full minimizer characterization on the entire
closed feasible decrement interval, now including the endpoint δ=0.
The witness attains both the finite branch minimum and the actual finite
probability-law minimum. No optimization claim at zero is supplied as
an assumption. -/
theorem frontier_complete_all_decrements (hn : 2≤Fintype.card α) (δ:ℝ)
    (hδ : δ∈Icc (0:ℝ) (2*M.β*(1-uniform α))) :
    ∃ A:Finset α, eligible A (δ/(2*M.β)) ∧
      (∀ B:Finset α, eligible B (δ/(2*M.β))→
        M.G (fraction A) (δ/(2*M.β))≤M.G (fraction B) (δ/(2*M.β))) ∧
      probLaw (chamberLaw A (δ/(2*M.β))) ∧
      M.decrement (chamberLaw A (δ/(2*M.β)))=δ ∧
      M.entropy (chamberLaw A (δ/(2*M.β)))=M.G (fraction A) (δ/(2*M.β)) ∧
      (∀ p:α→ℝ, probLaw p→M.decrement p=δ→
        M.entropy (chamberLaw A (δ/(2*M.β)))≤M.entropy p) ∧
      (∀ p:α→ℝ, probLaw p→M.decrement p=δ→
        (∀ q:α→ℝ, probLaw q→M.decrement q=δ→M.entropy p≤M.entropy q)→
        ∃ B:Finset α, eligible B (δ/(2*M.β)) ∧
          p=chamberLaw B (δ/(2*M.β)) ∧
          ∀ C:Finset α, eligible C (δ/(2*M.β))→
            M.G (fraction B) (δ/(2*M.β))≤M.G (fraction C) (δ/(2*M.β))) := by
  let t:ℝ:=δ/(2*M.β)
  have hb : 0<2*M.β := mul_pos (by norm_num) M.β_pos
  have ht0 : 0≤t := div_nonneg hδ.1 hb.le
  have ht1 : t≤1-uniform α :=
    (div_le_iff₀ hb).2 (by simpa [mul_comm,mul_left_comm,mul_assoc] using hδ.2)
  have hscale : δ=2*M.β*t := by
    dsimp [t]
    field_simp [M.β_pos.ne'] <;> ring
  change ∃ A:Finset α, eligible A t ∧
      (∀ B:Finset α, eligible B t→M.G (fraction A) t≤M.G (fraction B) t) ∧
      probLaw (chamberLaw A t) ∧ M.decrement (chamberLaw A t)=δ ∧
      M.entropy (chamberLaw A t)=M.G (fraction A) t ∧
      (∀ p:α→ℝ, probLaw p→M.decrement p=δ→M.entropy (chamberLaw A t)≤M.entropy p) ∧
      (∀ p:α→ℝ, probLaw p→M.decrement p=δ→
        (∀ q:α→ℝ, probLaw q→M.decrement q=δ→M.entropy p≤M.entropy q)→
        ∃ B:Finset α, eligible B t ∧ p=chamberLaw B t ∧
          ∀ C:Finset α, eligible C t→M.G (fraction B) t≤M.G (fraction C) t)
  by_cases hz:t=0
  · have hδz : δ=0 := by rw [hscale,hz]; ring
    obtain ⟨A,hA,hpr,hD,hE,hG,hall⟩:=M.zero_frontier_exact hn
    rw [hz,hδz]
    have hmin : ∀ B:Finset α, eligible B 0→M.G (fraction A) 0≤M.G (fraction B) 0 := by
      intro B hB
      rw [hG A hA,hG B hB]
    refine ⟨A,hA,hmin,hpr,hD,by rw [hE,hG A hA],?_,?_⟩
    · intro p hp hdp
      rw [hE,(hall p hp hdp).2]
    · intro p hp hdp _
      exact ⟨A,hA,(hall p hp hdp).1,hmin⟩
  · have ht : 0<t := lt_of_le_of_ne ht0 (Ne.symm hz)
    obtain ⟨A,hA,hmin,hpr,hD,hE,hglobal⟩:=
      M.frontier t ht (feasible_t_exists hn t ht1)
    refine ⟨A,hA,hmin,hpr,hD.trans hscale.symm,hE,?_,?_⟩
    · intro p hp hdp
      exact hglobal p hp (hdp.trans hscale)
    · intro p hp hdp hopt
      exact M.frontier_all_minimizers p hp t ht (hdp.trans hscale)
        (fun q hq hdq=>hopt q hq (hdq.trans hscale.symm))

end Mixture
end TraceEntropy.Potts

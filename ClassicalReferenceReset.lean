module
public import TraceNormV2ExplicitProofAux
public import ClassicalResetSharp
@[expose] public section

open scoped BigOperators
open Finset Set
open TraceEntropy.Binary TraceEntropy.Binary.Experiment

noncomputable section
namespace TraceEntropy.Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
namespace FixedChannel
variable (K:FixedChannel X Y)

/-- Literal paper reset R_μ: every input is sent to the faithful law μ
on its own state space, not merely to a one-symbol output alphabet. -/
def resetToReference : FixedChannel X X where
  K:=fun _ y=>K.μ y
  K_nonneg:=fun _ y=>(K.μ_pos y).le
  row_sum:=fun _=>K.μ_sum
  μ:=K.μ
  μ_pos:=K.μ_pos
  μ_sum:=K.μ_sum
  output_support:=by
    intro y
    rw [←Finset.sum_mul,K.μ_sum,one_mul]
    exact K.μ_pos y

theorem reference_reset_out (p:X→ℝ) (hp:Law p) (y:X):
    K.resetToReference.out p y=K.μ y:=by
  unfold out resetToReference
  rw [←Finset.sum_mul,hp.2,one_mul]

theorem reference_reset_ν (y:X):K.resetToReference.ν y=K.μ y:=
  K.reference_reset_out K.μ K.μ_law y

/-- Exact equality with the one-symbol constant channel for every law,
with both true trace and relative-entropy decrements retained. -/
theorem reference_reset_losses (p:X→ℝ) (hp:Law p):
    K.resetToReference.Delta p=K.reset.Delta p ∧
    K.resetToReference.Sigma p=K.reset.Sigma p:=by
  constructor
  · rw [K.reset_delta p hp]
    unfold Delta
    simp [K.reference_reset_out p hp,K.reference_reset_ν,show K.resetToReference.μ=K.μ from rfl]
  · rw [K.reset_sigma p hp]
    unfold Sigma
    simp [K.reference_reset_out p hp,K.reference_reset_ν,show K.resetToReference.μ=K.μ from rfl,rel]

/-- Equality of the actual coefficient sets, including the zero/
empty-admissible convention. -/
theorem reference_reset_coefficient_eq :
    K.resetToReference.coefficient=K.reset.coefficient:=by
  unfold coefficient
  congr 1
  ext r
  unfold ratioValues
  constructor
  · rintro (rfl|⟨p,hp,hS,rfl⟩)
    · exact Or.inl rfl
    have h:=K.reference_reset_losses p hp
    refine Or.inr ⟨p,hp,?_,?_⟩
    · rw [←h.2];exact hS
    · unfold actualRatio
      rw [h.1,h.2]
  · rintro (rfl|⟨p,hp,hS,rfl⟩)
    · exact Or.inl rfl
    have h:=K.reference_reset_losses p hp
    refine Or.inr ⟨p,hp,?_,?_⟩
    · rw [h.2];exact hS
    · unfold actualRatio
      rw [h.1,h.2]

/-- Section 7 literal reset comparison C(K,μ)≤C(R_μ,μ). -/
theorem literal_reference_reset_extremal :
    K.coefficient≤K.resetToReference.coefficient:=by
  rw [K.reference_reset_coefficient_eq]
  exact K.reset_extremal

/-- The complete two-level equality family can use the actual R_μ,
with arbitrary feasible reference-event mass/decrement and the
published value of binary relative entropy. -/
theorem literal_reference_reset_sharp (A:Finset X) (t:ℝ)
    (ha:0<K.refMass A) (ha':K.refMass A<1)
    (ht:0≤t) (ht':K.refMass A+t≤1):
    Law (K.resetInput A t)∧K.resetToReference.Delta (K.resetInput A t)=2*t∧
      K.resetToReference.Sigma (K.resetInput A t)=binaryKL (K.refMass A) (K.refMass A+t):=by
  have h:=K.resetInput_exact A t ha ha' ht ht'
  have he:=K.reference_reset_losses (K.resetInput A t) h.1
  exact ⟨h.1,he.1.trans h.2.1,he.2.trans h.2.2⟩

end FixedChannel
end TraceEntropy.Classical

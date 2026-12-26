module
public import TraceNormV2ExplicitProofAux
public import ClassicalCone
@[expose] public section

open scoped BigOperators
open Finset Set
open TraceEntropy.Binary

noncomputable section
namespace TraceEntropy.Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
namespace FixedChannel
variable (K : FixedChannel X Y)

/-- The exact linear constraints for the chamber maximum immediately
following equation (55): variables p, the output absolute-value
epigraph v, and the linear objective t. -/
def LinearChamberFeasible (A : Finset X) (t : ℝ) (p : X→ℝ) (v : Y→ℝ) : Prop :=
  Law p ∧ K.Chamber A p ∧
    (∀ y,K.out p y-K.ν y≤v y∧-(K.out p y-K.ν y)≤v y) ∧
    (∑ y,v y)/2-K.massDiff A p+t≤0

theorem linear_chamber_projection (A : Finset X) (t : ℝ) (p : X→ℝ) :
    (∃ v:Y→ℝ,K.LinearChamberFeasible A t p v) ↔ K.ChamberFeasible A t p := by
  constructor
  · rintro ⟨v,hp,hc,hv,hm⟩
    have hv' : ∑ y,|K.out p y-K.ν y|≤∑ y,v y :=
      Finset.sum_le_sum fun y _=>abs_le.mpr ⟨by linarith [(hv y).2],(hv y).1⟩
    exact ⟨hp,hc,by linarith⟩
  · rintro ⟨hp,hc,hm⟩
    let v : Y→ℝ := fun y=>|K.out p y-K.ν y|
    exact ⟨v,hp,hc,fun y=>⟨le_abs_self _,neg_le_abs _⟩,hm⟩

/-- Maximizing the linear objective t under the finite affine constraints
above attains exactly the chamber's tmax in equation (55). -/
theorem linear_tmax_attained (A : Finset X) :
    (∃ (p:X→ℝ) (v:Y→ℝ),K.LinearChamberFeasible A (K.tmax A) p v) ∧
      (∀ (t:ℝ) (p:X→ℝ) (v:Y→ℝ),K.LinearChamberFeasible A t p v→t≤K.tmax A) := by
  refine ⟨?_,?_⟩
  · obtain ⟨p,hp⟩ := (K.chamber_feasible_range A (K.tmax A)).mpr le_rfl
    obtain ⟨v,hv⟩ := (K.linear_chamber_projection A (K.tmax A) p).mpr hp
    exact ⟨p,v,hv⟩
  · intro t p v h
    exact (K.chamber_feasible_range A t).mp ⟨p,(K.linear_chamber_projection A t p).mp ⟨v,h⟩⟩


/-- Literal sparse exponential-cone program of theorem 6.1: a cone is
required only for a nonzero channel entry, and zero entries contribute
nothing to the objective. -/
theorem sparse_cone_program_equivalence (A : Finset X) (t c : ℝ) (p : X→ℝ) :
    (∃ (v:Y→ℝ) (r:X→Y→ℝ),K.LinearChamberFeasible A t p v ∧
      (∀ x y,0<K.K x y→RelentrCone (K.massA p x y) (K.massB p x y) (r x y)) ∧
      (∑ x,∑ y,if 0<K.K x y then r x y else 0)≤c) ↔
      K.ChamberFeasible A t p ∧ K.Sigma p≤c := by
  have hzero (x:X) (y:Y) (h:¬0<K.K x y) : K.K x y=0 :=
    le_antisymm (le_of_not_gt h) (K.K_nonneg x y)
  constructor
  · rintro ⟨v,r,⟨hp,hc,hv,hm⟩,hr,hs⟩
    let r' : X→Y→ℝ := fun x y=>if 0<K.K x y then r x y else 0
    apply (K.cone_program_equivalence A t c p).mp
    refine ⟨v,r',hp,hc,hv,hm,?_,hs⟩
    intro x y
    by_cases h:0<K.K x y
    · simpa [r',h] using hr x y h
    · simp [r',h,RelentrCone,massA,massB,hzero x y h]
  · rintro ⟨⟨hp,hc,hm⟩,hs⟩
    let v : Y→ℝ := fun y=>|K.out p y-K.ν y|
    let r : X→Y→ℝ := fun x y=>rel (K.massA p x y) (K.massB p x y)
    refine ⟨v,r,⟨hp,hc,fun y=>⟨le_abs_self _,neg_le_abs _⟩,hm⟩,?_,?_⟩
    · intro x y _
      exact (relentrCone_iff _ _ _ (K.massA_nonneg p hp x y) (K.massB_nonneg p hp x y)
        (K.no_bad_zero p hp x y)).mpr le_rfl
    · have he : (∑ x,∑ y,if 0<K.K x y then r x y else 0)=K.Sigma p := by
        rw [K.Sigma_perspective p hp]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        by_cases h:0<K.K x y
        · simp [r,h]
        · simp [r,h,rel,massA,massB,hzero x y h]
      rwa [he]

end FixedChannel
end TraceEntropy.Classical

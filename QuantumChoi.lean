module
public import TraceNormV2ExplicitProofAux
public import QuantumChoiCore
public import QuantumEnvelope
@[expose] public section

open Matrix Set Finset
open scoped BigOperators ComplexConjugate ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I:Type} [Fintype I] [DecidableEq I]

/-- Complete positivity plus trace preservation implies an actual channel
without assuming a Kraus representation, and the published universal
recovery envelope applies to its identical linear operation. -/
theorem all_finite_cptp_envelope (L:QMat I→ₗ[ℂ] QMat I) (hCP:CompletePositive L) (hTP:TracePreserving L)
    (τ ρ:Density I) (hτ:τ.Faithful) (hfix:L τ.mat=τ.mat):
    ∃ C:Channel I (I×I),C.lin=L∧Sigma C τ ρ≥TraceEntropy.Universal.L (Delta C τ ρ):=by
  let C:=choiChannel L hCP hTP
  have he:C.lin=L:=choiChannel_lin L hCP hTP
  have hC:Fixes C τ:=by unfold Fixes;change C.lin τ.mat=τ.mat;rw [he,hfix]
  exact ⟨C,he,universal_envelope C τ ρ hC hτ⟩

theorem all_finite_cptp_literal_envelope (L:QMat I→ₗ[ℂ] QMat I) (hCP:CompletePositive L) (hTP:TracePreserving L)
    (τ ρ:Density I) (hτ:τ.Faithful) (hfix:L τ.mat=τ.mat):
    relativeEntropy ρ τ-relativeEntropy (cptpState L hCP hTP ρ) τ≥
      TraceEntropy.Universal.L (distance ρ τ-distance (cptpState L hCP hTP ρ) τ):=by
  let C:=choiChannel L hCP hTP
  have hC:Fixes C τ:=by unfold Fixes;change C.lin τ.mat=τ.mat;rw [choiChannel_lin L hCP hTP,hfix]
  rw [cptpState_eq_kraus]
  exact universal_envelope C τ ρ hC hτ

end TraceEntropy.Quantum

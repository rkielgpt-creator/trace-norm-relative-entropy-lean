module
public import TraceNormV2ExplicitProofAux
public import QuantumBKM
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section

open Matrix Set MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I:Type*} [Fintype I] [DecidableEq I]

/-- The matrix-valued improper integral in the manuscript's equation (6). -/
def bkmOperator (A X:QMat I) (ha:A.IsHermitian) : QMat I :=
  ∫ s:ℝ in Ioi 0,resolvent A ha s*X*resolvent A ha s

theorem bkmOperator_integrable (A X:QMat I) (ha:A.PosDef) :
    IntegrableOn (fun s:ℝ=>resolvent A ha.isHermitian s*X*resolvent A ha.isHermitian s) (Ioi 0) := by
  obtain ⟨μ,hμ,hsp⟩:=faithful_lower_eigenvalue A ha
  have hI:IntegrableOn (fun s=>‖X‖*(1/(s+μ)^2)) (Ioi 0):=
    (reciprocal_power_integrable μ hμ 2 le_rfl).const_mul _
  apply hI.mono'
  · have hc:ContinuousOn (resolvent A ha.isHermitian) (Ioi 0):=
      fun s hs=>(resolvent_hasDerivAt A _ ha s hs.le).continuousAt.continuousWithinAt
    exact ((hc.mul continuousOn_const).mul hc).aestronglyMeasurable measurableSet_Ioi
  rw [ae_restrict_iff' measurableSet_Ioi]
  apply ae_of_all
  intro s hs
  let R:=resolvent A ha.isHermitian s
  have hR:=resolvent_norm_bound A _ μ hμ hsp s hs.le
  have hp:0<μ+s:=add_pos hμ (show 0<s from hs)
  calc
    ‖R*X*R‖≤‖R‖*‖X‖*‖R‖:=norm_mul_le_of_le (norm_mul_le R X) le_rfl
    _≤(μ+s)⁻¹*‖X‖*(μ+s)⁻¹:=by gcongr
    _=_:=by rw [add_comm μ s];field_simp [show s+μ≠0 by linarith [show 0<s from hs]] <;> ring

def leftTraceCLM (X:QMat I) : QMat I→L[ℝ] ℝ :=
  rtCLM.comp (({
    toFun:=fun A=>X*A
    map_add':=by intro A B; exact mul_add X A B
    map_smul':=by
      intro c A
      change X*(c • A)=c • (X*A)
      exact Matrix.mul_smul X c A}:QMat I→ₗ[ℝ]QMat I).toContinuousLinearMap)

/-- Fidelity with the paper's literal matrix integral, including the
justification of commuting its trace-pairing and the Bochner integral. -/
theorem bkm_literal_integral (A X:QMat I) (ha:A.PosDef) :
    bkm A X ha.isHermitian=rt (X*bkmOperator A X ha.isHermitian) := by
  unfold bkm bkmOperator
  have h:=bkmOperator_integrable A X ha
  have H:rt (X*(∫ s:ℝ in Ioi 0,resolvent A ha.isHermitian s*X*resolvent A ha.isHermitian s))=
      ∫ s:ℝ in Ioi 0,rt (X*(resolvent A ha.isHermitian s*X*resolvent A ha.isHermitian s)) :=
    ((leftTraceCLM X).integral_comp_comm h).symm
  rw [H]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  unfold bkmIntegrand
  congr 1 <;> noncomm_ring

end TraceEntropy.Quantum

module
public import TraceNormV2ExplicitProofAux
public import BinaryMaxCorrelationCore
public import BinaryConsequences
@[expose] public section

open scoped BigOperators
open Finset Set

noncomputable section
namespace TraceEntropy.Binary
variable {ι : Type*} [Fintype ι]
namespace Experiment
variable (K : Experiment ι)

theorem squared_correlation_upper (a f0 f1:ℝ) (ha:a∈Ioo (0:ℝ) 1)
    (g:ι→ℝ) (hf:0 < inputVariance a f0 f1) (hg:0<K.outputVariance a g):
    K.squaredCorrelation a f0 f1 g≤K.etaSquared a:=by
  simpa [etaSquared,scoreEnergy] using K.squared_correlation_upper_energy a f0 f1 ha g hf hg

/-- Exact literal equation (33), linking the independently checkable
joint-law covariance core to the existing paper etaSquared expression. -/
theorem actual_squared_maximal_correlation (a:ℝ) (ha:a∈Ioo (0:ℝ) 1):
    K.squaredMaximalCorrelation a=K.etaSquared a:=by
  simpa [etaSquared,scoreEnergy] using K.actual_squared_maximal_correlation_energy a ha

end Experiment
end TraceEntropy.Binary

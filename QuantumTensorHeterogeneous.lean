module
public import TraceNormV2ExplicitProofAux
public import QuantumTensorBridge
public import Mathlib.Data.Fintype.Sigma
@[expose] public section

open Matrix Set Finset Filter
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Topology
noncomputable section
namespace TraceEntropy.Quantum

open TraceEntropy.Composition

variable {n:ℕ} {Es:Fin n→Type} [∀ i,Fintype (Es i)] [∀ i,DecidableEq (Es i)]

/-- Padding a channel by zero Kraus matrices in the disjoint union of all
factor environments does not change its physical action. This removes
any artificial common-Kraus-cardinality assumption from the tensor result. -/
def paddedK (i:Fin n) (C:Channel (Fin 2) (Es i)) (e:_root_.Sigma Es):QMat (Fin 2):=
  if h:e.1=i then C.K (h ▸ e.2) else 0

theorem paddedK_tp (i:Fin n) (C:Channel (Fin 2) (Es i)):
    ∑ e:_root_.Sigma Es,(paddedK i C e)ᴴ*paddedK i C e=(1:QMat (Fin 2)):=by
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simpa [paddedK] using C.krausTP
  · intro j hj hne
    simp [paddedK,hne]
  · simp

def paddedChannel (i:Fin n) (C:Channel (Fin 2) (Es i)):Channel (Fin 2) (_root_.Sigma Es):=
  ⟨paddedK i C,paddedK_tp i C⟩

theorem paddedChannel_apply (i:Fin n) (C:Channel (Fin 2) (Es i)) (A:QMat (Fin 2)):
    (paddedChannel i C).apply A=C.apply A:=by
  unfold paddedChannel Channel.apply
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp [paddedK]
  · intro j hj hne
    simp [paddedK,hne]
  · simp

theorem padded_fixed (i:Fin n) (C:Channel (Fin 2) (Es i)) (hu:Fixes C maximallyMixed):
    Fixes (paddedChannel i C) maximallyMixed:=by
  unfold Fixes at *
  rwa [paddedChannel_apply]

theorem padded_blochT (i:Fin n) (C:Channel (Fin 2) (Es i)):
    blochT (paddedChannel i C)=blochT C:=by
  apply LinearMap.ext
  intro x
  change bExtract ((paddedChannel i C).apply (bLin x))=bExtract (C.apply (bLin x))
  rw [paddedChannel_apply]

theorem padded_leastSingular (i:Fin n) (C:Channel (Fin 2) (Es i)):
    leastSingular (paddedChannel i C)=leastSingular C:=by
  unfold leastSingular
  rw [padded_blochT]

def heterogeneousTensorChannel (C:∀ i,Channel (Fin 2) (Es i)):
    Channel (Wire n) (TensorEnv (_root_.Sigma Es) n):=
  naryTensorChannel n (fun i=>paddedChannel i (C i))

/-- Exact pure-tensor action of the physical product of arbitrary finite
Kraus channels with differing environment types. -/
theorem heterogeneous_tensor_apply (C:∀ i,Channel (Fin 2) (Es i)) (f:Fin n→QMat (Fin 2)):
    (heterogeneousTensorChannel C).lin (tensor n f)=tensor n (fun i=>(C i).lin (f i)):=by
  unfold heterogeneousTensorChannel
  rw [naryTensor_apply]
  congr 1
  funext i
  exact paddedChannel_apply i (C i) (f i)

theorem physical_heterogeneous_tensor_tangent (hn:0<n) (C:∀ i,Channel (Fin 2) (Es i))
    (hu:∀ i,Fixes (C i) maximallyMixed):
    singularFormula (∏ i,leastSingular (C i))≤
      tangentCoefficient (heterogeneousTensorChannel C) (uniformDensity (Wire n)):=by
  have H:=physical_tensor_tangent n hn (fun i=>paddedChannel i (C i))
    (fun i=>padded_fixed i (C i) (hu i))
  simpa only [padded_leastSingular,heterogeneousTensorChannel] using H

/-- Literal hyperbolic Eq. (71) for arbitrary finite unital-qubit factors
with no zero least singular value. The general product equality above
also covers vanishing factors. -/
theorem physical_heterogeneous_tensor_hyperbolic (hn:0<n) (C:∀ i,Channel (Fin 2) (Es i))
    (hu:∀ i,Fixes (C i) maximallyMixed) (hs:∀ i,0<leastSingular (C i)):
    Real.tanh (∑ i,Real.artanh (coefficient (C i) maximallyMixed))≤
      tangentCoefficient (heterogeneousTensorChannel C) (uniformDensity (Wire n)):=by
  simp_rw [unital_coefficient _ (hu _)]
  change Real.tanh (∑ i,Real.artanh (c (leastSingular (C i))))≤tangentCoefficient (heterogeneousTensorChannel C) (uniformDensity (Wire n))
  rw [←hyperbolic_product n (fun i=>leastSingular (C i)) (fun i=>⟨hs i,(leastSingular_mem (C i) (hu i)).2⟩)]
  exact physical_heterogeneous_tensor_tangent hn C hu

/-- Boundary case of paper Eq. (71). When one least singular value is zero,
the product lower bound is exactly one, and the universal hierarchy forces
both coefficients to equal one. The displayed hyperbolic expression in
the paper is interpreted by its extended-infinity limit here; Lean's
totalized real artanh at one must not be used for this boundary. -/
theorem physical_heterogeneous_tensor_singular_endpoint (hn:0<n)
    (C:∀ i,Channel (Fin 2) (Es i)) (hu:∀ i,Fixes (C i) maximallyMixed)
    (hz:∃ i,leastSingular (C i)=0):
    tangentCoefficient (heterogeneousTensorChannel C) (uniformDensity (Wire n))=1 ∧
    coefficient (heterogeneousTensorChannel C) (uniformDensity (Wire n))=1:=by
  let T:=heterogeneousTensorChannel C
  let τ:=uniformDensity (Wire n)
  have hfix : Fixes T τ := by
    change Fixes (naryTensorChannel n (fun i=>paddedChannel i (C i))) (uniformDensity (Wire n))
    exact uniform_channel_fixed _ (naryTensor_unital n _ (fun i=>padded_fixed i (C i) (hu i)))
  have hτ : τ.Faithful := uniformDensity_faithful
  obtain ⟨i,hi⟩ := hz
  have hprod : (∏ j,leastSingular (C j))=0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hlow := physical_heterogeneous_tensor_tangent hn C hu
  rw [hprod] at hlow
  have hlow' : 1≤tangentCoefficient T τ := by
    simpa [singularFormula,T,τ] using hlow
  have hh := tangent_coefficient_hierarchy T τ hfix hτ
  exact ⟨le_antisymm (hh.2.1.trans hh.2.2) hlow',
    le_antisymm hh.2.2 (hlow'.trans hh.2.1)⟩

end TraceEntropy.Quantum

module
public import TraceNormV2ExplicitProofAux
public import QuantumRecoveryMap
public import QuantumAncilla
@[expose] public section

open Matrix Set Finset MeasureTheory
open scoped BigOperators ComplexConjugate Topology ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I E J:Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  [Fintype J] [DecidableEq J]

def rotatedKraus (C:Channel I E) (τ:Density I) (t:ℝ) (e:E) : QMat I :=
  petzLeft τ t*(C.K e)ᴴ*petzInverse τ t

theorem rotated_kraus_formula (C:Channel I E) (τ:Density I) (t:ℝ) (A:QMat I) :
    rotated C τ t A=∑ e,rotatedKraus C τ t e*A*(rotatedKraus C τ t e)ᴴ := by
  unfold rotated Channel.adjoint rotatedKraus
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  noncomm_ring

theorem rotated_cp (C:Channel I E) (τ:Density I) (t:ℝ) (A:QMat (I×J)) (hA:A.PosSemidef) :
    (ancillaExtension (rotated C τ t) A).PosSemidef := by
  have he:ancillaExtension (rotated C τ t) A=
      ∑ e,(Channel.lift (rotatedKraus C τ t e):QMat (I×J))*A*
        (Channel.lift (rotatedKraus C τ t e):QMat (I×J))ᴴ := by
    ext i j
    unfold ancillaExtension
    rw [rotated_kraus_formula]
    rw [Matrix.sum_apply,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro e he
    exact congrFun (congrFun (ancilla_conjugation_eq (rotatedKraus C τ t e) A) i) j
  rw [he]
  apply Matrix.posSemidef_sum
  intro e he
  exact hA.mul_mul_conjTranspose_same _

/-- Entrywise integration of a positive matrix field preserves positivity
in any finite dimension. Used for all ancillary dimensions, not merely the
system alone. -/
theorem integrated_psd {K:Type*} [Fintype K] [DecidableEq K]
    (M:ℝ→QMat K) (hp:∀ v,(M v).PosSemidef)
    (hI:∀ i j,Integrable (fun v=>M v i j) Strip.unitMeasure) :
    Matrix.PosSemidef ((fun i j=>∫ v,M v i j ∂Strip.unitMeasure) : QMat K) := by
  let A:QMat K:=fun i j=>∫ v,M v i j ∂Strip.unitMeasure
  have hHerm:A.IsHermitian:=by
    ext i j
    change (starRingEnd ℂ) (∫ v,M v j i ∂Strip.unitMeasure)=∫ v,M v i j ∂Strip.unitMeasure
    rw [←integral_conj]
    apply integral_congr_ae
    exact ae_of_all _ fun v=>congrFun (congrFun (hp v).isHermitian i) j
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm
  intro x
  have hQ:quad A x=∫ v,quad (M v) x ∂Strip.unitMeasure:=by
    simp_rw [quad_entries,A]
    calc
      _=∑ i,∑ j,∫ v,star (x i)*M v i j*x j ∂Strip.unitMeasure:=by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [integral_mul_const,integral_const_mul]
      _=∑ i,∫ v,∑ j,star (x i)*M v i j*x j ∂Strip.unitMeasure:=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [integral_finsetSum]
        intro j hj
        exact ((hI i j).const_mul _).mul_const _
      _=∫ v,∑ i,∑ j,star (x i)*M v i j*x j ∂Strip.unitMeasure:=by
        rw [integral_finsetSum]
        intro i hi
        exact integrable_finsetSum _ fun j hj=>((hI i j).const_mul _).mul_const _
  have hi:Integrable (fun v=>quad (M v) x) Strip.unitMeasure:=by
    simp_rw [quad_entries]
    exact integrable_finsetSum _ fun i hi=>integrable_finsetSum _ fun j hj=>((hI i j).const_mul _).mul_const _
  change 0≤quad A x
  rw [hQ]
  apply RCLike.nonneg_iff.mpr
  constructor
  · rw [←integral_re hi]
    exact integral_nonneg (fun v=>(RCLike.nonneg_iff.mp ((hp v).dotProduct_mulVec_nonneg x)).1)
  · rw [←integral_im hi]
    have H:∀ v,(quad (M v) x).im=0:=fun v=>(RCLike.nonneg_iff.mp ((hp v).dotProduct_mulVec_nonneg x)).2
    simp [H]

/-- Actual complete positivity of the averaged rotated recovery, for every
finite ancilla. Together with recovered_trace this gives the mathematical
CPTP property of the explicitly constructed recovery map. -/
theorem recovered_cp (C:Channel I E) (τ:Density I) (A:QMat (I×J)) (hA:A.PosSemidef) :
    (ancillaExtension (recoveredMap C τ) A).PosSemidef := by
  have he:ancillaExtension (recoveredMap C τ) A=
    (fun i j=>∫ v,ancillaExtension (rotated C τ (Strip.limitingParam v)) A i j ∂Strip.unitMeasure):=rfl
  rw [he]
  apply integrated_psd
  · intro v
    exact rotated_cp C τ _ A hA
  · intro i j
    exact recovered_integrable C τ (ancillaBlock A i.2 j.2) i.1 j.1

theorem recovered_is_cptp (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) :
    (∀ A:QMat I,(recoveredMap C τ A).trace=A.trace) ∧
    (∀ (J:Type) [Fintype J] [DecidableEq J] (A:QMat (I×J)),A.PosSemidef→
      (ancillaExtension (recoveredMap C τ) A).PosSemidef) :=
  ⟨recovered_trace C τ hfix hτ,fun J _ _ A hA=>recovered_cp C τ A hA⟩

end TraceEntropy.Quantum

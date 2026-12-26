module
public import TraceNormV2ExplicitProofAux
public import QuantumRecoveryAnalytic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Algebra.Module.FiniteDimension
@[expose] public section

open Matrix Finset Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate Topology Matrix.Norms.L2Operator ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I E:Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

private theorem half_bound {A:QMat I} (h:A.IsHermitian) :
    ∃ B,EntryBound (fun z=>power h (z/2)) B := by
  obtain ⟨B,hB⟩:=affine_power_bound h 0 (1/2)
  refine ⟨B,?_⟩
  convert hB using 2
  ext z i j; congr 1 <;> push_cast <;> ring

private theorem minusHalf_bound {A:QMat I} (h:A.IsHermitian) :
    ∃ B,EntryBound (fun z=>power h (-z/2)) B := by
  obtain ⟨B,hB⟩:=affine_power_bound h 0 (-1/2)
  refine ⟨B,?_⟩
  convert hB using 2
  ext z i j; congr 1 <;> push_cast <;> ring

private theorem oneMinusHalf_bound {A:QMat I} (h:A.IsHermitian) :
    ∃ B,EntryBound (fun z=>power h (1-z/2)) B := by
  obtain ⟨B,hB⟩:=affine_power_bound h 1 (-1/2)
  refine ⟨B,?_⟩
  convert hB using 2
  ext z i j; congr 1 <;> push_cast <;> ring

theorem analyticG_bound (C:Channel I E) (τ ρ:Density I) (M:QMat I) (hM:M.IsHermitian) :
    ∃ B:ℝ,∀ z,z.re∈Icc (0:ℝ) 1→‖analyticG C τ ρ M hM z‖≤B := by
  obtain ⟨b1,h1⟩:=half_bound (C.state ρ).psd.isHermitian
  obtain ⟨b2,h2⟩:=minusHalf_bound τ.psd.isHermitian
  obtain ⟨b3,h3⟩:=half_bound τ.psd.isHermitian
  obtain ⟨b4,h4⟩:=half_bound hM
  obtain ⟨bc,hc⟩:=EntryBound.const C.V
  obtain ⟨bd,hd⟩:=EntryBound.const C.Vᴴ
  obtain ⟨b5,h5⟩:=oneMinusHalf_bound ρ.psd.isHermitian
  have hb : EntryBound (analyticB C τ ρ M hM) _ := (((lift_bound (E:=E) (h1.mul h2)).mul hc).mul h3).mul h4
  exact ⟨_,((h5.mul hd).mul hb).trace⟩

theorem expect_rotated_continuous (C:Channel I E) (τ:Density I) (M A:QMat I) :
    Continuous (fun t:ℝ=>rt (M*rotated C τ t A)) := by
  have h : ∀ i j,Continuous (fun t:ℝ=>rotated C τ t A i j) := rotated_continuous C τ A
  unfold rt Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum,Complex.mul_re]
  fun_prop

theorem expect_rotated_bound (C:Channel I E) (τ:Density I) (M A:QMat I) :
    ∃ B:ℝ,∀ t:ℝ,‖rt (M*rotated C τ t A)‖≤B := by
  obtain ⟨B,hB,h⟩:=rotated_bound C τ A
  refine ⟨∑ i,∑ j,‖M i j‖*B,?_⟩
  intro t
  unfold rt Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Real.norm_eq_abs]
  calc
    |(∑ i,∑ j,M i j*rotated C τ t A j i).re|≤‖∑ i,∑ j,M i j*rotated C τ t A j i‖ := Complex.abs_re_le_norm _
    _≤∑ i,‖∑ j,M i j*rotated C τ t A j i‖ := norm_sum_le _ _
    _≤∑ i,∑ j,‖M i j‖*B := by
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj; rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h t j i) (norm_nonneg _)

 theorem recovered_expectation_integrable (C:Channel I E) (τ:Density I) (M A:QMat I) :
    Integrable (fun v=> (M*rotated C τ (Strip.limitingParam v) A).trace) Strip.unitMeasure := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  exact integrable_finsetSum _ fun i hi=>integrable_finsetSum _ fun j hj=>
    (recovered_integrable C τ A j i).const_mul _

theorem recovered_expectation (C:Channel I E) (τ:Density I) (M A:QMat I) :
    rt (M*recoveredMap C τ A)=∫ v,rt (M*rotated C τ (Strip.limitingParam v) A) ∂Strip.unitMeasure := by
  change RCLike.re (M*recoveredMap C τ A).trace=
    ∫ v,RCLike.re (M*rotated C τ (Strip.limitingParam v) A).trace ∂Strip.unitMeasure
  rw [integral_re (recovered_expectation_integrable C τ M A)]
  congr 1
  unfold Matrix.trace recoveredMap
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  calc
    ∑ i,∑ j,M i j*(∫ v,rotated C τ (Strip.limitingParam v) A j i ∂Strip.unitMeasure)
      = ∑ i,∑ j,∫ v,M i j*rotated C τ (Strip.limitingParam v) A j i ∂Strip.unitMeasure := by
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro j hj
        rw [integral_const_mul]
    _=∫ v,∑ i,∑ j,M i j*rotated C τ (Strip.limitingParam v) A j i ∂Strip.unitMeasure := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl; intro i hi
        rw [integral_finsetSum]
        intro j hj; exact (recovered_integrable C τ A j i).const_mul _
      · intro i hi
        exact integrable_finsetSum _ fun j hj=>(recovered_integrable C τ A j i).const_mul _

/-- Exact measured-recovery variational inequality for faithful inputs.
The right side uses the explicit averaged rotated-Petz matrix. The proof
is the scalar boundary derivative of the actual analytic product. -/
theorem recovery_variational_faithful (C:Channel I E) (τ ρ:Density I)
    (hfix:Fixes C τ) (hτ:τ.Faithful) (hρ:ρ.Faithful) (M:QMat I) (hm:M.PosDef) :
    rt (ρ.mat*matLog hm.isHermitian)-Sigma C τ ρ ≤
      rt (M*recoveredMap C τ (C.apply ρ.mat))-1 := by
  let hM:=hm.isHermitian
  let g:=analyticG C τ ρ M hM
  let gp:=Gprime C τ ρ M hM
  let H:=fun t=>rt (M*rotated C τ t (C.apply ρ.mat))
  obtain ⟨B,hB⟩:=analyticG_bound C τ ρ M hM
  obtain ⟨D,hD⟩:=expect_rotated_bound C τ M (C.apply ρ.mat)
  have hout:=output_faithful C τ ρ hfix hτ hρ
  have h:=Strip.boundary_derivative_bound g (analyticG_differentiable C τ ρ M hM) gp
    (analyticG_deriv_zero C τ ρ M hM hρ) (analyticG_zero C τ ρ M hM hρ) B hB H
    (expect_rotated_continuous C τ M (C.apply ρ.mat)) D hD
    (analyticG_left C τ ρ M hM hρ)
    (analyticG_right C τ ρ M hM hτ hρ hout hm)
  change 2*(Gprime C τ ρ M hM).re≤ (∫ v,rt (M*rotated C τ (Strip.limitingParam v) (C.apply ρ.mat)) ∂Strip.unitMeasure)-1 at h
  rw [Gprime_identity,←recovered_expectation] at h
  exact h

/-- Continuity of density entropy from the actual continuous functional
calculus, including zero eigenvalues. -/
def DensitySet : Set (QMat I) := {A | A.PosSemidef∧A.trace=1}

 theorem Density.mem_set (ρ:Density I) : ρ.mat∈DensitySet := ⟨ρ.psd,ρ.trace_one⟩

theorem density_eigen_mem (ρ:Density I) (i:I) : ρ.psd.isHermitian.eigenvalues i∈Icc (0:ℝ) 1 := by
  have hN:=ρ.psd.eigenvalues_nonneg i
  have hs:=ρ.psd.isHermitian.trace_eq_sum_eigenvalues
  rw [ρ.trace_one] at hs
  have hh:=congrArg Complex.re hs
  simp [Complex.re_sum] at hh
  exact ⟨hN,(Finset.single_le_sum (fun j _=>ρ.psd.eigenvalues_nonneg j) (mem_univ i)).trans_eq hh.symm⟩

def Dmat (τ:Density I) (A:QMat I) : ℝ := rt (cfc (fun a:ℝ=>a*Real.log a) A)-rt (A*matLog τ.psd.isHermitian)

theorem Dmat_eq (τ ρ:Density I) : Dmat τ ρ.mat=relativeEntropy ρ τ := by
  unfold Dmat relativeEntropy entropyTrace
  rw [sp_real_eq_cfc]

theorem rt_continuous : Continuous (rt:(QMat I)→ℝ) := by
  let L:QMat I→ₗ[ℝ] ℝ:=Complex.reLm.comp (Matrix.traceLinearMap (R:=ℂ) (n:=I) (α:=ℝ))
  exact L.continuous_of_finiteDimensional

theorem Dmat_continuousOn (τ:Density I) : ContinuousOn (Dmat τ) DensitySet := by
  have hc : ContinuousOn (cfc (R:=ℝ) (fun a:ℝ=>a*Real.log a) : QMat I→QMat I)
      {A | IsSelfAdjoint A∧spectrum ℝ A⊆Icc (0:ℝ) 1} :=
        continuousOn_cfc (A:=QMat I) isCompact_Icc _ Real.continuous_mul_log.continuousOn
  have hs : (DensitySet : Set (QMat I))⊆{A | IsSelfAdjoint A∧spectrum ℝ A⊆Icc (0:ℝ) 1} := by
    intro A hA
    let ρ:Density I:=⟨A,hA.1,hA.2⟩
    refine ⟨hA.1.isHermitian,?_⟩
    rw [hA.1.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro x ⟨i,rfl⟩
    exact density_eigen_mem ρ i
  unfold Dmat
  exact (rt_continuous.comp_continuousOn (hc.mono hs)).sub
    ((rt_continuous.comp (continuous_id.mul continuous_const)).continuousOn)

theorem relativeEntropy_tendsto {α:Type*} {l:Filter α} (τ:Density I) (f:α→Density I) (ρ:Density I)
    (h:Tendsto (fun a=>(f a).mat) l (𝓝 ρ.mat)) :
    Tendsto (fun a=>relativeEntropy (f a) τ) l (𝓝 (relativeEntropy ρ τ)) := by
  have hwithin : Tendsto (fun a=>(f a).mat) l (𝓝[DensitySet] ρ.mat) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Filter.Eventually.of_forall fun a=>(f a).mem_set⟩
  have ht:=(Dmat_continuousOn τ ρ.mat ρ.mem_set).tendsto.comp hwithin
  have he : Dmat τ ∘ (fun a=>(f a).mat)=(fun a=>relativeEntropy (f a) τ) := funext fun a=>Dmat_eq τ (f a)
  rw [he,Dmat_eq] at ht
  exact ht

/-- Mix with the faithful reference on [0,1], with a totalized path outside
this interval for filter-limit statements. -/
def densityMix (ρ τ:Density I) (s:ℝ) : Density I :=
  if hs:s∈Icc (0:ℝ) 1 then
    ⟨(1-s) • ρ.mat+s • τ.mat,(ρ.psd.smul (sub_nonneg.mpr hs.2)).add (τ.psd.smul hs.1),by
      simp [Matrix.trace_smul,Complex.real_smul,ρ.trace_one,τ.trace_one] <;> ring⟩
  else ρ

theorem densityMix_mat (ρ τ:Density I) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) :
    (densityMix ρ τ s).mat=(1-s) • ρ.mat+s • τ.mat := by simp [densityMix,hs]

theorem densityMix_faithful (ρ τ:Density I) (hτ:τ.Faithful) (s:ℝ) (hs:s∈Ioo (0:ℝ) 1) :
    (densityMix ρ τ s).Faithful := by
  unfold Density.Faithful
  rw [densityMix_mat ρ τ s ⟨hs.1.le,hs.2.le⟩]
  exact Matrix.PosDef.posSemidef_add (ρ.psd.smul (sub_nonneg.mpr hs.2.le)) (hτ.smul hs.1)

theorem densityMix_tendsto (ρ τ:Density I) :
    Tendsto (fun s:ℝ=>(densityMix ρ τ s).mat) (𝓝[>] 0) (𝓝 ρ.mat) := by
  have hcont : Continuous (fun s:ℝ=>(1-s) • ρ.mat+s • τ.mat) := by fun_prop
  have h : Tendsto (fun s:ℝ=>(1-s) • ρ.mat+s • τ.mat) (𝓝[>] 0) (𝓝 ρ.mat) := by
    simpa using (hcont.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  apply h.congr'
  filter_upwards [Strip.right_filter_inside] with s hs
  symm; exact densityMix_mat ρ τ s ⟨hs.1.le,hs.2.le⟩

/-- Measured-recovery variational inequality for *all* actual density
matrices, including singular input, with finite faithful reference. -/
theorem recovery_variational (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful)
    (M:QMat I) (hm:M.PosDef) :
    rt (ρ.mat*matLog hm.isHermitian)-Sigma C τ ρ ≤
      rt (M*recoveredMap C τ (C.apply ρ.mat))-1 := by
  let f:=fun s:ℝ=>densityMix ρ τ s
  have hmat:Tendsto (fun s=>(f s).mat) (𝓝[>] (0:ℝ)) (𝓝 ρ.mat):=densityMix_tendsto ρ τ
  have hout:Tendsto (fun s=>(C.state (f s)).mat) (𝓝[>] (0:ℝ)) (𝓝 (C.state ρ).mat) :=
    C.lin.continuous_of_finiteDimensional.continuousAt.tendsto.comp hmat
  have hSigma:Tendsto (fun s=>Sigma C τ (f s)) (𝓝[>] (0:ℝ)) (𝓝 (Sigma C τ ρ)) :=
    (relativeEntropy_tendsto τ f ρ hmat).sub (relativeEntropy_tendsto τ (fun s=>C.state (f s)) (C.state ρ) hout)
  have hleft:Tendsto (fun s=>rt ((f s).mat*matLog hm.isHermitian)-Sigma C τ (f s)) (𝓝[>] (0:ℝ))
      (𝓝 (rt (ρ.mat*matLog hm.isHermitian)-Sigma C τ ρ)) :=
    (rt_continuous.continuousAt.tendsto.comp (hmat.mul tendsto_const_nhds)).sub hSigma
  have hmap:Tendsto (fun s=>recoveredMap C τ (C.apply (f s).mat)) (𝓝[>] (0:ℝ))
      (𝓝 (recoveredMap C τ (C.apply ρ.mat))) :=
    (recoveryTP C τ hfix hτ).lin.continuous_of_finiteDimensional.continuousAt.tendsto.comp hout
  have hright:Tendsto (fun s=>rt (M*recoveredMap C τ (C.apply (f s).mat))-1) (𝓝[>] (0:ℝ))
      (𝓝 (rt (M*recoveredMap C τ (C.apply ρ.mat))-1)) :=
    (rt_continuous.continuousAt.tendsto.comp (tendsto_const_nhds.mul hmap)).sub_const 1
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [Strip.right_filter_inside] with s hs
  exact recovery_variational_faithful C τ (f s) hfix hτ (densityMix_faithful ρ τ hτ s hs) M hm

end TraceEntropy.Quantum

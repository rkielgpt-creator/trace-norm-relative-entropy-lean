module
public import TraceNormV2ExplicitProofAux
public import QuantumStripMean
@[expose] public section

open Complex Real Filter Set MeasureTheory Metric
open scoped Topology ComplexConjugate
noncomputable section
namespace TraceEntropy.Quantum.Strip

 theorem rightParam_measurable (θ:ℝ) : Measurable (rightParam θ) := by
  unfold rightParam boundary
  fun_prop

 theorem limitingParam_measurable : Measurable limitingParam := by
  unfold limitingParam
  fun_prop

 theorem intervalIntegrable_bdd {f:ℝ→ℝ} {a b B:ℝ} (hab:a≤b)
    (hf:Measurable f) (hB:∀ t∈Ioo a b,‖f t‖≤B) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hB t ht

/-- The normalized submean on the right edge is weighted by θ exactly.
This is a scalar squared-modulus version of strip interpolation, used
only at the boundary derivative. -/
theorem submean_split (g:ℂ→ℂ) (hg:Differentiable ℂ g) (B:ℝ)
    (hgB:∀ z,z.re∈Icc (0:ℝ) 1→‖g z‖≤B)
    (H:ℝ→ℝ) (hH:Continuous H) (D:ℝ) (hD:∀ t,‖H t‖≤D)
    (hleft:∀ t:ℝ,Complex.normSq (g ((t:ℂ)*Complex.I))≤1)
    (hright:∀ t:ℝ,Complex.normSq (g (1+(t:ℂ)*Complex.I))≤H t)
    (θ:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) :
    Complex.normSq (g θ)≤1-θ+θ*(∫ v,H (rightParam θ (θ*v)) ∂unitMeasure) := by
  let f := fun t=>Complex.normSq (g (diskToStrip θ (circleZ 1 t)))
  let k := fun t=>H (rightParam θ t)
  have hf : Measurable f := Complex.continuous_normSq.measurable.comp
    (hg.continuous.measurable.comp ((diskToStrip_measurable θ).comp (circleZ_measurable 1)))
  have hk : Measurable k := hH.measurable.comp (rightParam_measurable θ)
  have hp : 0≤B := (norm_nonneg (g 0)).trans (hgB 0 (by norm_num))
  have hi : IntervalIntegrable f volume 0 1 := by
    apply intervalIntegrable_bdd (by norm_num) hf (B:=B^2)
    intro t ht
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) hp).mpr (bound_boundary g B hgB θ hθ t ht)
  have hj : IntervalIntegrable k volume 0 θ := intervalIntegrable_bdd hθ.1.le hk (fun t _=>hD _)
  have hi1 : IntervalIntegrable f volume 0 θ := hi.mono_set (by rw [uIcc_of_le hθ.1.le,uIcc_of_le (by norm_num:(0:ℝ)≤1)]; exact Icc_subset_Icc_right hθ.2.le)
  have hi2 : IntervalIntegrable f volume θ 1 := hi.mono_set (by rw [uIcc_of_le hθ.2.le,uIcc_of_le (by norm_num:(0:ℝ)≤1)]; exact Icc_subset_Icc_left hθ.1.le)
  have h1 : (∫ t in 0..θ,f t)≤∫ t in 0..θ,k t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hθ.1.le hi1 hj
    intro t ht
    rw [show f t=Complex.normSq (g (1+(rightParam θ t:ℂ)*Complex.I)) by simp [f,circleZ_one,right_boundary θ t hθ ht.1 ht.2]]
    exact hright _
  have h2 : (∫ t in θ..1,f t)≤1-θ := by
    rw [←show (∫ _t in θ..1,(1:ℝ))=1-θ by simp]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hθ.2.le hi2 intervalIntegrable_const
    intro t ht
    rw [show f t=Complex.normSq (g ((-(Real.log (boundary θ t))/Real.pi:ℝ)*Complex.I)) by
      simp [f,circleZ_one,left_boundary θ t hθ ht.2 ht.1]]
    exact hleft _
  have hs := boundary_submean g hg B hgB θ hθ
  change Complex.normSq (g θ)≤∫ t,f t ∂unitMeasure at hs
  rw [unitIntegral_eq_interval,←intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at hs
  have hr : (∫ t in 0..θ,k t)=θ*(∫ v,H (rightParam θ (θ*v)) ∂unitMeasure) := by
    rw [unitIntegral_eq_interval]
    change (∫ t in 0..θ,k t)=θ*(∫ v in 0..1,k (θ*v))
    symm
    simpa [smul_eq_mul] using intervalIntegral.smul_integral_comp_mul_left (f:=k) (a:=0) (b:=1) θ
  linarith

 theorem right_integral_limit (H:ℝ→ℝ) (hH:Continuous H) (D:ℝ) (hD:∀ t,‖H t‖≤D) :
    Tendsto (fun θ:ℝ=>∫ v,H (rightParam θ (θ*v)) ∂unitMeasure) (𝓝[>] 0)
      (𝓝 (∫ v,H (limitingParam v) ∂unitMeasure)) := by
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _=>D)
  · exact Filter.Eventually.of_forall fun θ=>(hH.measurable.comp ((rightParam_measurable θ).comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun θ=>ae_of_all _ fun _=>hD _
  · exact integrable_const D
  · filter_upwards [unit_ae_mem] with v hv
    exact hH.continuousAt.tendsto.comp (rightParam_scaled_tendsto v hv)

 theorem normSq_derivative_at_zero (g:ℂ→ℂ) (gp:ℂ) (h:HasDerivAt g gp 0) (h0:g 0=1) :
    HasDerivAt (fun θ:ℝ=>Complex.normSq (g θ)) (2*gp.re) 0 := by
  have h' : HasDerivAt g gp ((0:ℝ):ℂ) := by simpa using h
  have hr : HasDerivAt (fun θ:ℝ=>(g θ).re) gp.re 0 := by
    exact h'.real_of_complex
  have hi : HasDerivAt (fun θ:ℝ=>(g θ).im) gp.im 0 := by
    have ht := (h'.const_mul (-Complex.I)).real_of_complex
    simpa [Complex.mul_re] using ht
  convert (hr.mul hr).add (hi.mul hi) using 1
  · ext θ; simp [Complex.normSq_apply]
  · simp [h0]; ring

/-- The boundary-derivative interpolation inequality needed for quantum
measured recovery. No general Schatten interpolation, matrix Trotter
limit, or entropy recovery theorem is treated as an assumption.

The left boundary bound is saturated at zero. The right arc has angular
weight θ, and its limiting rotated parameter is the logistic distribution
used by the averaged rotated Petz map. -/
theorem boundary_derivative_bound (g:ℂ→ℂ) (hg:Differentiable ℂ g) (gp:ℂ)
    (hgp:HasDerivAt g gp 0) (h0:g 0=1) (B:ℝ)
    (hgB:∀ z,z.re∈Icc (0:ℝ) 1→‖g z‖≤B)
    (H:ℝ→ℝ) (hH:Continuous H) (D:ℝ) (hD:∀ t,‖H t‖≤D)
    (hleft:∀ t:ℝ,Complex.normSq (g ((t:ℂ)*Complex.I))≤1)
    (hright:∀ t:ℝ,Complex.normSq (g (1+(t:ℂ)*Complex.I))≤H t) :
    2*gp.re≤(∫ v,H (limitingParam v) ∂unitMeasure)-1 := by
  have hd := normSq_derivative_at_zero g gp hgp h0
  have hL : Tendsto (fun θ:ℝ=>(Complex.normSq (g θ)-1)/θ) (𝓝[>] 0) (𝓝 (2*gp.re)) := by
    simpa [h0,smul_eq_mul,div_eq_inv_mul,mul_comm] using hd.tendsto_slope_zero_right
  have hR : Tendsto (fun θ:ℝ=>(∫ v,H (rightParam θ (θ*v)) ∂unitMeasure)-1) (𝓝[>] 0)
      (𝓝 ((∫ v,H (limitingParam v) ∂unitMeasure)-1)) :=
    (right_integral_limit H hH D hD).sub_const 1
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [right_filter_inside] with θ hθ
  have h := submean_split g hg B hgB H hH D hD hleft hright θ hθ
  apply (div_le_iff₀ hθ.1).mpr
  linarith

end TraceEntropy.Quantum.Strip

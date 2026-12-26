module
public import TraceNormV2ExplicitProofAux
public import QuantumStripGeometry
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
@[expose] public section

open Complex Real Filter Set MeasureTheory Metric
open scoped Topology ComplexConjugate
noncomputable section
namespace TraceEntropy.Quantum.Strip

/-- Uniform probability measure on the rescaled boundary arc. The
logistic pushforward is the standard rotated-Petz β₀ distribution. -/
def unitMeasure : Measure ℝ := volume.restrict (Ioo 0 1)
instance : IsProbabilityMeasure unitMeasure := by
  constructor
  simp [unitMeasure,Measure.restrict_apply,Real.volume_Ioo]

 theorem unit_ae_mem : ∀ᵐ t ∂unitMeasure, t∈Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo

 theorem unit_ae_ne (x:ℝ) : ∀ᵐ t ∂unitMeasure, t≠x :=
  ae_restrict_of_ae ((volume:Measure ℝ).ae_ne x)

 theorem unitIntegral_eq_interval {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f:ℝ→F) : (∫ t,f t ∂unitMeasure)=∫ t in 0..1,f t := by
  rw [intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo]
  rfl

 theorem unitIntegrable_of_bdd {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f:ℝ→F} (hm:AEStronglyMeasurable f unitMeasure) {B:ℝ}
    (hb:∀ᵐ t ∂unitMeasure, ‖f t‖≤B) : Integrable f unitMeasure :=
  (integrable_const B).mono' hm hb

 theorem unitIntervalIntegrable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f:ℝ→F} (hf:Integrable f unitMeasure) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num:(0:ℝ)≤1)]
  exact hf

/-- Normalized angular parametrization of the circle. -/
def circleZ (r t:ℝ) : ℂ := circleMap 0 r (2*Real.pi*t)

@[simp] theorem circleZ_norm (r t:ℝ) : ‖circleZ r t‖=|r| := norm_circleMap_zero _ _
 theorem circleZ_one (t:ℝ) : circleZ 1 t=zexp (2*Real.pi*t) := by simp [circleZ,circleMap_zero,zexp]

 theorem circleZ_one_ne (t:ℝ) (ht:t∈Ioo (0:ℝ) 1) : circleZ 1 t≠1 := by
  intro h
  rw [circleZ_one] at h
  have he := congrArg Complex.re h
  simp [zexp_re] at he
  have hs := Real.sin_pos_of_pos_of_lt_pi (x:=Real.pi*t) (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos,ht.2])
  rw [show 2*Real.pi*t=2*(Real.pi*t) by ring,Real.cos_two_mul] at he
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi*t)]

 theorem unit_circleAverage (F:ℂ→ℂ) (r:ℝ) :
    (∫ t,F (circleZ r t) ∂unitMeasure)=Real.circleAverage F 0 r := by
  rw [unitIntegral_eq_interval,Real.circleAverage_def]
  unfold circleZ
  simpa using intervalIntegral.integral_comp_mul_left (f:=fun t=>F (circleMap 0 r t))
    (a:=0) (b:=1) (c:=2*Real.pi) (by positivity : (2*Real.pi:ℝ)≠0)

 theorem bound_disk (g:ℂ→ℂ) (B:ℝ) (hgB:∀ z,z.re∈Icc (0:ℝ) 1→‖g z‖≤B)
    (θ r:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) (hr:r∈Ioo (0:ℝ) 1) (t:ℝ) :
    ‖g (diskToStrip θ (circleZ r t))‖≤B := by
  apply hgB
  apply diskToStrip_mem θ hθ
  simpa [abs_of_pos hr.1] using hr.2

 theorem bound_boundary (g:ℂ→ℂ) (B:ℝ) (hgB:∀ z,z.re∈Icc (0:ℝ) 1→‖g z‖≤B)
    (θ:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) (t:ℝ) (ht:t∈Ioo (0:ℝ) 1) :
    ‖g (diskToStrip θ (circleZ 1 t))‖≤B := by
  rw [circleZ_one,diskToStrip,mobius_boundary θ t ht]
  exact hgB _ (fromUpper_strip _ (by simp))

 theorem diskToStrip_measurable (θ:ℝ) : Measurable (diskToStrip θ) := by
  unfold diskToStrip fromUpper mobius
  exact ((measurable_const.sub (measurable_id.mul_const _)).div (measurable_const.sub measurable_id)).clog.div_const _

 theorem circleZ_measurable (r:ℝ) : Measurable (circleZ r) := by
  unfold circleZ
  fun_prop

 theorem interval_filter_inside : ∀ᶠ r in 𝓝[<] (1:ℝ), r∈Ioo (0:ℝ) 1 := by
  have h1 : ∀ᶠ r in 𝓝[<] (1:ℝ), 0<r :=
    (eventually_gt_nhds (by norm_num:(0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1,self_mem_nhdsWithin] with r hr hlt
  exact ⟨hr,hlt⟩

 theorem right_filter_inside : ∀ᶠ θ in 𝓝[>] (0:ℝ), θ∈Ioo (0:ℝ) 1 := by
  have h1 : ∀ᶠ θ in 𝓝[>] (0:ℝ), θ<1 :=
    (eventually_lt_nhds (by norm_num:(0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1,self_mem_nhdsWithin] with θ hlt hgt
  exact ⟨hgt,hlt⟩

/-- Mean value in each strictly interior circle. -/
theorem interior_mean (g:ℂ→ℂ) (hg:Differentiable ℂ g) (θ r:ℝ)
    (hθ:θ∈Ioo (0:ℝ) 1) (hr:r∈Ioo (0:ℝ) 1) :
    (∫ t,g (diskToStrip θ (circleZ r t)) ∂unitMeasure) = g θ := by
  rw [unit_circleAverage (fun ζ=>g (diskToStrip θ ζ)) r]
  have hd : ∀ ζ,‖ζ‖<1→DifferentiableAt ℂ (fun z=>g (diskToStrip θ z)) ζ := by
    intro ζ hζ
    exact (hg _).comp ζ (diskToStrip_differentiableAt θ hθ ζ hζ)
  have hc : ContinuousOn (fun ζ=>g (diskToStrip θ ζ)) (closedBall 0 |r|) := by
    intro ζ hζ
    have hn : ‖ζ‖≤r := by simpa [Metric.mem_closedBall,dist_zero_right,abs_of_pos hr.1] using hζ
    exact (hd ζ (hn.trans_lt hr.2)).continuousAt.continuousWithinAt
  have hdiff : ∀ ζ∈ball 0 |r| \ (∅:Set ℂ),DifferentiableAt ℂ (fun z=>g (diskToStrip θ z)) ζ := by
    intro ζ hζ
    have hn : ‖ζ‖<r := by simpa [Metric.mem_ball,dist_zero_right,abs_of_pos hr.1] using hζ.1
    exact hd ζ (hn.trans hr.2)
  rw [circleAverage_of_differentiable_on_off_countable Set.countable_empty hc hdiff,diskToStrip_zero θ hθ]

/-- Radial approach to the strip boundary at all angles except the pole,
the two interval endpoints and the unique angle mapped to zero. -/
theorem radial_limit (g:ℂ→ℂ) (hg:Continuous g) (θ t:ℝ)
    (hθ:θ∈Ioo (0:ℝ) 1) (ht:t∈Ioo (0:ℝ) 1) (hne:t≠θ) :
    Tendsto (fun r:ℝ=>g (diskToStrip θ (circleZ r t))) (𝓝[<] 1)
      (𝓝 (g (diskToStrip θ (circleZ 1 t)))) := by
  have hζ := circleZ_one_ne t ht
  have hc : ContinuousAt (fun r:ℝ=>circleZ r t) 1 := by unfold circleZ; fun_prop
  have hm : ContinuousAt (mobius θ) (circleZ 1 t) := by
    unfold mobius; fun_prop (disch := exact sub_ne_zero.mpr (Ne.symm hζ))
  have hw : Tendsto (fun r:ℝ=>mobius θ (circleZ r t)) (𝓝[<] 1)
      (𝓝 (mobius θ (circleZ 1 t))) := (hm.tendsto.comp hc.tendsto).mono_left nhdsWithin_le_nhds
  have hreal : mobius θ (circleZ 1 t)=(boundary θ t:ℂ) := by rw [circleZ_one,mobius_boundary θ t ht]
  have hzero : boundary θ t≠0 := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact (boundary_neg θ t hθ ht.1 h).ne
    · exact (boundary_pos θ t hθ ht.2 h).ne'
  have hw0 : mobius θ (circleZ 1 t)≠0 := by rw [hreal]; exact Complex.ofReal_ne_zero.mpr hzero
  have hwIm : 0≤(mobius θ (circleZ 1 t)).im := by rw [hreal]; simp
  have hwithin : Tendsto (fun r:ℝ=>mobius θ (circleZ r t)) (𝓝[<] 1)
      (𝓝[{z:ℂ|0≤z.im}] (mobius θ (circleZ 1 t))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hw,?_⟩
    filter_upwards [interval_filter_inside] with r hr
    exact (mobius_upper θ hθ _ (by simpa [abs_of_pos hr.1] using hr.2)).le
  exact hg.continuousAt.tendsto.comp ((fromUpper_contWithin hwIm hw0).tendsto.comp hwithin)

/-- Passage from interior mean to exact boundary mean by dominated
convergence, valid even for the two exceptional boundary points. -/
theorem boundary_mean (g:ℂ→ℂ) (hg:Differentiable ℂ g) (B:ℝ)
    (hgB:∀ z,z.re∈Icc (0:ℝ) 1→‖g z‖≤B)
    (θ:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) :
    (∫ t,g (diskToStrip θ (circleZ 1 t)) ∂unitMeasure)=g θ := by
  let funR : ℝ→ℝ→ℂ := fun r t=>g (diskToStrip θ (circleZ r t))
  have hlim : Tendsto (fun r=>∫ t,funR r t ∂unitMeasure) (𝓝[<] 1)
      (𝓝 (∫ t,funR 1 t ∂unitMeasure)) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _=>B)
    · exact Filter.Eventually.of_forall fun r=>
        ((hg.continuous.measurable.comp ((diskToStrip_measurable θ).comp (circleZ_measurable r)))).aestronglyMeasurable
    · filter_upwards [interval_filter_inside] with r hr
      exact Filter.Eventually.of_forall fun t=>bound_disk g B hgB θ r hθ hr t
    · exact integrable_const B
    · filter_upwards [unit_ae_mem,unit_ae_ne θ] with t ht hne
      exact radial_limit g hg.continuous θ t hθ ht hne
  have he : (fun r=>∫ t,funR r t ∂unitMeasure)=ᶠ[𝓝[<] 1] fun _=>g θ := by
    filter_upwards [interval_filter_inside] with r hr
    exact interior_mean g hg θ r hθ hr
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)

/-- Convexity of complex squared modulus, proven from elementary
norm and squared-distance algebra. -/
theorem normSq_convex : ConvexOn ℝ (univ:Set ℂ) Complex.normSq := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Complex.normSq_eq_norm_sq,smul_eq_mul]
  have ht := norm_add_le (a • x) (b • y)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] at ht
  have hu : 0≤a*‖x‖+b*‖y‖ := by positivity
  have hh : ‖a • x+b • y‖^2≤(a*‖x‖+b*‖y‖)^2 := by
    exact sq_le_sq₀ (norm_nonneg _) hu |>.mpr ht
  have hv : (a*‖x‖+b*‖y‖)^2≤a*‖x‖^2+b*‖y‖^2 := by
    have hid : a*‖x‖^2+b*‖y‖^2-(a*‖x‖+b*‖y‖)^2=a*b*(‖x‖-‖y‖)^2 := by
      rw [show b=1-a by linarith] <;> ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖-‖y‖))]
  exact hh.trans hv

/-- Exact Jensen lower bound of squared modulus by its angular average. -/
theorem boundary_submean (g:ℂ→ℂ) (hg:Differentiable ℂ g) (B:ℝ)
    (hgB:∀ z,z.re∈Icc (0:ℝ) 1→‖g z‖≤B) (θ:ℝ) (hθ:θ∈Ioo (0:ℝ) 1) :
    Complex.normSq (g θ)≤∫ t,Complex.normSq (g (diskToStrip θ (circleZ 1 t))) ∂unitMeasure := by
  let F:=fun t=>g (diskToStrip θ (circleZ 1 t))
  have hfm : Measurable F := hg.continuous.measurable.comp ((diskToStrip_measurable θ).comp (circleZ_measurable 1))
  have hb : ∀ᵐ t ∂unitMeasure,‖F t‖≤B := unit_ae_mem.mono fun t ht=>bound_boundary g B hgB θ hθ t ht
  have hi := unitIntegrable_of_bdd hfm.aestronglyMeasurable hb
  have hB:0≤B := (norm_nonneg (g 0)).trans (hgB 0 (by norm_num))
  have hsq : Integrable (Complex.normSq ∘ F) unitMeasure := by
    apply unitIntegrable_of_bdd (B:=B^2) ((Complex.continuous_normSq.measurable.comp hfm).aestronglyMeasurable)
    filter_upwards [hb] with t ht
    rw [Function.comp_apply,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
    exact sq_le_sq₀ (norm_nonneg _) hB |>.mpr ht
  have hj:=normSq_convex.map_integral_le Complex.continuous_normSq.continuousOn isClosed_univ
      (ae_of_all _ fun _=>mem_univ _) hi hsq
  rw [show ∫ t,F t ∂unitMeasure=g θ from boundary_mean g hg B hgB θ hθ] at hj
  exact hj

end TraceEntropy.Quantum.Strip

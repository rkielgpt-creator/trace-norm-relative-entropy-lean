module
public import TraceNormV2ExplicitProofAux
public import QuantumEntropyResolvent
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Topology ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I:Type*} [Fintype I] [DecidableEq I]

def rtCLM : QMat I→L[ℝ] ℝ :=
  (Complex.reLm.comp (Matrix.traceLinearMap (R:=ℂ) (n:=I) (α:=ℝ))).toContinuousLinearMap

theorem rt_bound (A:QMat I) : |rt A|≤‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖A‖ := by
  exact (rtCLM:QMat I→L[ℝ]ℝ).le_opNorm A

def spectralCLM (A:QMat I) (ha:A.IsHermitian) : (I→ℝ)→L[ℝ] QMat I :=
  ({toFun:=fun v=>(ha.eigenvectorUnitary:QMat I)*diagonal (fun i=>(v i:ℂ))*(ha.eigenvectorUnitary:QMat I)ᴴ
    map_add':=by
      intro v w
      have he : diagonal (fun i=>(((v+w) i:ℝ):ℂ))=
          diagonal (fun i=>(v i:ℂ))+diagonal (fun i=>(w i:ℂ)) := by
        ext i j
        by_cases hij:i=j <;> simp [Matrix.diagonal_apply,hij,Pi.add_apply]
      rw [he,Matrix.mul_add,Matrix.add_mul]
    map_smul':=by
      intro c v
      have he : diagonal (fun i=>(((c • v) i:ℝ):ℂ))=c • diagonal (fun i=>(v i:ℂ)) := by
        ext i j
        by_cases hij:i=j <;> simp [Matrix.diagonal_apply,hij,Pi.smul_apply,smul_eq_mul,Complex.real_smul]
      rw [he,Matrix.mul_smul,Matrix.smul_mul] <;> rfl}:
      (I→ℝ)→ₗ[ℝ] QMat I).toContinuousLinearMap

theorem resolvent_hasDerivAt (A:QMat I) (ha:A.IsHermitian) (hp:A.PosDef) (s:ℝ) (hs:0≤s) :
    HasDerivAt (resolvent A ha) (-(resolvent A ha s*resolvent A ha s)) s := by
  have hD:HasDerivAt (fun u:ℝ=>fun i=>((ha.eigenvalues i)+u)⁻¹)
      (fun i=>-((ha.eigenvalues i+s)⁻¹)^2) s := by
    apply hasDerivAt_pi.2
    intro i
    have hp':0<ha.eigenvalues i+s:=add_pos_of_pos_of_nonneg (hp.eigenvalues_pos i) hs
    convert ((hasDerivAt_id s).const_add (ha.eigenvalues i)).inv hp'.ne' using 1
    · funext u; rfl
    · simp only [id_eq]; field_simp [hp'.ne'] <;> ring
  have H:=(spectralCLM A ha).hasFDerivAt.comp_hasDerivAt s hD
  convert H using 1
  · funext u; rfl
  · unfold spectralCLM resolvent
    rw [sp_mul]
    unfold sp
    simp [Complex.ofReal_neg,pow_two,Function.comp_def]
    have hn : diagonal (fun i:I=>-(((ha.eigenvalues i:ℂ)+(s:ℂ))⁻¹*((ha.eigenvalues i:ℂ)+(s:ℂ))⁻¹)) =
        -diagonal (fun i:I=>((ha.eigenvalues i:ℂ)+(s:ℂ))⁻¹*((ha.eigenvalues i:ℂ)+(s:ℂ))⁻¹):=by
      rw [←Matrix.diagonal_neg] <;> rfl
    rw [hn,Matrix.mul_neg,Matrix.neg_mul]

/-- The paper's BKM metric is an actual improper matrix-resolvent integral.
Moving the trace inside the finite-dimensional integral is justified by
integrability proved below, not an independent hypothesis. -/
def bkmIntegrand (A X:QMat I) (ha:A.IsHermitian) (s:ℝ) : ℝ :=
  rt (X*resolvent A ha s*X*resolvent A ha s)

def bkm (A X:QMat I) (ha:A.IsHermitian) : ℝ := ∫ s in Ioi 0,bkmIntegrand A X ha s

def bkmWeighted (A X:QMat I) (ha:A.IsHermitian) (s:ℝ) : ℝ :=
  s*rt (resolvent A ha s*X*resolvent A ha s*X*resolvent A ha s)

theorem bkmIntegrand_bound (A X:QMat I) (ha:A.PosDef) (μ:ℝ) (hμ:0<μ)
    (hsp:∀ i,μ≤ha.isHermitian.eigenvalues i) (s:ℝ) (hs:0<s) :
    |bkmIntegrand A X ha.isHermitian s|≤
       ‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^2*(1/(s+μ)^2) := by
  let R:=resolvent A ha.isHermitian s
  have hR:‖R‖≤(μ+s)⁻¹:=resolvent_norm_bound A _ μ hμ hsp s hs.le
  unfold bkmIntegrand
  calc
    _≤‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X*R*X*R‖:=rt_bound _
    _≤‖(rtCLM:QMat I→L[ℝ]ℝ)‖*(‖X‖*‖R‖*‖X‖*‖R‖):=by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le X R) le_rfl) le_rfl
    _≤_:=by
      calc
        _≤‖(rtCLM:QMat I→L[ℝ]ℝ)‖*(‖X‖*(μ+s)⁻¹*‖X‖*(μ+s)⁻¹):=by gcongr
        _=_:=by rw [add_comm μ s];field_simp [show s+μ≠0 by linarith] <;> ring

theorem bkmWeighted_bound (A X:QMat I) (ha:A.PosDef) (μ:ℝ) (hμ:0<μ)
    (hsp:∀ i,μ≤ha.isHermitian.eigenvalues i) (s:ℝ) (hs:0<s) :
    |bkmWeighted A X ha.isHermitian s|≤
      ‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^2*(1/(s+μ)^2) := by
  let R:=resolvent A ha.isHermitian s
  have hR:‖R‖≤(μ+s)⁻¹:=resolvent_norm_bound A _ μ hμ hsp s hs.le
  have hP:0<μ+s:=by linarith
  unfold bkmWeighted
  rw [abs_mul,abs_of_pos hs]
  calc
    _ ≤ s*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖R*X*R*X*R‖):=by gcongr;exact rt_bound _
    _ ≤ s*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*(‖R‖*‖X‖*‖R‖*‖X‖*‖R‖)):=by
      apply mul_le_mul_of_nonneg_left _ hs.le
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le R X) le_rfl) le_rfl) le_rfl
    _ ≤ (μ+s)*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*((μ+s)⁻¹*‖X‖*(μ+s)⁻¹*‖X‖*(μ+s)⁻¹)):=by
      gcongr <;> linarith
    _ = _:=by rw [add_comm s μ];field_simp [show s+μ≠0 by linarith] <;> ring

theorem bkmIntegrand_integrable (A X:QMat I) (ha:A.PosDef) :
    IntegrableOn (bkmIntegrand A X ha.isHermitian) (Ioi 0) := by
  obtain ⟨μ,hμ,hsp⟩:=faithful_lower_eigenvalue A ha
  have hI:IntegrableOn (fun s=>‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^2*(1/(s+μ)^2)) (Ioi 0):=
    (reciprocal_power_integrable μ hμ 2 le_rfl).const_mul _
  apply hI.mono'
  · have hc:ContinuousOn (resolvent A ha.isHermitian) (Ioi 0):=fun s hs=>
      (resolvent_hasDerivAt A _ ha s hs.le).continuousAt.continuousWithinAt
    exact ((rtCLM:QMat I→L[ℝ]ℝ).continuous.comp_continuousOn
      ((((continuousOn_const.mul hc).mul continuousOn_const).mul hc))).aestronglyMeasurable measurableSet_Ioi
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact ae_of_all _ (fun s hs=>by simpa [Real.norm_eq_abs] using bkmIntegrand_bound A X ha μ hμ hsp s hs)

theorem bkmWeighted_integrable (A X:QMat I) (ha:A.PosDef) :
    IntegrableOn (bkmWeighted A X ha.isHermitian) (Ioi 0) := by
  obtain ⟨μ,hμ,hsp⟩:=faithful_lower_eigenvalue A ha
  have hI:IntegrableOn (fun s=>‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^2*(1/(s+μ)^2)) (Ioi 0):=
    (reciprocal_power_integrable μ hμ 2 le_rfl).const_mul _
  apply hI.mono'
  · have hc:ContinuousOn (resolvent A ha.isHermitian) (Ioi 0):=fun s hs=>
      (resolvent_hasDerivAt A _ ha s hs.le).continuousAt.continuousWithinAt
    exact (continuous_id.continuousOn.mul ((rtCLM:QMat I→L[ℝ]ℝ).continuous.comp_continuousOn
      ((((hc.mul continuousOn_const).mul hc).mul continuousOn_const).mul hc))).aestronglyMeasurable measurableSet_Ioi
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact ae_of_all _ (fun s hs=>by simpa [Real.norm_eq_abs] using bkmWeighted_bound A X ha μ hμ hsp s hs)

set_option maxHeartbeats 1000000 in
theorem bkmIntegrationDerivative (A X:QMat I) (ha:A.PosDef) (s:ℝ) (hs:0≤s) :
    HasDerivAt (fun u=>u*bkmIntegrand A X ha.isHermitian u)
      (bkmIntegrand A X ha.isHermitian s-2*bkmWeighted A X ha.isHermitian s) s := by
  let R:=resolvent A ha.isHermitian s
  have hR:=resolvent_hasDerivAt A ha.isHermitian ha s hs
  have hP:=((((hasDerivAt_const s X).mul hR).mul (hasDerivAt_const s X)).mul hR)
  have hT:HasDerivAt (bkmIntegrand A X ha.isHermitian)
      (rt (-X*(R*R)*X*R-X*R*X*(R*R))) s := by
    convert (rtCLM:QMat I→L[ℝ]ℝ).hasFDerivAt.comp_hasDerivAt s hP using 1 <;> simp [bkmIntegrand,rtCLM,R] <;> congr 1 <;> noncomm_ring
  have htrace1:rt (X*(R*R)*X*R)=rt (R*X*R*X*R):=by
    calc
      _=rt ((X*R)*(R*X*R)):=congrArg rt (by noncomm_ring)
      _=rt ((R*X*R)*(X*R)):=rt_mul_comm _ _
      _=_:=congrArg rt (by noncomm_ring)
  have htrace2:rt (X*R*X*(R*R))=rt (R*X*R*X*R):=by
    calc
      _=rt ((X*R*X*R)*R):=congrArg rt (by noncomm_ring)
      _=rt (R*(X*R*X*R)):=rt_mul_comm _ _
      _=_:=congrArg rt (by noncomm_ring)
  have hD:rt (-X*(R*R)*X*R-X*R*X*(R*R))= -2*rt (R*X*R*X*R):=by
    simp only [neg_mul,rt_sub,rt_neg]
    rw [htrace1,htrace2];ring
  rw [hD] at hT
  convert (hasDerivAt_id s).mul hT using 1
  · funext u; rfl
  · unfold bkmWeighted
    dsimp [R]
    ring

theorem bkmWeighted_half (A X:QMat I) (ha:A.PosDef) :
    ∫ s in Ioi 0,bkmWeighted A X ha.isHermitian s=bkm A X ha.isHermitian/2 := by
  obtain ⟨μ,hμ,hsp⟩:=faithful_lower_eigenvalue A ha
  have hlim:Tendsto (fun s=>s*bkmIntegrand A X ha.isHermitian s) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hlim':Tendsto (fun s:ℝ=>‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^2/(s+μ)) atTop (𝓝 0):=by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ μ tendsto_id)).const_mul (‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^2)
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _=>norm_nonneg _)) _ hlim'
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos hs]
    calc
      _≤s*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^2*(1/(s+μ)^2)):=by gcongr;exact bkmIntegrand_bound A X ha μ hμ hsp s hs
      _≤(s+μ)*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^2*(1/(s+μ)^2)):=by gcongr <;> linarith
      _=_:=by field_simp [show s+μ≠0 by linarith] <;> ring
  have hI:IntegrableOn (fun s=>bkmIntegrand A X ha.isHermitian s-2*bkmWeighted A X ha.isHermitian s) (Ioi 0):=
    (bkmIntegrand_integrable A X ha).sub ((bkmWeighted_integrable A X ha).const_mul 2)
  have H:=integral_Ioi_of_hasDerivAt_of_tendsto' (fun s hs=>bkmIntegrationDerivative A X ha s hs) hI hlim
  rw [integral_sub (bkmIntegrand_integrable A X ha) ((bkmWeighted_integrable A X ha).const_mul 2),
    integral_const_mul] at H
  simp only [zero_mul,sub_zero] at H
  unfold bkm
  linarith

end TraceEntropy.Quantum

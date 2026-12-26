module
public import TraceNormV2ExplicitProofAux
public import QuantumBKM
@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Topology ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I:Type*} [Fintype I] [DecidableEq I]

def mixedBKM (A B X:QMat I) (ha:A.IsHermitian) (hb:B.IsHermitian) (s:ℝ) :ℝ :=
  s*rt (resolvent A ha s*X*resolvent B hb s*X*resolvent A ha s)

theorem mixedBKM_integrable (A B X:QMat I) (ha:A.PosDef) (hb:B.PosDef)
    (μ:ℝ) (hμ:0<μ) (hspA:∀ i,μ≤ha.isHermitian.eigenvalues i)
    (hspB:∀ i,μ≤hb.isHermitian.eigenvalues i) :
    IntegrableOn (mixedBKM A B X ha.isHermitian hb.isHermitian) (Ioi 0) := by
  have hI:IntegrableOn (fun s=>‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^2*(1/(s+μ)^2)) (Ioi 0):=
    (reciprocal_power_integrable μ hμ 2 le_rfl).const_mul _
  apply hI.mono'
  · have hcA:ContinuousOn (resolvent A ha.isHermitian) (Ioi 0):=fun s hs=>
      (resolvent_hasDerivAt A _ ha s hs.le).continuousAt.continuousWithinAt
    have hcB:ContinuousOn (resolvent B hb.isHermitian) (Ioi 0):=fun s hs=>
      (resolvent_hasDerivAt B _ hb s hs.le).continuousAt.continuousWithinAt
    exact (continuous_id.continuousOn.mul ((rtCLM:QMat I→L[ℝ]ℝ).continuous.comp_continuousOn
      ((((hcA.mul continuousOn_const).mul hcB).mul continuousOn_const).mul hcA))).aestronglyMeasurable measurableSet_Ioi
  rw [ae_restrict_iff' measurableSet_Ioi]
  apply ae_of_all
  intro s hs
  change 0<s at hs
  let R:=resolvent A ha.isHermitian s
  let S:=resolvent B hb.isHermitian s
  have hR:=resolvent_norm_bound A _ μ hμ hspA s hs.le
  have hS:=resolvent_norm_bound B _ μ hμ hspB s hs.le
  have hp:0<s+μ:=by linarith
  unfold mixedBKM
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hs]
  calc
    _≤s*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖R*X*S*X*R‖):=mul_le_mul_of_nonneg_left (rt_bound _) hs.le
    _≤s*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*(‖R‖*‖X‖*‖S‖*‖X‖*‖R‖)):=by
      apply mul_le_mul_of_nonneg_left _ hs.le
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le R X) le_rfl) le_rfl) le_rfl
    _≤(s+μ)*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*((μ+s)⁻¹*‖X‖*(μ+s)⁻¹*‖X‖*(μ+s)⁻¹)):=by gcongr <;> first | positivity | linarith
    _=_:=by rw [add_comm μ s];field_simp [hp.ne'] <;> ring

theorem mixedBKM_difference_bound (A B X:QMat I) (ha:A.PosDef) (hb:B.PosDef)
    (t:ℝ) (he:B-A=t • X) (μ:ℝ) (hμ:0<μ)
    (hspA:∀ i,μ≤ha.isHermitian.eigenvalues i)
    (hspB:∀ i,μ≤hb.isHermitian.eigenvalues i) (s:ℝ) (hs:0<s) :
    |mixedBKM A B X ha.isHermitian hb.isHermitian s-bkmWeighted A X ha.isHermitian s|≤
      |t| * (‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^3)*(1/(s+μ)^3) := by
  let R:=resolvent A ha.isHermitian s
  let S:=resolvent B hb.isHermitian s
  have hR:=resolvent_norm_bound A _ μ hμ hspA s hs.le
  have hS:=resolvent_norm_bound B _ μ hμ hspB s hs.le
  have hd:S-R= -t • (R*X*S):=by
    rw [resolvent_identity A B _ _ ha hb s hs.le,he,Matrix.mul_smul,Matrix.smul_mul]
    simp only [neg_mul,smul_neg,neg_smul] <;> rfl
  have H:mixedBKM A B X ha.isHermitian hb.isHermitian s-bkmWeighted A X ha.isHermitian s=
      -t*(s*rt (R*X*R*X*S*X*R)) := by
    change s*rt (R*X*S*X*R)-s*rt (R*X*R*X*R)=_
    rw [←mul_sub,←rt_sub]
    rw [show R*X*S*X*R-R*X*R*X*R=R*X*(S-R)*X*R by noncomm_ring,hd]
    simp only [Matrix.mul_smul,Matrix.smul_mul,rt_smul]
    rw [show R*X*(R*X*S)*X*R=R*X*R*X*S*X*R by noncomm_ring]
    ring
  rw [H,abs_mul,abs_neg,abs_mul,abs_of_pos hs]
  calc
    _≤|t| * (s*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖R*X*R*X*S*X*R‖)):=by gcongr;exact rt_bound _
    _≤|t| * (s*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*(‖R‖*‖X‖*‖R‖*‖X‖*‖S‖*‖X‖*‖R‖))):=by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
      apply mul_le_mul_of_nonneg_left _ hs.le
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le R X) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl
    _≤|t| * ((s+μ)*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*((μ+s)⁻¹*‖X‖*(μ+s)⁻¹*‖X‖*(μ+s)⁻¹*‖X‖*(μ+s)⁻¹))):=by gcongr <;> first | positivity | linarith
    _=_:=by rw [add_comm μ s];field_simp [show s+μ≠0 by linarith] <;> ring

/-- Actual cubic error for the Umegaki relative entropy along a Hermitian
trace-zero displacement, with an explicit finite constant depending only
on the common reference spectral floor and the displacement norm. -/
theorem bkm_entropy_cubic_bound (ρ τ:Density I) (hρ:ρ.Faithful) (hτ:τ.Faithful)
    (X:QMat I) (t:ℝ) (he:ρ.mat-τ.mat=t • X)
    (μ:ℝ) (hμ:0<μ) (hspτ:∀ i,μ≤τ.psd.isHermitian.eigenvalues i)
    (hspρ:∀ i,μ≤ρ.psd.isHermitian.eigenvalues i) :
    |relativeEntropy ρ τ-t^2/2*bkm τ.mat X τ.psd.isHermitian|≤
      |t| ^ 3*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^3)/(2*μ^2) := by
  let A:=τ.mat
  let B:=ρ.mat
  let ha:=τ.psd.isHermitian
  let hb:=ρ.psd.isHermitian
  have H:relativeEntropy ρ τ=t^2*(∫ s in Ioi 0,mixedBKM A B X ha hb s):=by
    rw [relativeEntropy_resolvent ρ τ hρ hτ,←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro s
    unfold mixedBKM A B ha hb
    rw [he]
    simp only [Matrix.mul_smul,Matrix.smul_mul,rt_smul]
    ring
  have hM:=mixedBKM_integrable A B X hτ hρ μ hμ hspτ hspρ
  have hW:=bkmWeighted_integrable A X hτ
  have hD:IntegrableOn (fun s=>mixedBKM A B X ha hb s-bkmWeighted A X ha s) (Ioi 0):=hM.sub hW
  have hd:|∫ s in Ioi 0,mixedBKM A B X ha hb s-bkmWeighted A X ha s|≤
      |t| * (‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^3)/(2*μ^2) := by
    have hI:IntegrableOn (fun s=>|t| * (‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^3)*(1/(s+μ)^3)) (Ioi 0):=
      (reciprocal_power_integrable μ hμ 3 (by norm_num)).const_mul _
    calc
      _≤∫ s in Ioi 0,|mixedBKM A B X ha hb s-bkmWeighted A X ha s|:=abs_integral_le_integral_abs
      _≤∫ s in Ioi 0,|t| * (‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^3)*(1/(s+μ)^3):=by
        apply integral_mono_ae hD.abs hI
        change ∀ᵐ s:ℝ ∂volume.restrict (Ioi 0),
          |mixedBKM A B X ha hb s-bkmWeighted A X ha s| ≤ |t| * (‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^3)*(1/(s+μ)^3)
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact ae_of_all _ (fun s hs=>mixedBKM_difference_bound A B X hτ hρ t he μ hμ hspτ hspρ s hs)
      _=_:=by rw [integral_const_mul,reciprocal_cubic_integral μ hμ] <;> ring
  rw [H,show t^2/2*bkm A X ha=t^2*(bkm A X ha/2) by ring,←bkmWeighted_half A X hτ,←mul_sub,
    ←integral_sub hM hW,abs_mul,abs_pow]
  calc
    _≤|t| ^ 2*(|t| * (‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^3)/(2*μ^2)):=by gcongr
    _=_:=by ring

end TraceEntropy.Quantum

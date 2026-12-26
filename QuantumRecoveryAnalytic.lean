module
public import TraceNormV2ExplicitProofAux
public import QuantumRecoveryMap
@[expose] public section

open Matrix Finset Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate Topology ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I E:Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

variable (C:Channel I E) (τ ρ:Density I) (M:QMat I) (hM:M.IsHermitian)

/-- Actual rectangular analytic product. At z=0 it is the Stinespring
isometry; at z=1+it its Hilbert-Schmidt Gram matrix is the rotated Petz
state tested against the positive observable M. -/
def analyticB (z:ℂ) : Matrix (I×E) I ℂ :=
  (Channel.lift (power (C.state ρ).psd.isHermitian (z/2)*power τ.psd.isHermitian (-z/2)):QMat (I×E)) * C.V *
    power τ.psd.isHermitian (z/2)*power hM (z/2)

def analyticG (z:ℂ) : ℂ :=
  (power ρ.psd.isHermitian (1-z/2)*C.Vᴴ*analyticB C τ ρ M hM z).trace

@[simp] theorem analyticB_zero : analyticB C τ ρ M hM 0=C.V := by simp [analyticB]

theorem analyticG_zero (hρ:ρ.Faithful) : analyticG C τ ρ M hM 0=1 := by
  unfold analyticG
  rw [analyticB_zero]
  simp only [zero_div,sub_zero,power_one _ hρ]
  rw [Matrix.mul_assoc,C.VstarV,mul_one,ρ.trace_one]

/-- Exact derivative at zero of the rectangular analytic product. -/
def Bprime : Matrix (I×E) I ℂ :=
  (Channel.lift ((1/2:ℂ) • matLog (C.state ρ).psd.isHermitian+(-1/2:ℂ) • matLog τ.psd.isHermitian):QMat (I×E))*C.V+
    C.V*((1/2:ℂ) • matLog τ.psd.isHermitian+(1/2:ℂ) • matLog hM)

private theorem half_deriv {A:QMat I} (h:A.IsHermitian) (z:ℂ) :
    EntryDeriv (fun w=>power h (w/2)) ((1/2:ℂ) • (power h (z/2)*matLog h)) z := by
  convert entryDeriv_power h 0 (1/2) z using 1 <;> ext i j <;> simp [div_eq_mul_inv,mul_comm]

private theorem minusHalf_deriv {A:QMat I} (h:A.IsHermitian) (z:ℂ) :
    EntryDeriv (fun w=>power h (-w/2)) ((-1/2:ℂ) • (power h (-z/2)*matLog h)) z := by
  convert entryDeriv_power h 0 (-1/2) z using 1 <;> ext i j <;> simp [div_eq_mul_inv,mul_comm,neg_mul]

private theorem oneMinusHalf_deriv {A:QMat I} (h:A.IsHermitian) (z:ℂ) :
    EntryDeriv (fun w=>power h (1-w/2)) ((-1/2:ℂ) • (power h (1-z/2)*matLog h)) z := by
  convert entryDeriv_power h 1 (-1/2) z using 1 <;> ext i j <;> simp [div_eq_mul_inv,sub_eq_add_neg,mul_comm,neg_mul]

theorem analyticB_entryDeriv_zero : EntryDeriv (analyticB C τ ρ M hM) (Bprime C τ ρ M hM) 0 := by
  have h1:=half_deriv (C.state ρ).psd.isHermitian 0
  have h2:=minusHalf_deriv τ.psd.isHermitian 0
  have h3:=half_deriv τ.psd.isHermitian 0
  have h4:=half_deriv hM 0
  have h:=(((entryDeriv_lift (E:=E) (h1.mul h2)).mul (EntryDeriv.const C.V 0)).mul h3).mul h4
  change EntryDeriv (fun w=>(Channel.lift (power (C.state ρ).psd.isHermitian (w/2)*power τ.psd.isHermitian (-w/2)):QMat (I×E))*C.V*power τ.psd.isHermitian (w/2)*power hM (w/2)) _ 0
  simpa [Bprime,Channel.lift_add,Matrix.mul_add,Matrix.add_mul,add_assoc] using h

/-- The scalar derivative is computed by the product rule, with no
unproved derivative formula for matrix functions. -/
def Gprime : ℂ :=
  (((-1/2:ℂ) • (ρ.mat*matLog ρ.psd.isHermitian))*C.Vᴴ*C.V+
    ρ.mat*C.Vᴴ*(Bprime C τ ρ M hM)).trace

theorem analyticG_deriv_zero (hρ:ρ.Faithful) :
    HasDerivAt (analyticG C τ ρ M hM) (Gprime C τ ρ M hM) 0 := by
  have h1:=oneMinusHalf_deriv ρ.psd.isHermitian 0
  have h2:=EntryDeriv.const C.Vᴴ 0
  have h3:=analyticB_entryDeriv_zero C τ ρ M hM
  have h:=((h1.mul h2).mul h3).trace
  change HasDerivAt (fun w=>(power ρ.psd.isHermitian (1-w/2)*C.Vᴴ*analyticB C τ ρ M hM w).trace) _ 0
  simpa [Gprime,power_one _ hρ,analyticB_zero] using h

theorem analyticG_differentiable : Differentiable ℂ (analyticG C τ ρ M hM) := by
  intro z
  have h1:=half_deriv (C.state ρ).psd.isHermitian z
  have h2:=minusHalf_deriv τ.psd.isHermitian z
  have h3:=half_deriv τ.psd.isHermitian z
  have h4:=half_deriv hM z
  have hB:=(((entryDeriv_lift (E:=E) (h1.mul h2)).mul (EntryDeriv.const C.V z)).mul h3).mul h4
  have hp:=oneMinusHalf_deriv ρ.psd.isHermitian z
  have he:=((hp.mul (EntryDeriv.const C.Vᴴ z)).mul hB).trace
  exact he.differentiableAt

theorem Gprime_identity : 2*(Gprime C τ ρ M hM).re=rt (ρ.mat*matLog hM)-Sigma C τ ρ := by
  let X:=matLog (C.state ρ).psd.isHermitian
  let Y:=matLog τ.psd.isHermitian
  let Z:=matLog hM
  let R:=matLog ρ.psd.isHermitian
  have hv : C.Vᴴ*C.V=1 := C.VstarV
  have hb : C.Vᴴ*Bprime C τ ρ M hM =
      C.adjoint ((1/2:ℂ) • X+(-1/2:ℂ) • Y)+((1/2:ℂ) • Y+(1/2:ℂ) • Z) := by
    unfold Bprime
    change C.Vᴴ*(Channel.lift ((1/2:ℂ) • X+(-1/2:ℂ) • Y)*C.V+C.V*((1/2:ℂ) • Y+(1/2:ℂ) • Z)) = _
    rw [Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,C.V_lift,hv,one_mul]
  have he : Gprime C τ ρ M hM=
      (((-1/2:ℂ) • (ρ.mat*R))+ρ.mat*(C.adjoint ((1/2:ℂ) • X+(-1/2:ℂ) • Y)+((1/2:ℂ) • Y+(1/2:ℂ) • Z))).trace := by
    unfold Gprime
    rw [Matrix.mul_assoc _ C.Vᴴ C.V,hv,mul_one,Matrix.mul_assoc _ C.Vᴴ _,hb]
  rw [he,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,
    ←C.trace_dual,Matrix.mul_add,Matrix.trace_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.trace_smul,Matrix.trace_smul,Matrix.mul_add,Matrix.trace_add,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul]
  unfold Sigma relativeEntropy
  rw [entropyTrace_eq_log,entropyTrace_eq_log]
  simp [rt,X,Y,Z,R,Channel.state,Complex.add_re,Complex.mul_re,Complex.div_re,Complex.normSq_apply]
  ring

/-- Half power on the imaginary boundary is unitary. -/
private theorem half_imag_isom {A:QMat I} (h:A.IsHermitian) (t:ℝ) :
    (power h ((t:ℂ)*Complex.I/2))ᴴ*power h ((t:ℂ)*Complex.I/2)=1 := by
  convert power_imag_unitary h (t/2) using 1 <;> congr 1 <;> push_cast <;> ring

private theorem minusHalf_imag_isom {A:QMat I} (h:A.IsHermitian) (t:ℝ) :
    (power h (-((t:ℂ)*Complex.I)/2))ᴴ*power h (-((t:ℂ)*Complex.I)/2)=1 := by
  convert power_imag_unitary h (-t/2) using 1 <;> congr 1 <;> push_cast <;> ring

theorem analyticB_left_isometry (t:ℝ) :
    (analyticB C τ ρ M hM ((t:ℂ)*Complex.I))ᴴ*analyticB C τ ρ M hM ((t:ℂ)*Complex.I)=1 := by
  unfold analyticB
  apply isometry_mul
  · apply isometry_mul
    · apply isometry_mul
      · rw [Channel.lift_star,←Channel.lift_mul]
        rw [isometry_mul _ _ (half_imag_isom _ t) (minusHalf_imag_isom _ t)]
        exact Channel.lift_one
      · exact C.VstarV
    · exact half_imag_isom _ t
  · exact half_imag_isom _ t

/-- The left-boundary scalar satisfies squared modulus at most one.
Both rectangular vectors have unit Hilbert-Schmidt squared norm. -/
theorem analyticG_left (hρ:ρ.Faithful) (t:ℝ) :
    Complex.normSq (analyticG C τ ρ M hM ((t:ℂ)*Complex.I))≤1 := by
  let U:=C.V*power ρ.psd.isHermitian ((1+(t:ℂ)*Complex.I)/2)
  let W:=analyticB C τ ρ M hM ((t:ℂ)*Complex.I)*power ρ.psd.isHermitian (1/2)
  have hu : Uᴴ*U=ρ.mat := by
    unfold U
    rw [hs_isometry_right _ _ C.VstarV,power_half_star_mul _ t hρ]
  have hw : Wᴴ*W=ρ.mat := by
    unfold W
    rw [hs_isometry_right _ _ (analyticB_left_isometry C τ ρ M hM t),power_conj]
    rw [show star (1/2:ℂ)=(1/2:ℂ) by norm_num,←power_add]
    rw [show (1/2:ℂ)+1/2=1 by ring,power_one _ hρ]
  have he : (Uᴴ*W).trace=analyticG C τ ρ M hM ((t:ℂ)*Complex.I) := by
    unfold U W analyticG
    rw [Matrix.conjTranspose_mul,power_conj]
    rw [show star ((1+(t:ℂ)*Complex.I)/2)=(1-(t:ℂ)*Complex.I)/2 by simp [Complex.star_def] <;> ring]
    rw [show power ρ.psd.isHermitian ((1-(t:ℂ)*Complex.I)/2)*C.Vᴴ *
      (analyticB C τ ρ M hM ((t:ℂ)*Complex.I)*power ρ.psd.isHermitian (1/2))=
        (power ρ.psd.isHermitian ((1-(t:ℂ)*Complex.I)/2)*C.Vᴴ*analyticB C τ ρ M hM ((t:ℂ)*Complex.I))*power ρ.psd.isHermitian (1/2) by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_cycle,←Matrix.mul_assoc,←power_add]
    congr 2 <;> ring
  rw [←he]
  have h:=hs_cauchy U W
  simpa [hu,hw,ρ.rt_one] using h

/-- Right-boundary Gram trace is exactly the rotated recovery expectation. -/
theorem analyticB_right_trace (hτ:τ.Faithful) (hout:(C.state ρ).Faithful) (hm:M.PosDef) (t:ℝ) :
    rt ((analyticB C τ ρ M hM (1+(t:ℂ)*Complex.I))ᴴ*analyticB C τ ρ M hM (1+(t:ℂ)*Complex.I))=
      rt (M*rotated C τ t (C.apply ρ.mat)) := by
  let z:ℂ:=1+(t:ℂ)*Complex.I
  let P:=power (C.state ρ).psd.isHermitian (z/2)
  let Q:=power τ.psd.isHermitian (-z/2)
  let T:=power τ.psd.isHermitian (z/2)
  let W:=power hM (z/2)
  let X:=C.apply ρ.mat
  have hp : Pᴴ*P=X := power_half_star_mul _ t hout
  have hw : W*Wᴴ=M := by
    unfold W z
    rw [power_conj,←power_add]
    rw [show (1+(t:ℂ)*Complex.I)/2+star ((1+(t:ℂ)*Complex.I)/2)=1 by simp [Complex.star_def]; ring,power_one _ hm]
  have hQ : Qᴴ=petzInverse τ t := by unfold Q z petzInverse; rw [power_conj]; congr 1; simp [Complex.star_def] <;> ring
  have hT : Tᴴ=petzLeft τ t := by unfold T z petzLeft; rw [power_conj]; congr 1; simp [Complex.star_def] <;> ring
  have hG : (analyticB C τ ρ M hM z)ᴴ*analyticB C τ ρ M hM z =
      Wᴴ*(Tᴴ*(C.adjoint (Qᴴ*X*Q))*T)*W := by
    change (Channel.lift (P*Q)*C.V*T*W)ᴴ*(Channel.lift (P*Q)*C.V*T*W)=_
    have hL:(Channel.lift (P*Q):QMat (I×E))ᴴ=Channel.lift Qᴴ*Channel.lift Pᴴ:=by
      rw [Channel.lift_star,Matrix.conjTranspose_mul,Channel.lift_mul]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hL]
    calc
      _=Wᴴ*(Tᴴ*(C.Vᴴ*(Channel.lift (Qᴴ*(Pᴴ*P)*Q):QMat (I×E))*C.V)*T)*W := by
        simp only [Channel.lift_mul,Matrix.mul_assoc]
      _=Wᴴ*(Tᴴ*(C.adjoint (Qᴴ*X*Q))*T)*W := by rw [hp,C.V_lift]
  -- The conjugate powers are exactly the opposite orientation of T,Q.
  have hQ' : Q=(petzInverse τ t)ᴴ := by rw [←hQ,Matrix.conjTranspose_conjTranspose]
  have hT' : T=(petzLeft τ t)ᴴ := by rw [←hT,Matrix.conjTranspose_conjTranspose]
  rw [hG,hQ,hQ',hT,hT']
  change rt (Wᴴ*rotated C τ t X*W)=rt (M*rotated C τ t X)
  unfold rt
  rw [Matrix.trace_mul_cycle,hw]

theorem analyticG_right (hτ:τ.Faithful) (hρ:ρ.Faithful) (hout:(C.state ρ).Faithful)
    (hm:M.PosDef) (t:ℝ) : Complex.normSq (analyticG C τ ρ M hM (1+(t:ℂ)*Complex.I))≤
      rt (M*rotated C τ t (C.apply ρ.mat)) := by
  let U:=C.V*power ρ.psd.isHermitian ((1+(t:ℂ)*Complex.I)/2)
  let W:=analyticB C τ ρ M hM (1+(t:ℂ)*Complex.I)
  have hu : Uᴴ*U=ρ.mat := by unfold U; rw [hs_isometry_right _ _ C.VstarV,power_half_star_mul _ t hρ]
  have he : (Uᴴ*W).trace=analyticG C τ ρ M hM (1+(t:ℂ)*Complex.I) := by
    unfold U W analyticG
    rw [Matrix.conjTranspose_mul,power_conj]
    rw [show star ((1+(t:ℂ)*Complex.I)/2)=1-(1+(t:ℂ)*Complex.I)/2 by simp [Complex.star_def]; ring]
  have h := hs_cauchy U W
  rw [he,hu,ρ.rt_one,one_mul] at h
  exact h.trans_eq (analyticB_right_trace C τ ρ M hM hτ hout hm t)

end TraceEntropy.Quantum

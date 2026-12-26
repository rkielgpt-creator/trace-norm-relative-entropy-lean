module
public import TraceNormV2ExplicitProofAux
public import QuantumHilbertSchmidt
public import QuantumStripDerivative
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section

open Matrix Finset Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate Topology ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I E:Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

/-- Actual matrix quadratic form, not an entropy assumption. -/
def quad (A:QMat I) (x:I→ℂ) : ℂ := star x ⬝ᵥ (A*ᵥx)

theorem quad_conjugate (A K:QMat I) (x:I→ℂ) :
    quad (K*A*Kᴴ) x=quad A (Kᴴ*ᵥx) := by
  unfold quad
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.star_mulVec]
  simp

theorem quad_channel_sum (C:Channel I E) (A:QMat I) (x:I→ℂ) :
    quad (C.apply A) x=∑ e,quad A ((C.K e)ᴴ*ᵥx) := by
  unfold Channel.apply quad
  rw [Matrix.sum_mulVec,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact quad_conjugate A (C.K e) x

/-- Exact finite-entry form of the quadratic expression. -/
theorem quad_entries (A:QMat I) (x:I→ℂ) :
    quad A x=∑ i:I,∑ j:I,star (x i)*A i j*x j := by
  simp only [quad,Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum,←mul_assoc]

/-- Faithful input remains faithful when the channel has a faithful fixed
point: every nonzero test vector has a nonzero adjoint-Kraus image. -/
theorem output_faithful (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ)
    (hτ:τ.Faithful) (hρ:ρ.Faithful) : (C.state ρ).Faithful := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (C.apply_psd ρ.mat ρ.psd).isHermitian
  intro x hx
  change 0<quad (C.apply ρ.mat) x
  rw [quad_channel_sum]
  have hnon : ∀ e,0≤quad ρ.mat ((C.K e)ᴴ*ᵥx) := fun e=>ρ.psd.dotProduct_mulVec_nonneg _
  have hex : ∃ e, (C.K e)ᴴ*ᵥx≠0 := by
    by_contra! hh
    have ht : quad (C.apply τ.mat) x=0 := by
      rw [quad_channel_sum]
      simp [hh,quad]
    rw [hfix] at ht
    exact (hτ.dotProduct_mulVec_pos hx).ne' ht
  obtain ⟨e,he⟩ := hex
  have hp : 0<quad ρ.mat ((C.K e)ᴴ*ᵥx) := hρ.dotProduct_mulVec_pos he
  apply RCLike.pos_iff.mpr
  constructor
  · change 0<Complex.re (∑ e,quad ρ.mat ((C.K e)ᴴ*ᵥx))
    rw [Complex.re_sum]
    exact Finset.sum_pos' (fun j hj=>(RCLike.nonneg_iff.mp (hnon j)).1)
      ⟨e,mem_univ _,(RCLike.pos_iff.mp hp).1⟩
  · change Complex.im (∑ e,quad ρ.mat ((C.K e)ᴴ*ᵥx))=0
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun j hj=>(RCLike.nonneg_iff.mp (hnon j)).2

/-- The orientation t↦-t of the standard rotated Petz family is chosen to
match the analytic strip's right boundary; its averaging law is symmetric. -/
def petzLeft (τ:Density I) (t:ℝ) := power τ.matHermitianCertificate ((1-(t:ℂ)*Complex.I)/2)
def petzInverse (τ:Density I) (t:ℝ) := power τ.matHermitianCertificate (-((1-(t:ℂ)*Complex.I)/2))

theorem petzLeft_star (τ:Density I) (t:ℝ) :
    (petzLeft τ t)ᴴ=power τ.psd.isHermitian ((1+(t:ℂ)*Complex.I)/2) := by
  unfold petzLeft
  rw [power_conj]
  congr 1
  simp [Complex.star_def]

theorem petzInverse_star (τ:Density I) (t:ℝ) :
    (petzInverse τ t)ᴴ=power τ.psd.isHermitian (-((1+(t:ℂ)*Complex.I)/2)) := by
  unfold petzInverse
  rw [power_conj]
  congr 1
  simp [Complex.star_def]

theorem petzLeft_gram (τ:Density I) (t:ℝ) (hτ:τ.Faithful) :
    (petzLeft τ t)ᴴ*petzLeft τ t=τ.mat := by
  rw [petzLeft_star,petzLeft,←power_add]
  rw [show (1+(t:ℂ)*Complex.I)/2+(1-(t:ℂ)*Complex.I)/2=1 by ring,power_one _ hτ]

theorem petzLeft_gram' (τ:Density I) (t:ℝ) (hτ:τ.Faithful) :
    petzLeft τ t*(petzLeft τ t)ᴴ=τ.mat := by
  rw [petzLeft_star,petzLeft,←power_add]
  rw [show (1-(t:ℂ)*Complex.I)/2+(1+(t:ℂ)*Complex.I)/2=1 by ring,power_one _ hτ]

theorem petzInverse_ref (τ:Density I) (t:ℝ) (hτ:τ.Faithful) :
    petzInverse τ t*τ.mat*(petzInverse τ t)ᴴ=1 := by
  rw [petzInverse_star,petzInverse]
  calc
    _=power τ.psd.isHermitian (-((1-(t:ℂ)*Complex.I)/2))*power τ.psd.isHermitian 1*
      power τ.psd.isHermitian (-((1+(t:ℂ)*Complex.I)/2)) := by rw [power_one _ hτ]
    _=1:=by
      rw [←power_add,←power_add]
      rw [show -((1-(t:ℂ)*Complex.I)/2)+1+-((1+(t:ℂ)*Complex.I)/2)=0 by ring,power_zero]

theorem petzInverse_ref' (τ:Density I) (t:ℝ) (hτ:τ.Faithful) :
    (petzInverse τ t)ᴴ*τ.mat*petzInverse τ t=1 := by
  rw [petzInverse_star,petzInverse]
  calc
    _=power τ.psd.isHermitian (-((1+(t:ℂ)*Complex.I)/2))*power τ.psd.isHermitian 1*
      power τ.psd.isHermitian (-((1-(t:ℂ)*Complex.I)/2)) := by rw [power_one _ hτ]
    _=1:=by
      rw [←power_add,←power_add]
      rw [show -((1+(t:ℂ)*Complex.I)/2)+1+-((1-(t:ℂ)*Complex.I)/2)=0 by ring,power_zero]

/-- Explicit rotated Petz map for a channel preserving τ. -/
def rotated (C:Channel I E) (τ:Density I) (t:ℝ) (A:QMat I) : QMat I :=
  petzLeft τ t*C.adjoint (petzInverse τ t*A*(petzInverse τ t)ᴴ)*(petzLeft τ t)ᴴ

theorem rotated_add (C:Channel I E) (τ:Density I) (t:ℝ) (A B:QMat I) :
    rotated C τ t (A+B)=rotated C τ t A+rotated C τ t B := by
  simp [rotated,Matrix.mul_add,Matrix.add_mul,C.adjoint_add]

theorem rotated_smul (C:Channel I E) (τ:Density I) (t:ℝ) (c:ℂ) (A:QMat I) :
    rotated C τ t (c • A)=c • rotated C τ t A := by
  simp [rotated,Matrix.mul_smul,Matrix.smul_mul,C.adjoint_smul]

theorem rotated_psd (C:Channel I E) (τ:Density I) (t:ℝ) (A:QMat I) (ha:A.PosSemidef) :
    (rotated C τ t A).PosSemidef := by
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply C.adjoint_psd
  exact ha.mul_mul_conjTranspose_same _

theorem rotated_trace (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful)
    (t:ℝ) (A:QMat I) : (rotated C τ t A).trace=A.trace := by
  let T:=petzLeft τ t
  let L:=petzInverse τ t
  let X:=L*A*Lᴴ
  change (T*C.adjoint X*Tᴴ).trace=A.trace
  calc
    (T*C.adjoint X*Tᴴ).trace=(Tᴴ*T*C.adjoint X).trace := Matrix.trace_mul_cycle _ _ _
    _=(τ.mat*C.adjoint X).trace := by rw [petzLeft_gram τ t hτ]
    _=(C.apply τ.mat*X).trace := (C.trace_dual τ.mat X).symm
    _=(τ.mat*(L*A*Lᴴ)).trace := by rw [hfix]
    _=(Lᴴ*τ.mat*L*A).trace := by
      rw [show τ.mat*(L*A*Lᴴ)=(τ.mat*L*A)*Lᴴ by simp only [Matrix.mul_assoc],Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    _=A.trace := by rw [petzInverse_ref' τ t hτ,one_mul]

theorem rotated_fixed (C:Channel I E) (τ:Density I) (hτ:τ.Faithful) (t:ℝ) :
    rotated C τ t τ.mat=τ.mat := by
  unfold rotated
  rw [petzInverse_ref τ t hτ,C.adjoint_one,mul_one,petzLeft_gram' τ t hτ]

/-- Stinespring expression of the same map, analytic continuation in z.
At z=it it is exactly the rotated Petz map. -/
def rotatedAnalytic (C:Channel I E) (τ:Density I) (z:ℂ) (A:QMat I) : QMat I :=
  power τ.psd.isHermitian ((1-z)/2) * C.Vᴴ * (Channel.lift
    (power τ.psd.isHermitian (-((1-z)/2))*A*power τ.psd.isHermitian (-((1+z)/2))):QMat (I×E))
    * C.V * power τ.psd.isHermitian ((1+z)/2)

theorem rotatedAnalytic_eq (C:Channel I E) (τ:Density I) (t:ℝ) (A:QMat I) :
    rotatedAnalytic C τ ((t:ℂ)*Complex.I) A=rotated C τ t A := by
  unfold rotatedAnalytic rotated
  rw [petzLeft_star,petzInverse_star,petzLeft,petzInverse]
  rw [show power τ.psd.isHermitian ((1-(t:ℂ)*Complex.I)/2)*C.Vᴴ*Channel.lift
        (power τ.psd.isHermitian (-((1-(t:ℂ)*Complex.I)/2))*A*power τ.psd.isHermitian (-((1+(t:ℂ)*Complex.I)/2)))*C.V
      =power τ.psd.isHermitian ((1-(t:ℂ)*Complex.I)/2)*(C.Vᴴ*Channel.lift
        (power τ.psd.isHermitian (-((1-(t:ℂ)*Complex.I)/2))*A*power τ.psd.isHermitian (-((1+(t:ℂ)*Complex.I)/2)))*C.V) by simp only [Matrix.mul_assoc]]
  rw [C.V_lift]

/-- Uniform entry bound of the analytic continuation, obtained entirely
from complex spectral exponentials and finite matrix multiplication. -/
theorem rotatedAnalytic_bound (C:Channel I E) (τ:Density I) (A:QMat I) :
    ∃ B,EntryBound (m:=I) (n:=I) (fun z=>rotatedAnalytic C τ z A) B := by
  obtain ⟨b1,h1⟩:=affine_power_bound τ.psd.isHermitian (1/2) (-1/2)
  obtain ⟨b2,h2⟩:=affine_power_bound τ.psd.isHermitian (-1/2) (1/2)
  obtain ⟨b3,h3⟩:=affine_power_bound τ.psd.isHermitian (-1/2) (-1/2)
  obtain ⟨b4,h4⟩:=affine_power_bound τ.psd.isHermitian (1/2) (1/2)
  obtain ⟨bc,hc⟩:=EntryBound.const C.Vᴴ
  obtain ⟨bd,hd⟩:=EntryBound.const C.V
  obtain ⟨ba,ha⟩:=EntryBound.const A
  have hE := lift_bound (E:=E) ((h2.mul ha).mul h3)
  have h:=(((h1.mul hc).mul hE).mul hd).mul h4
  have heq : (fun z=>rotatedAnalytic C τ z A)=(fun z=>
      power τ.psd.isHermitian (((1/2:ℝ):ℂ)+((-1/2:ℝ):ℂ)*z)*C.Vᴴ*
      (Channel.lift (power τ.psd.isHermitian (((-1/2:ℝ):ℂ)+((1/2:ℝ):ℂ)*z)*A*
        power τ.psd.isHermitian (((-1/2:ℝ):ℂ)+((-1/2:ℝ):ℂ)*z)):QMat (I×E))*C.V*
      power τ.psd.isHermitian (((1/2:ℝ):ℂ)+((1/2:ℝ):ℂ)*z)) := by
    funext z
    unfold rotatedAnalytic
    have e1:(1-z)/2=((1/2:ℝ):ℂ)+((-1/2:ℝ):ℂ)*z:=by push_cast; ring
    have e2:-((1-z)/2)=((-1/2:ℝ):ℂ)+((1/2:ℝ):ℂ)*z:=by push_cast; ring
    have e3:-((1+z)/2)=((-1/2:ℝ):ℂ)+((-1/2:ℝ):ℂ)*z:=by push_cast; ring
    have e4:(1+z)/2=((1/2:ℝ):ℂ)+((1/2:ℝ):ℂ)*z:=by push_cast; ring
    rw [e2,e3,e1,e4]
  rw [heq]
  exact ⟨_,h⟩

theorem rotated_bound (C:Channel I E) (τ:Density I) (A:QMat I) :
    ∃ B:ℝ,0≤B∧∀ t:ℝ,∀ i j,‖rotated C τ t A i j‖≤B := by
  obtain ⟨B,hB⟩:=rotatedAnalytic_bound C τ A
  refine ⟨B,hB.1,?_⟩
  intro t i j
  rw [←rotatedAnalytic_eq]
  exact hB.2 ((t:ℂ)*Complex.I) (by simp [Complex.mul_re]) i j

/-- Holomorphic spectral powers are coordinatewise continuous along the
imaginary axis. -/
theorem power_along_continuous {A:QMat I} (h:A.IsHermitian) (a b:ℝ) (i j:I) :
    Continuous (fun t:ℝ=>power h ((a:ℂ)+(b:ℂ)*((t:ℂ)*Complex.I)) i j) := by
  have hp : Continuous (fun z:ℂ=>power h ((a:ℂ)+(b:ℂ)*z) i j) :=
    continuous_iff_continuousAt.mpr fun z=>(power_entry_deriv h (a:ℂ) (b:ℂ) z i j).continuousAt
  exact hp.comp (by fun_prop)

theorem rotated_continuous (C:Channel I E) (τ:Density I) (A:QMat I) (i j:I) :
    Continuous (fun t:ℝ=>rotated C τ t A i j) := by
  have hl : ∀ i j,Continuous (fun t:ℝ=>petzLeft τ t i j) := by
    intro i j
    convert power_along_continuous τ.psd.isHermitian (1/2) (-1/2) i j using 1
    ext t; unfold petzLeft; congr 1 <;> push_cast <;> ring
  have hi : ∀ i j,Continuous (fun t:ℝ=>petzInverse τ t i j) := by
    intro i j
    convert power_along_continuous τ.psd.isHermitian (-1/2) (1/2) i j using 1
    ext t; unfold petzInverse; congr 1 <;> push_cast <;> ring
  unfold rotated Channel.adjoint
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.conjTranspose_apply]
  fun_prop

/-- Entrywise average over the standard logistic angular image of the
uniform unit interval. It is explicit, not postulated by recoverability. -/
def recoveredMap (C:Channel I E) (τ:Density I) (A:QMat I) : QMat I :=
  fun i j=>∫ v,rotated C τ (Strip.limitingParam v) A i j ∂Strip.unitMeasure

theorem recovered_integrable (C:Channel I E) (τ:Density I) (A:QMat I) (i j:I) :
    Integrable (fun v=>rotated C τ (Strip.limitingParam v) A i j) Strip.unitMeasure := by
  obtain ⟨B,hB,h⟩:=rotated_bound C τ A
  apply Strip.unitIntegrable_of_bdd
  · exact ((rotated_continuous C τ A i j).measurable.comp Strip.limitingParam_measurable).aestronglyMeasurable
  · exact ae_of_all _ fun v=>h (Strip.limitingParam v) i j

theorem recovered_add (C:Channel I E) (τ:Density I) (A B:QMat I) :
    recoveredMap C τ (A+B)=recoveredMap C τ A+recoveredMap C τ B := by
  ext i j
  simp only [recoveredMap,rotated_add,Matrix.add_apply]
  exact integral_add (recovered_integrable C τ A i j) (recovered_integrable C τ B i j)

theorem recovered_smul (C:Channel I E) (τ:Density I) (c:ℂ) (A:QMat I) :
    recoveredMap C τ (c • A)=c • recoveredMap C τ A := by
  ext i j
  simp only [recoveredMap,rotated_smul,Matrix.smul_apply,smul_eq_mul]
  exact integral_const_mul c _

theorem recovered_trace (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) (A:QMat I) :
    (recoveredMap C τ A).trace=A.trace := by
  change (∑ i,∫ v,rotated C τ (Strip.limitingParam v) A i i ∂Strip.unitMeasure)=A.trace
  rw [←integral_finsetSum]
  · have he : ∀ v,∑ i,rotated C τ (Strip.limitingParam v) A i i=A.trace := fun v=>rotated_trace C τ hfix hτ _ A
    simp [he]
  · intro i hi
    exact recovered_integrable C τ A i i

theorem recovered_fixed (C:Channel I E) (τ:Density I) (hτ:τ.Faithful) :
    recoveredMap C τ τ.mat=τ.mat := by
  ext i j
  simp [recoveredMap,rotated_fixed C τ hτ]

theorem recovered_hermitian (C:Channel I E) (τ:Density I) (A:QMat I) (ha:A.PosSemidef) :
    (recoveredMap C τ A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,recoveredMap]
  change (starRingEnd ℂ) (∫ v,rotated C τ (Strip.limitingParam v) A j i ∂Strip.unitMeasure)=_
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards with v
  exact congrFun (congrFun (rotated_psd C τ (Strip.limitingParam v) A ha).isHermitian i) j

theorem recovered_quad (C:Channel I E) (τ:Density I) (A:QMat I) (x:I→ℂ) :
    quad (recoveredMap C τ A) x=∫ v,quad (rotated C τ (Strip.limitingParam v) A) x ∂Strip.unitMeasure := by
  simp_rw [quad_entries,recoveredMap]
  calc
    (∑ i,∑ j,star (x i)*(∫ v,rotated C τ (Strip.limitingParam v) A i j ∂Strip.unitMeasure)*x j)
      =∑ i,∑ j,∫ v,star (x i)*rotated C τ (Strip.limitingParam v) A i j*x j ∂Strip.unitMeasure := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [integral_mul_const,integral_const_mul]
    _=∑ i,∫ v,∑ j,star (x i)*rotated C τ (Strip.limitingParam v) A i j*x j ∂Strip.unitMeasure := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum]
      intro j hj
      exact ((recovered_integrable C τ A i j).const_mul _).mul_const _
    _=∫ v,∑ i,∑ j,star (x i)*rotated C τ (Strip.limitingParam v) A i j*x j ∂Strip.unitMeasure := by
      rw [integral_finsetSum]
      intro i hi
      exact integrable_finsetSum _ fun j hj=>((recovered_integrable C τ A i j).const_mul _).mul_const _

theorem recovered_psd (C:Channel I E) (τ:Density I) (A:QMat I) (ha:A.PosSemidef) :
    (recoveredMap C τ A).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (recovered_hermitian C τ A ha)
  intro x
  change 0≤quad (recoveredMap C τ A) x
  rw [recovered_quad]
  have hi : Integrable (fun v=>quad (rotated C τ (Strip.limitingParam v) A) x) Strip.unitMeasure := by
    simp_rw [quad_entries]
    exact integrable_finsetSum _ fun i hi=>integrable_finsetSum _ fun j hj=>
      ((recovered_integrable C τ A i j).const_mul _).mul_const _
  apply RCLike.nonneg_iff.mpr
  constructor
  · rw [←integral_re hi]
    apply integral_nonneg
    intro v
    exact (RCLike.nonneg_iff.mp ((rotated_psd C τ (Strip.limitingParam v) A ha).dotProduct_mulVec_nonneg x)).1
  · rw [←integral_im hi]
    have he : ∀ v,(quad (rotated C τ (Strip.limitingParam v) A) x).im=0 := fun v=>
      (RCLike.nonneg_iff.mp ((rotated_psd C τ (Strip.limitingParam v) A ha).dotProduct_mulVec_nonneg x)).2
    simp [he]

/-- The actual averaged Petz map acts as a positive trace-preserving map,
with exact fixed reference. Its contractivity follows from QuantumChannel. -/
def recoveryTP (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) : PositiveTP I where
  lin := {toFun:=recoveredMap C τ,map_add':=recovered_add C τ,map_smul':=recovered_smul C τ}
  positive := recovered_psd C τ
  trace_preserving := recovered_trace C τ hfix hτ

 theorem recovery_fixes (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) :
    (recoveryTP C τ hfix hτ).state τ=τ := by
  cases τ
  simp only [PositiveTP.state,recoveryTP,Density.mk.injEq,LinearMap.coe_mk]
  exact recovered_fixed C _ hτ

end TraceEntropy.Quantum

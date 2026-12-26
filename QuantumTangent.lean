module
public import TraceNormV2ExplicitProofAux
public import QuantumBKMExpansion
public import QuantumEnvelope
@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Topology ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I E:Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

theorem traceNorm_neg (A:QMat I) (ha:A.IsHermitian) (htr:rt A=0) :
    traceNorm (-A) ha.neg=traceNorm A ha := by
  have hneg:rt (-A)=0:=by simp [htr]
  apply le_antisymm
  · let P:=helstrom (-A) ha.neg
    have hP:=helstrom_effect (-A) ha.neg
    have hP':IsEffect (1-P):=⟨hP.2,by simpa using hP.1⟩
    have h:=helstrom_exact (-A) ha.neg hneg
    have hh:=effect_trace_upper A (1-P) ha htr hP'
    change rt (P*(-A))=traceNorm (-A) ha.neg/2 at h
    rw [Matrix.mul_neg,rt_neg] at h
    rw [Matrix.sub_mul,one_mul,rt_sub,htr] at hh
    linarith
  · let P:=helstrom A ha
    have hP:=helstrom_effect A ha
    have hP':IsEffect (1-P):=⟨hP.2,by simpa using hP.1⟩
    have h:=helstrom_exact A ha htr
    have hh:=effect_trace_upper (-A) (1-P) ha.neg hneg hP'
    change rt (P*A)=traceNorm A ha/2 at h
    rw [Matrix.sub_mul,one_mul,rt_sub,hneg,Matrix.mul_neg,rt_neg] at hh
    linarith

theorem traceNorm_nonnegative_smul (A:QMat I) (ha:A.IsHermitian) (htr:rt A=0) (t:ℝ) (ht:0≤t) :
    traceNorm (t • A) (ha.smul (by simp : star t=t))=t*traceNorm A ha := by
  let hB: (t • A).IsHermitian:=ha.smul (by simp : star t=t)
  have hBt:rt (t • A)=0:=by simp [htr]
  have hp:traceNorm (t • A) hB/2=rt (helstrom (t • A) hB*(t • A)):=
    (helstrom_exact _ hB hBt).symm
  have he:=effect_trace_upper A (helstrom (t • A) hB) ha htr (helstrom_effect _ hB)
  rw [Matrix.mul_smul,rt_smul] at hp
  have hu:=mul_le_mul_of_nonneg_left he ht
  have hL:=helstrom_exact A ha htr
  have hU:=effect_trace_upper (t • A) (helstrom A ha) hB hBt (helstrom_effect _ ha)
  rw [Matrix.mul_smul,rt_smul,hL] at hU
  linarith

theorem traceNorm_congr {A B:QMat I} (ha:A.IsHermitian) (hb:B.IsHermitian) (he:A=B) :
    traceNorm A ha=traceNorm B hb := by
  rw [traceNorm_eq_cfc_abs,traceNorm_eq_cfc_abs,he]

theorem traceNorm_real_smul (A:QMat I) (ha:A.IsHermitian) (htr:rt A=0) (t:ℝ) :
    traceNorm (t • A) (ha.smul (by simp : star t=t))=|t| * traceNorm A ha := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact traceNorm_nonnegative_smul A ha htr t ht
  · rw [abs_of_nonpos ht]
    have he:t • A=(-t) • (-A):=by simp
    calc
      _=traceNorm ((-t) • (-A)) (ha.neg.smul (by simp : star (-t)=-t)):=traceNorm_congr _ _ he
      _=(-t)*traceNorm (-A) ha.neg:=traceNorm_nonnegative_smul (-A) ha.neg (by simp [htr]) (-t) (by linarith)
      _=_:=by rw [traceNorm_neg A ha htr]

/-- Equality of literal densities is equality of their matrices, since the
positive trace witnesses are propositions. -/
theorem density_eq_of_mat {ρ σ:Density I} (h:ρ.mat=σ.mat) : ρ=σ := by
  cases ρ
  cases σ
  simp only [Density.mk.injEq]
  exact h

/-- The perturbation is an actual density for small t. Away from that
neighborhood use the reference only to make the parameterization total. -/
def perturbation (τ:Density I) (X:QMat I) (hX:X.IsHermitian) (htr:rt X=0) (t:ℝ) : Density I := by
  classical
  exact if hp:(τ.mat+t • X).PosDef then ⟨τ.mat+t • X,hp.posSemidef,by
    have hx:X.trace=0:=by
      have him:(X.trace).im=0:=by
        have H:star X.trace=X.trace:=by rw [←Matrix.trace_conjTranspose,hX.eq]
        exact Complex.conj_eq_iff_im.mp H
      exact Complex.ext htr him
    rw [Matrix.trace_add,Matrix.trace_smul,τ.trace_one,hx,smul_zero,add_zero]⟩
  else τ

theorem perturbation_mat (τ:Density I) (X:QMat I) (hX:X.IsHermitian) (htr:rt X=0) (t:ℝ)
    (hp:(τ.mat+t • X).PosDef) :
    (perturbation τ X hX htr t).mat=τ.mat+t • X:=by simp [perturbation,hp]

theorem perturbation_faithful (τ:Density I) (hτ:τ.Faithful) (X:QMat I) (hX:X.IsHermitian) (htr:rt X=0) (t:ℝ) :
    (perturbation τ X hX htr t).Faithful := by unfold Density.Faithful perturbation;split <;> assumption

theorem perturbation_small (τ:Density I) (hτ:τ.Faithful) (X:QMat I) (hX:X.IsHermitian)
    (htr:rt X=0) (t:ℝ) (μ:ℝ) (hμ:0<μ) (hsp:∀ i,μ≤τ.psd.isHermitian.eigenvalues i)
    (ht:|t| * ‖X‖≤μ/2) :
    (perturbation τ X hX htr t).mat=τ.mat+t • X ∧
    ∀ i,μ/2≤(perturbation τ X hX htr t).psd.isHermitian.eigenvalues i := by
  have hlo:=perturbation_lower τ.mat X τ.psd.isHermitian hX μ hμ hsp t ht
  have hp:(τ.mat+t • X).PosDef:=
    (τ.psd.isHermitian.add (hX.smul (by simp : star t=t))).posDef_iff_eigenvalues_pos.mpr
      (fun i=>(show 0<μ/2 by positivity).trans_le (hlo i))
  unfold perturbation
  rw [dif_pos hp]
  exact ⟨rfl,hlo⟩

def tangentN (C:Channel I E) (X:QMat I) (hX:X.IsHermitian) : ℝ :=
  traceNorm X hX-traceNorm (C.lin X) (C.positiveTP.map_hermitian X hX)

def tangentE (C:Channel I E) (τ:Density I) (X:QMat I) (hX:X.IsHermitian) : ℝ :=
  bkm τ.mat X τ.matHermitianCertificate-bkm τ.mat (C.lin X) τ.matHermitianCertificate

theorem tangentN_nonneg (C:Channel I E) (X:QMat I) (hX:X.IsHermitian) (htr:rt X=0) :
    0≤tangentN C X hX := sub_nonneg.mpr (C.positiveTP.traceNorm_contract X hX htr)

/-- Equations (7) and (8) on an actual CPTP fixed-reference perturbation,
with explicit uniform local cubic estimate. -/
theorem tangent_expansion (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful)
    (X:QMat I) (hX:X.IsHermitian) (htr:rt X=0) :
    ∃ δ K:ℝ,0<δ ∧ 0≤K ∧ ∀ t:ℝ,|t|<δ →
      let ρ:=perturbation τ X hX htr t
      Delta C τ ρ=|t| * tangentN C X hX ∧
      |Sigma C τ ρ-t^2/2*tangentE C τ X hX|≤K* |t| ^ 3 := by
  obtain ⟨μ,hμ,hsp⟩:=faithful_lower_eigenvalue τ.mat hτ
  let Y:=C.lin X
  have hY:Y.IsHermitian:=C.positiveTP.map_hermitian X hX
  have hYtr:rt Y=0:=by
    change rt (C.positiveTP.lin X)=0
    rw [C.positiveTP.map_rt,htr]
  let δ:=μ/(2*(1+‖X‖+‖Y‖))
  let K:=‖(rtCLM:QMat I→L[ℝ]ℝ)‖*(‖X‖^3+‖Y‖^3)/(2*(μ/2)^2)
  have hδ:0<δ:=by dsimp [δ];positivity
  refine ⟨δ,K,hδ,by dsimp [K];positivity,?_⟩
  intro t ht
  let ρ:=perturbation τ X hX htr t
  have hp:0<2*(1+‖X‖+‖Y‖):=by positivity
  have htmul:|t| * (2*(1+‖X‖+‖Y‖))<μ:=(lt_div_iff₀ hp).mp ht
  have htX:|t| * ‖X‖≤μ/2:=by nlinarith [abs_nonneg t,mul_nonneg (abs_nonneg t) (norm_nonneg Y)]
  have htY:|t| * ‖Y‖≤μ/2:=by nlinarith [abs_nonneg t,mul_nonneg (abs_nonneg t) (norm_nonneg X)]
  obtain ⟨hρ,hρsp⟩:=perturbation_small τ hτ X hX htr t μ hμ hsp htX
  obtain ⟨hσ,hσsp⟩:=perturbation_small τ hτ Y hY hYtr t μ hμ hsp htY
  have hout:C.state ρ=perturbation τ Y hY hYtr t:=by
    have hm:(C.state ρ).mat=(perturbation τ Y hY hYtr t).mat:=by
      change C.apply ρ.mat=_
      rw [hρ,hσ,C.apply_add,hfix]
      change τ.mat+C.apply ((t:ℂ) • X)=τ.mat+t • Y
      rw [C.apply_smul]
      rfl
    exact density_eq_of_mat hm
  have heρ:ρ.mat-τ.mat=t • X:=by rw [hρ];abel
  have heσ:(C.state ρ).mat-τ.mat=t • Y:=by rw [hout,hσ];abel
  have hσsp':∀ i,μ/2≤(C.state ρ).psd.isHermitian.eigenvalues i:=by rw [hout]; exact hσsp
  have hρf:=perturbation_faithful τ hτ X hX htr t
  have hσf:(C.state ρ).Faithful:=by rw [hout];exact perturbation_faithful τ hτ Y hY hYtr t
  have hτsp:∀ i,μ/2≤τ.psd.isHermitian.eigenvalues i:=fun i=>(by linarith : μ/2≤μ).trans (hsp i)
  have hμ':0<μ/2:=by positivity
  have h1:=bkm_entropy_cubic_bound ρ τ hρf hτ X t heρ (μ/2) hμ' hτsp hρsp
  have h2:=bkm_entropy_cubic_bound (C.state ρ) τ hσf hτ Y t heσ (μ/2) hμ' hτsp hσsp'
  constructor
  · have hDρ:distance ρ τ=traceNorm (t • X) (hX.smul (by simp : star t=t)) :=
      traceNorm_congr _ _ heρ
    have hDσ:distance (C.state ρ) τ=traceNorm (t • Y) (hY.smul (by simp : star t=t)) :=
      traceNorm_congr _ _ heσ
    unfold Delta tangentN
    rw [hDρ,hDσ,traceNorm_real_smul X hX htr t,traceNorm_real_smul Y hY hYtr t]
    ring
  · unfold Sigma tangentE
    have hsub:relativeEntropy ρ τ-relativeEntropy (C.state ρ) τ -
      t^2/2*(bkm τ.mat X τ.psd.isHermitian-bkm τ.mat Y τ.psd.isHermitian)=
      (relativeEntropy ρ τ-t^2/2*bkm τ.mat X τ.psd.isHermitian) -
      (relativeEntropy (C.state ρ) τ-t^2/2*bkm τ.mat Y τ.psd.isHermitian):=by ring
    rw [show C.lin X=Y from rfl,hsub]
    calc
      _≤|relativeEntropy ρ τ-t^2/2*bkm τ.mat X τ.psd.isHermitian| + 
          |relativeEntropy (C.state ρ) τ-t^2/2*bkm τ.mat Y τ.psd.isHermitian|:=abs_sub _ _
      _≤|t| ^ 3*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖X‖^3)/(2*(μ/2)^2)+
          |t| ^ 3*(‖(rtCLM:QMat I→L[ℝ]ℝ)‖*‖Y‖^3)/(2*(μ/2)^2):=add_le_add h1 h2
      _=K* |t| ^ 3:=by unfold K;ring

end TraceEntropy.Quantum


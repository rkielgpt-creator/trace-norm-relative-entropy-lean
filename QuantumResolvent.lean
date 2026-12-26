module
public import TraceNormV2ExplicitProofAux
public import QuantumSpectral
public import QuantumResolventScalar
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
@[expose] public section

open Matrix Set Filter MeasureTheory 
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Topology ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Literal inverse of A+sI on the positive half-line, in a fixed eigenbasis. -/
def resolvent (A:QMat I) (ha:A.IsHermitian) (s:ℝ) : QMat I :=
  sp ha (fun a=>((a+s)⁻¹:ℝ))

def scalarShift (A:QMat I) (s:ℝ) : QMat I := A+s • 1

theorem sp_real_const (A:QMat I) (ha:A.IsHermitian) (c:ℝ) :
    sp ha (fun _=>(c:ℂ))=c • (1:QMat I) := by
  have hD:diagonal ((fun _=>(c:ℂ)) ∘ ha.eigenvalues)=c • (1:QMat I) := by
    ext i j
    by_cases hij:i=j <;> simp [Function.comp_def,Matrix.one_apply,Matrix.diagonal_apply,hij,Complex.real_smul]
  have hU : (ha.eigenvectorUnitary:QMat I)*(ha.eigenvectorUnitary:QMat I)ᴴ=1:=by
    simpa only [Unitary.coe_star,Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self ha.eigenvectorUnitary
  unfold sp
  dsimp only
  rw [hD,Matrix.mul_smul,Matrix.smul_mul,mul_one,hU]

theorem shift_spectral (A:QMat I) (ha:A.IsHermitian) (s:ℝ) :
    scalarShift A s=sp ha (fun a=>((a+s:ℝ):ℂ)) := by
  unfold scalarShift
  simp only [Complex.ofReal_add]
  rw [sp_add,sp_id,sp_real_const]

theorem resolvent_left (A:QMat I) (ha:A.IsHermitian) (hp:A.PosDef) (s:ℝ) (hs:0≤s) :
    scalarShift A s*resolvent A ha s=1 := by
  rw [shift_spectral A ha s,resolvent,sp_mul,←sp_one ha]
  apply sp_congr
  intro i
  have h:0<ha.eigenvalues i+s:=add_pos_of_pos_of_nonneg (hp.eigenvalues_pos i) hs
  push_cast
  exact mul_inv_cancel₀ (by exact_mod_cast h.ne')

theorem resolvent_right (A:QMat I) (ha:A.IsHermitian) (hp:A.PosDef) (s:ℝ) (hs:0≤s) :
    resolvent A ha s*scalarShift A s=1 := by
  rw [shift_spectral A ha s,resolvent,sp_mul,←sp_one ha]
  apply sp_congr
  intro i
  have h:0<ha.eigenvalues i+s:=add_pos_of_pos_of_nonneg (hp.eigenvalues_pos i) hs
  push_cast
  exact inv_mul_cancel₀ (by exact_mod_cast h.ne')

theorem resolvent_identity (A B:QMat I) (ha:A.IsHermitian) (hb:B.IsHermitian)
    (hA:A.PosDef) (hB:B.PosDef) (s:ℝ) (hs:0≤s) :
    resolvent B hb s-resolvent A ha s= -resolvent A ha s*(B-A)*resolvent B hb s := by
  have h1:=resolvent_right A ha hA s hs
  have h2:=resolvent_left B hb hB s hs
  have hshift:scalarShift B s-scalarShift A s=B-A:=by unfold scalarShift;abel
  rw [←hshift]
  calc
    _=-(resolvent A ha s*scalarShift B s*resolvent B hb s)+
        (resolvent A ha s*scalarShift A s*resolvent B hb s) := by rw [mul_assoc _ (scalarShift B s),h2,mul_one,h1,one_mul];abel
    _=_ := by noncomm_ring

theorem resolvent_identity_right (A B:QMat I) (ha:A.IsHermitian) (hb:B.IsHermitian)
    (hA:A.PosDef) (hB:B.PosDef) (s:ℝ) (hs:0≤s) :
    resolvent B hb s-resolvent A ha s= -resolvent B hb s*(B-A)*resolvent A ha s := by
  have h1:=resolvent_identity B A hb ha hB hA s hs
  calc
    _= -(resolvent A ha s-resolvent B hb s):=by abel
    _=_:=by rw [h1];noncomm_ring

theorem resolvent_second_order (A B:QMat I) (ha:A.IsHermitian) (hb:B.IsHermitian)
    (hA:A.PosDef) (hB:B.PosDef) (s:ℝ) (hs:0≤s) :
    resolvent B hb s-resolvent A ha s+resolvent A ha s*(B-A)*resolvent A ha s=
      resolvent A ha s*(B-A)*resolvent B hb s*(B-A)*resolvent A ha s := by
  rw [resolvent_identity A B ha hb hA hB s hs]
  calc
    _= -resolvent A ha s*(B-A)*(resolvent B hb s-resolvent A ha s):=by noncomm_ring
    _=_:=by rw [resolvent_identity_right A B ha hb hA hB s hs];noncomm_ring

/-- Entry-independent norm bound follows by a unitary conjugation of a
diagonal resolvent; no norm-equivalence constant hidden in the tail. -/
theorem resolvent_norm_bound (A:QMat I) (ha:A.IsHermitian) (μ:ℝ) (hμ:0<μ)
    (hsp:∀ i,μ≤ha.eigenvalues i) (s:ℝ) (hs:0≤s) :
    ‖resolvent A ha s‖≤(μ+s)⁻¹ := by
  unfold resolvent sp
  dsimp only
  rw [←Matrix.star_eq_conjTranspose,←Unitary.coe_star,CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have hi:0<ha.eigenvalues i+s:=by linarith [hsp i]
  rw [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hi)]
  apply (inv_le_inv₀ hi (add_pos_of_pos_of_nonneg hμ hs)).2
  linarith [hsp i]

theorem hermitian_lower_psd (A:QMat I) (ha:A.IsHermitian) (μ:ℝ) :
    (A-μ • 1).PosSemidef ↔ ∀ i,μ≤ha.eigenvalues i := by
  have H:A-μ • 1=sp ha (fun a=>((a-μ:ℝ):ℂ)):=by
    simp only [Complex.ofReal_sub]
    rw [sp_sub,sp_id,sp_real_const]
  constructor
  · intro hp i
    have hU := hp.conjTranspose_mul_mul_same (ha.eigenvectorUnitary:QMat I)
    rw [H,sp] at hU
    have hh:(ha.eigenvectorUnitary:QMat I)ᴴ * (ha.eigenvectorUnitary:QMat I)=1:=by simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self ha.eigenvectorUnitary
    have he:(ha.eigenvectorUnitary:QMat I)ᴴ * (ha.eigenvectorUnitary*diagonal ((fun a=>((a-μ:ℝ):ℂ)) ∘ ha.eigenvalues)*(ha.eigenvectorUnitary:QMat I)ᴴ)*ha.eigenvectorUnitary=
       diagonal ((fun a=>((a-μ:ℝ):ℂ)) ∘ ha.eigenvalues):=by
      calc
        _ = ((ha.eigenvectorUnitary:QMat I)ᴴ*ha.eigenvectorUnitary)*diagonal ((fun a=>((a-μ:ℝ):ℂ))∘ha.eigenvalues)*((ha.eigenvectorUnitary:QMat I)ᴴ*ha.eigenvectorUnitary):=by noncomm_ring
        _ = _:=by rw [hh,one_mul,mul_one]
    rw [he] at hU
    have hdiag:=hU.diag_nonneg (i:=i)
    simpa using hdiag
  · intro h
    rw [H]
    exact sp_real_psd ha _ (fun i=>sub_nonneg.mpr (h i))

theorem faithful_lower_eigenvalue (A:QMat I) (ha:A.PosDef) :
    ∃ μ:ℝ,0<μ ∧ ∀ i,μ≤ha.isHermitian.eigenvalues i := by
  by_cases hne:(Finset.univ:Finset I).Nonempty
  · let μ := Finset.univ.inf' hne ha.isHermitian.eigenvalues
    refine ⟨μ,?_,?_⟩
    · exact (Finset.lt_inf'_iff hne).2 (fun i hi=>ha.eigenvalues_pos i)
    · intro i; exact Finset.inf'_le _ (Finset.mem_univ i)
  · refine ⟨1,by norm_num,?_⟩
    intro i
    exact False.elim (hne ⟨i,Finset.mem_univ i⟩)

/-- A faithful reference stays uniformly faithful along every small
Hermitian perturbation. This is proved through the actual matrix order. -/
theorem perturbation_lower (A X:QMat I) (hA:A.IsHermitian) (hX:X.IsHermitian)
    (μ:ℝ) (hμ:0<μ) (hsp:∀ i,μ≤hA.eigenvalues i)
    (t:ℝ) (ht:|t| * ‖X‖≤μ/2) :
    ∀ i, μ/2≤(hA.add (hX.smul (by simp : star t=t))).eigenvalues i := by
  let B:=A+t • X
  have ha:μ • (1:QMat I)≤A:= (hermitian_lower_psd A hA μ).2 hsp
  have hH:(t • X).IsHermitian:=hX.smul (by simp : star t=t)
  have hn:‖t • X‖≤μ/2:=by rwa [norm_smul,Real.norm_eq_abs]
  have hlow:=IsSelfAdjoint.neg_algebraMap_norm_le_self (t • X) (by exact hH)
  have hsc : -(μ/2) • (1:QMat I)≤t • X := by
    apply le_trans _ hlow
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [←neg_smul]
    change ((-‖t • X‖) • (1:QMat I) - (-(μ/2)) • 1).PosSemidef
    rw [←sub_smul]
    exact Matrix.PosSemidef.one.smul (by linarith)
  have hadd := add_le_add ha hsc
  have hB : (μ/2) • (1:QMat I) ≤ B := by
    have he:μ • (1:QMat I)+ -(μ/2) • 1 = (μ/2) • 1:=by
      rw [←add_smul]
      congr 1
      ring
    rw [he] at hadd
    exact hadd
  exact (hermitian_lower_psd B _ (μ/2)).1 hB

end TraceEntropy.Quantum


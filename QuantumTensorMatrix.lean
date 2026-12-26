module
public import TraceNormV2ExplicitProofAux
public import QuantumComposition
public import TensorDirection
public import QuantumBKMLiteral
@[expose] public section

open Matrix Set Finset MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace TraceEntropy.Quantum

variable {I J E F:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

theorem matrix_kronecker_double_sum (A:E→QMat I) (B:F→QMat J):
    ∑ e,∑ f,A e ⊗ₖ B f=(∑ e,A e) ⊗ₖ (∑ f,B f):=by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

def tensorK (C:Channel I E) (D:Channel J F) (e:E×F):QMat (I×J):=
  C.K e.1 ⊗ₖ D.K e.2

theorem tensorK_tp (C:Channel I E) (D:Channel J F):
    ∑ e:E×F,(tensorK C D e)ᴴ*tensorK C D e=1:=by
  unfold tensorK
  rw [Fintype.sum_prod_type]
  simp_rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul]
  rw [matrix_kronecker_double_sum,C.krausTP,D.krausTP,Matrix.one_kronecker_one]

def tensorChannel (C:Channel I E) (D:Channel J F):Channel (I×J) (E×F):=
  ⟨tensorK C D,tensorK_tp C D⟩

theorem tensorChannel_apply (C:Channel I E) (D:Channel J F) (A:QMat I) (B:QMat J):
    (tensorChannel C D).apply (A ⊗ₖ B)=C.apply A ⊗ₖ D.apply B:=by
  change (∑ e:E×F,(C.K e.1 ⊗ₖ D.K e.2)*(A ⊗ₖ B)*(C.K e.1 ⊗ₖ D.K e.2)ᴴ)=
    (∑ e:E,C.K e*A*(C.K e)ᴴ) ⊗ₖ (∑ f:F,D.K f*B*(D.K f)ᴴ)
  rw [Fintype.sum_prod_type]
  simp_rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul]
  exact matrix_kronecker_double_sum _ _

theorem tensorChannel_unital (C:Channel I E) (D:Channel J F)
    (hC:C.apply 1=1) (hD:D.apply 1=1):(tensorChannel C D).apply 1=1:=by
  rw [←Matrix.one_kronecker_one,tensorChannel_apply,hC,hD]

def uniformDensity (I:Type*) [Fintype I] [DecidableEq I] [Nonempty I]:Density I:=
  ⟨((Fintype.card I:ℝ)⁻¹) • 1,Matrix.PosSemidef.one.smul (by positivity),by
    rw [Matrix.trace_smul,Matrix.trace_one,Complex.real_smul,Complex.ofReal_inv]
    have h:(Fintype.card I:ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
    simpa using inv_mul_cancel₀ h⟩

theorem uniformDensity_faithful [Nonempty I]:(uniformDensity I).Faithful:=by
  exact Matrix.PosDef.one.smul (by positivity : 0<(Fintype.card I:ℝ)⁻¹)

/-- Explicit scalar conversion for the maximally mixed matrix. Inverting
a real natural-number cast and inverting its complex cast are related
by the field embedding, not by an assumed definitional equality. -/
theorem uniformDensity_complex_scalar [Nonempty I] :
    (uniformDensity I).mat=((Fintype.card I:ℂ)⁻¹) • (1:QMat I):=by
  change ((Fintype.card I:ℝ)⁻¹) • (1:QMat I)=_
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul]

theorem uniform_eigenvalue [Nonempty I] (i:I):
    (uniformDensity I).psd.isHermitian.eigenvalues i=(Fintype.card I:ℝ)⁻¹:=by
  let A:QMat I:=(uniformDensity I).mat
  let hA:= (uniformDensity I).psd.isHermitian
  let U:=Unitary.conjStarAlgAut ℂ _ (star hA.eigenvectorUnitary)
  have H: U A=diagonal (RCLike.ofReal ∘ hA.eigenvalues):=hA.conjStarAlgAut_star_eigenvectorUnitary
  have H':U A=((Fintype.card I:ℝ)⁻¹) • (1:QMat I):=by
    change U (uniformDensity I).mat=(uniformDensity I).mat
    rw [uniformDensity_complex_scalar,map_smul,map_one]
  have h:=congrArg (fun B:QMat I=>B i i) (H.symm.trans H')
  simp [Matrix.diagonal_apply,Matrix.one_apply,Function.comp_def,Complex.real_smul] at h
  change hA.eigenvalues i=(Fintype.card I:ℝ)⁻¹
  have h' : ((hA.eigenvalues i:ℝ):ℂ)=(((Fintype.card I:ℝ)⁻¹:ℝ):ℂ) := by
    simpa only [Complex.ofReal_inv,Complex.ofReal_natCast] using h
  exact Complex.ofReal_injective h'

theorem uniform_resolvent [Nonempty I] (s:ℝ):
    resolvent (uniformDensity I).mat (uniformDensity I).psd.isHermitian s=
      ((Fintype.card I:ℝ)⁻¹+s)⁻¹ • (1:QMat I):=by
  unfold resolvent
  rw [sp_congr _ _ (fun _=>((((Fintype.card I:ℝ)⁻¹+s)⁻¹:ℝ):ℂ))]
  · exact sp_real_const _ _ _
  · intro i;rw [uniform_eigenvalue]

theorem uniform_bkm_eq_maxmixQ [Nonempty I] (X:QMat I) (hX:X.IsHermitian):
    bkm (uniformDensity I).mat X (uniformDensity I).psd.isHermitian=
      TraceEntropy.Composition.maxmixQ X hX:=by
  let a:ℝ:=(Fintype.card I:ℝ)⁻¹
  have ha:0<a:=by dsimp [a];positivity
  have hE:bkm (uniformDensity I).mat X (uniformDensity I).psd.isHermitian=rt (X*X)/a:=by
    unfold bkm bkmIntegrand
    simp_rw [uniform_resolvent,Matrix.mul_smul,Matrix.smul_mul,mul_one,rt_smul]
    have H:(fun s:ℝ=>(a+s)⁻¹*((a+s)⁻¹*rt (X*X)))=
        (fun s:ℝ=>rt (X*X)*(1/(s+a)^2)):=by funext s; rw [add_comm s a];simp only [one_div,←inv_pow];ring
    change (∫ s in Ioi 0,(a+s)⁻¹*((a+s)⁻¹*rt (X*X)))=_
    rw [H,integral_const_mul,reciprocal_square_integral a ha]
    ring
  have htrace:rt (X*X)=∑ i,(hX.eigenvalues i)^2:=by
    calc
      _=rt (sp hX (fun a=>(a:ℂ))*sp hX (fun a=>(a:ℂ))):=by rw [sp_id hX]
      _=rt (sp hX (fun a=>((a^2:ℝ):ℂ))):=by
        rw [sp_mul]
        congr 1
        apply sp_congr
        intro i
        push_cast;ring
      _=_:=sp_real_trace hX _
  rw [hE,htrace]
  unfold TraceEntropy.Composition.maxmixQ a
  simp [div_inv_eq_mul,mul_comm]

theorem uniform_channel_fixed [Nonempty I] (C:Channel I E) (hu:C.apply 1=1):
    Fixes C (uniformDensity I):=by
  unfold Fixes
  rw [uniformDensity_complex_scalar,C.apply_smul,hu]

theorem unital_one_of_qubit_fixed (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed):
    C.apply 1=1:=by
  change C.apply b0=b0 at hu
  have hscalar:b0=(1/2:ℂ) • (1:QMat (Fin 2)):=by
    rw [b0_scalar]
    ext i j
    simp [Matrix.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_div]
  rw [hscalar,C.apply_smul] at hu
  have H:=congrArg (fun A:QMat (Fin 2)=>(2:ℂ) • A) hu
  simpa [smul_smul] using H

end TraceEntropy.Quantum

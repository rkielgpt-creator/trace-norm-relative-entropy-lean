module
public import TraceNormV2ExplicitProofAux
public import BlochCore
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
@[expose] public section

open scoped BigOperators ComplexConjugate ComplexOrder
open Matrix Finset Set

noncomputable section
namespace TraceEntropy.Bloch

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- The literal Pauli/Bloch matrix, with no scalar-state axiom. -/
def ρ (u v z : ℝ) : QubitMatrix :=
  !![((1+z:ℝ):ℂ)/2,((u:ℂ)-(v:ℂ)*Complex.I)/2;
     ((u:ℂ)+(v:ℂ)*Complex.I)/2,((1-z:ℝ):ℂ)/2]

theorem ρ_hermitian (u v z : ℝ) : (ρ u v z).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ρ,Matrix.conjTranspose_apply] <;> ring

theorem ρ_trace (u v z : ℝ) : (ρ u v z).trace=1 := by
  simp [ρ,Matrix.trace,Fin.sum_univ_succ]
  ring

theorem ρ_det (u v z : ℝ) : (ρ u v z).det=((1-u^2-v^2-z^2:ℝ):ℂ)/4 := by
  simp [ρ,Matrix.det_fin_two]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

theorem eigen_pair (u v z : ℝ) :
    let A:=ρ u v z
    let h:=ρ_hermitian u v z
    let r:=Real.sqrt (u^2+v^2+z^2)
    (h.eigenvalues 0=(1+r)/2 ∧ h.eigenvalues 1=(1-r)/2)∨
    (h.eigenvalues 0=(1-r)/2 ∧ h.eigenvalues 1=(1+r)/2) := by
  let h := ρ_hermitian u v z
  let a := h.eigenvalues 0
  let b := h.eigenvalues 1
  let r := Real.sqrt (u^2+v^2+z^2)
  have hsC := h.trace_eq_sum_eigenvalues
  rw [ρ_trace] at hsC
  simp [Fin.sum_univ_succ,h,a,b] at hsC
  have hs : a+b=1 := by exact_mod_cast hsC.symm
  have hpC := h.det_eq_prod_eigenvalues
  rw [ρ_det] at hpC
  simp [Fin.prod_univ_succ,h,a,b] at hpC
  have hp : a*b=(1-u^2-v^2-z^2)/4 := by exact_mod_cast hpC.symm
  have hr : r^2=u^2+v^2+z^2 := Real.sq_sqrt (by positivity)
  have hs2 := congrArg (fun x:ℝ=>x^2) hs
  have he : (a-b)^2=r^2 := by nlinarith [hs2,hp,hr]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hpos|hneg
  · exact Or.inl ⟨by linarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

theorem ρ_possemidef (u v z : ℝ) (h : u^2+v^2+z^2≤1) :
    (ρ u v z).PosSemidef := by
  apply (ρ_hermitian u v z).posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  have hr : Real.sqrt (u^2+v^2+z^2)≤1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using h⟩
  rcases eigen_pair u v z with h1|h2
  · fin_cases i <;> simp [h1.1,h1.2] <;> linarith [Real.sqrt_nonneg (u^2+v^2+z^2)]
  · fin_cases i <;> simp [h2.1,h2.2] <;> linarith [Real.sqrt_nonneg (u^2+v^2+z^2)]

theorem ρ_possemidef_iff (u v z : ℝ) :
    (ρ u v z).PosSemidef ↔ u^2+v^2+z^2≤1 := by
  constructor
  · intro h
    have hn := (ρ_hermitian u v z).posSemidef_iff_eigenvalues_nonneg.mp h
    have hr : Real.sqrt (u^2+v^2+z^2)≤1 := by
      rcases eigen_pair u v z with h1|h2
      · have hh := hn (1:Fin 2)
        change 0≤(ρ_hermitian u v z).eigenvalues 1 at hh
        rw [h1.2] at hh; linarith
      · have hh := hn (0:Fin 2)
        change 0≤(ρ_hermitian u v z).eigenvalues 0 at hh
        rw [h2.1] at hh; linarith
    exact (Real.sqrt_le_iff.mp hr).2.trans_eq (by norm_num)
  · exact ρ_possemidef u v z

/-- Every Hermitian trace-one qubit matrix is literally a Bloch matrix. -/
theorem rho_surject (A : QubitMatrix) (hA : A.IsHermitian) (ht : A.trace=1) :
    ∃ u v z : ℝ,A=ρ u v z := by
  let u := 2*(A 0 1).re
  let v := -2*(A 0 1).im
  let z := 2*(A 0 0).re-1
  have h00 : star (A 0 0)=A 0 0 := by
    have h:=congrFun (congrFun hA 0) 0
    exact h
  have h11 : star (A 1 1)=A 1 1 := by
    have h:=congrFun (congrFun hA 1) 1
    exact h
  have h01 : star (A 0 1)=A 1 0 := by
    have h:=congrFun (congrFun hA 1) 0
    exact h
  have hi0 := (Complex.conj_eq_iff_im.mp h00)
  have hi1 := (Complex.conj_eq_iff_im.mp h11)
  have hsum := congrArg Complex.re ht
  simp [Matrix.trace,Fin.sum_univ_succ] at hsum
  refine ⟨u,v,z,?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · apply Complex.ext <;> simp [ρ,u,v,z,hi0] <;> ring
  · apply Complex.ext <;> simp [ρ,u,v,z] <;> ring
  · change A 1 0=ρ u v z 1 0
    rw [←h01]
    apply Complex.ext <;> simp [ρ,u,v,z,Complex.star_def] <;> ring
  · apply Complex.ext <;> simp [ρ,u,v,z,hi1] <;> linarith

/-- Trace norm of a Hermitian matrix is the sum of the absolute eigenvalues:
this agrees with the singular-value definition by the spectral theorem. -/
def hermitianTraceNorm (A : QubitMatrix) (hA : A.IsHermitian) : ℝ := ∑ i,|hA.eigenvalues i|

theorem traceNorm_difference (u v z u' v' z' : ℝ) (h :
    (ρ u v z-ρ u' v' z').IsHermitian) :
    hermitianTraceNorm _ h=Real.sqrt ((u-u')^2+(v-v')^2+(z-z')^2) := by
  let B := ρ u v z-ρ u' v' z'
  let a := h.eigenvalues 0
  let b := h.eigenvalues 1
  let r := Real.sqrt ((u-u')^2+(v-v')^2+(z-z')^2)
  have ht : B.trace=0 := by dsimp [B]; rw [Matrix.trace_sub,ρ_trace,ρ_trace,sub_self]
  have hd : B.det=-((((u-u')^2+(v-v')^2+(z-z')^2:ℝ):ℂ)/4) := by
    dsimp [B]
    simp [ρ,Matrix.det_fin_two]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have hsC:=h.trace_eq_sum_eigenvalues
  rw [ht] at hsC
  simp [Fin.sum_univ_succ,a,b] at hsC
  have hs : a+b=0 := by exact_mod_cast hsC.symm
  have hpC:=h.det_eq_prod_eigenvalues
  rw [hd] at hpC
  simp [Fin.prod_univ_succ,a,b] at hpC
  have hp' : a*b=-(((u-u')^2+(v-v')^2+(z-z')^2)/4) := by exact_mod_cast hpC.symm
  have hp : a*b=-((u-u')^2+(v-v')^2+(z-z')^2)/4 := by linarith
  have hr : r^2=(u-u')^2+(v-v')^2+(z-z')^2 := Real.sq_sqrt (by positivity)
  have hs2 := congrArg (fun x:ℝ=>x^2) hs
  have he : (a-b)^2=r^2 := by nlinarith [hs2,hp,hr]
  have hrn : 0≤r := Real.sqrt_nonneg _
  unfold hermitianTraceNorm
  simp [Fin.sum_univ_succ,a,b]
  change |a|+|b|=r
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hp|hn
  · have ha : a=r/2 := by linarith
    have hb : b= -r/2 := by linarith
    rw [ha,hb,abs_of_nonneg (by positivity),abs_of_nonpos (by linarith)]
    ring
  · have ha : a= -r/2 := by linarith
    have hb : b=r/2 := by linarith
    rw [ha,hb,abs_of_nonpos (by linarith),abs_of_nonneg (by positivity)]
    ring

/-- Trace of the functional calculus f(A)=A log A, including zero eigenvalues. -/
def entropyTrace (A : QubitMatrix) (h : A.IsHermitian) : ℝ :=
  (Matrix.trace (h.cfc (fun x=>x*Real.log x))).re

theorem trace_cfc (A : QubitMatrix) (h : A.IsHermitian) (f : ℝ→ℝ) :
    (Matrix.trace (h.cfc f)).re=∑ i,f (h.eigenvalues i) := by
  rw [Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self,one_mul,Matrix.trace_diagonal]
  simp [Function.comp_def]

theorem entropyTrace_formula (u v z : ℝ) :
    entropyTrace (ρ u v z) (ρ_hermitian u v z)=
      φ (Real.sqrt (u^2+v^2+z^2))-Real.log 2 := by
  let r:=Real.sqrt (u^2+v^2+z^2)
  unfold entropyTrace
  rw [trace_cfc]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.succ_zero_eq_one,Fin.sum_univ_one]
  have hscalar (x : ℝ) : (x/2)*Real.log (x/2)=x*Real.log x/2-x*Real.log 2/2 := by
    by_cases hx : x=0
    · simp [hx]
    · rw [Real.log_div hx (by norm_num : (2:ℝ)≠0)]; ring
  rcases eigen_pair u v z with h1|h2
  · rw [h1.1,h1.2,hscalar,hscalar]; unfold φ; ring
  · rw [h2.1,h2.2,hscalar,hscalar]; unfold φ; ring

/-- The actual fixed-reference qubit relative entropy for a diagonal
faithful reference. The logarithm of that reference is the displayed
diagonal matrix, since its two diagonal entries are its eigenvalues. -/
def τ (h : ℝ) : QubitMatrix := ρ 0 0 (Real.tanh h)
def logτ (h : ℝ) : QubitMatrix :=
  Matrix.diagonal (fun i:Fin 2=>if i=0 then (Real.log ((1+Real.tanh h)/2):ℂ)
    else (Real.log ((1-Real.tanh h)/2):ℂ))
def quantumRelEntropy (h u v z : ℝ) : ℝ :=
  entropyTrace (ρ u v z) (ρ_hermitian u v z) -
    (Matrix.trace (ρ u v z*logτ h)).re

theorem quantumRelEntropy_formula (h u v z : ℝ) (hh : 0<h) :
    quantumRelEntropy h u v z=
      φ (Real.sqrt (u^2+v^2+z^2))-φ (Real.tanh h)-h*(z-Real.tanh h) := by
  let s:=Real.tanh h
  have hs := tanh_mem h hh
  have h1 : 0<1+s := by linarith [hs.1]
  have h2 : 0<1-s := by linarith [hs.2]
  have hlog : (Real.log (1+s)-Real.log (1-s))/2=h := by
    rw [← Real.log_div h1.ne' h2.ne']
    have ht := Real.artanh_tanh h
    rw [Real.artanh_eq_half_log ⟨by linarith [hs.1],hs.2.le⟩] at ht
    simpa [s,div_eq_mul_inv,mul_comm] using ht
  have htrace : (Matrix.trace (ρ u v z*logτ h)).re=
      (1+z)/2*Real.log ((1+s)/2)+(1-z)/2*Real.log ((1-s)/2):=by
    have h00 : (ρ u v z*logτ h) 0 0=(((1+z)/2:ℝ):ℂ)*(Real.log ((1+s)/2):ℂ):=by
      unfold logτ
      rw [Matrix.mul_diagonal]
      simp [ρ,s,-Complex.ofReal_tanh]
    have h11 : (ρ u v z*logτ h) 1 1=(((1-z)/2:ℝ):ℂ)*(Real.log ((1-s)/2):ℂ):=by
      unfold logτ
      rw [Matrix.mul_diagonal]
      simp [ρ,s,-Complex.ofReal_tanh]
    unfold Matrix.trace
    simp only [Fin.sum_univ_succ,Fin.succ_zero_eq_one,Matrix.diag_apply,h00,h11]
    simp [Complex.mul_re,-Complex.ofReal_tanh] <;> ring
  unfold quantumRelEntropy
  rw [entropyTrace_formula,htrace,
      Real.log_div h1.ne' (by norm_num : (2:ℝ)≠0),
      Real.log_div h2.ne' (by norm_num : (2:ℝ)≠0)]
  unfold φ
  dsimp [s] at *
  nlinarith [congrArg (fun x:ℝ=>x*z) hlog,congrArg (fun x:ℝ=>x*s) hlog]

/-- The actual measurement-preparation channel (58) on arbitrary matrices,
before restricting the input to the trace-one positive state space. -/
def Λ (h ε : ℝ) (A : QubitMatrix) : QubitMatrix :=
  ((1-ε:ℝ):ℂ) • Matrix.diagonal (fun i=>A i i) +
    ((ε:ℂ)*A.trace) • τ h

theorem Lambda_Bloch (h ε u v z : ℝ) :
    Λ h ε (ρ u v z)=ρ 0 0 ((1-ε)*z+ε*Real.tanh h) := by
  rw [Λ,ρ_trace]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ρ,τ,Matrix.diagonal_apply] <;> push_cast <;> ring

theorem Lambda_primitive_faithfulness (h ε u v z : ℝ) (hh : 0<h)
    (hε : ε∈Ioo (0:ℝ) 1) (hstate : u^2+v^2+z^2≤1) :
    (Λ h ε (ρ u v z)).PosDef := by
  have hs:=tanh_mem h hh
  have hz : -1≤z ∧ z≤1 := by constructor <;> nlinarith [sq_nonneg u,sq_nonneg v]
  let zp:=(1-ε)*z+ε*Real.tanh h
  have hz' : -1<zp ∧ zp<1 := by
    dsimp [zp]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hε.2.le) (show 0≤z+1 by linarith [hz.1]),
        mul_pos hε.1 (show 0<1+Real.tanh h by linarith [hs.1])]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hε.2.le) (sub_nonneg.mpr hz.2),
        mul_pos hε.1 (sub_pos.mpr hs.2)]
  rw [Lambda_Bloch]
  apply (ρ_hermitian 0 0 zp).posDef_iff_eigenvalues_pos.mpr
  intro i
  have hr : Real.sqrt (0^2+0^2+zp^2)<1 := by
    simpa [Real.sqrt_sq_eq_abs] using abs_lt.mpr hz'
  have hr' : Real.sqrt (zp^2)<1:=by simpa using hr
  have hr0:0≤Real.sqrt (zp^2):=Real.sqrt_nonneg _
  rcases eigen_pair 0 0 zp with h1|h2
  · fin_cases i <;> simp [h1.1,h1.2] <;> linarith
  · fin_cases i <;> simp [h2.1,h2.2] <;> linarith

/-- The channel has the literal reset fixed point, and no other density
matrix fixed point when ε>0. -/
theorem Lambda_fixed (h ε : ℝ) : Λ h ε (τ h)=τ h := by
  unfold τ
  rw [Lambda_Bloch,show (1-ε)*Real.tanh h+ε*Real.tanh h=Real.tanh h by ring]

theorem Lambda_unique_fixed (h ε : ℝ) (he : 0<ε) (A : QubitMatrix)
    (hA : A.IsHermitian) (ht : A.trace=1) (hf : Λ h ε A=A) : A=τ h := by
  obtain ⟨u,v,z,rfl⟩ := rho_surject A hA ht
  rw [Lambda_Bloch] at hf
  have hv := congrArg (fun A:QubitMatrix => A 0 1) hf
  have hz := congrArg (fun A:QubitMatrix => A 0 0) hf
  have hU := congrArg Complex.re hv
  have hV := congrArg Complex.im hv
  have hZ := congrArg Complex.re hz
  simp [ρ,Complex.tanh_ofReal_re,-Complex.ofReal_tanh] at hU hV hZ
  have hu : u=0 := by linarith
  have hvi : v=0 := by linarith
  have hp:ε*(z-Real.tanh h)=0:=by nlinarith [hZ]
  have hzz : z=Real.tanh h := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left he.ne')
  simp [hu,hvi,hzz,τ]

/-- Classical transition probabilities for the computational-basis
measurement followed by the reset-mixture preparation. -/
def tauWeight (h : ℝ) (i : Fin 2) : ℝ :=
  if i=0 then (1+Real.tanh h)/2 else (1-Real.tanh h)/2

def transition (h ε : ℝ) (i j : Fin 2) : ℝ :=
  (1-ε)*(if i=j then 1 else 0)+ε*tauWeight h i

theorem transition_nonneg (h ε : ℝ) (he : ε∈Icc (0:ℝ) 1) (i j : Fin 2) :
    0≤transition h ε i j := by
  have hpos : 0≤tauWeight h i := by unfold tauWeight; split <;> linarith [Real.neg_one_lt_tanh h,Real.tanh_lt_one h]
  unfold transition
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr he.2) (by split <;> norm_num)) (mul_nonneg he.1 hpos)

theorem transition_sum (h ε : ℝ) (j : Fin 2) : ∑ i,transition h ε i j=1 := by
  fin_cases j <;> simp [transition,tauWeight,Fin.sum_univ_succ] <;> ring

def kraus (h ε : ℝ) (i j : Fin 2) : QubitMatrix :=
  Matrix.of fun a b=>if a=i ∧ b=j then (Real.sqrt (transition h ε i j):ℂ) else 0

theorem kraus_complete (h ε : ℝ) (he : ε∈Icc (0:ℝ) 1) :
    (∑ i:Fin 2,∑ j:Fin 2,(kraus h ε i j)ᴴ*kraus h ε i j)=(1:QubitMatrix) := by
  have hs (i j:Fin 2) : (Real.sqrt (transition h ε i j))^2=transition h ε i j :=
    Real.sq_sqrt (transition_nonneg h ε he i j)
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [kraus,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,Complex.conj_ofReal,
      ← pow_two,← Complex.ofReal_pow,hs,Matrix.one_apply] <;>
    simp [transition,tauWeight,-Complex.ofReal_tanh] <;> push_cast <;> ring

theorem kraus_actual (h ε : ℝ) (he : ε∈Icc (0:ℝ) 1) (A : QubitMatrix) :
    (∑ i:Fin 2,∑ j:Fin 2,kraus h ε i j*A*(kraus h ε i j)ᴴ)=Λ h ε A := by
  have hs (i j:Fin 2) : (Real.sqrt (transition h ε i j))^2=transition h ε i j :=
    Real.sq_sqrt (transition_nonneg h ε he i j)
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [kraus,Λ,τ,ρ,Matrix.mul_apply,Matrix.trace,Matrix.conjTranspose_apply,
      Matrix.diagonal_apply,Fin.sum_univ_succ,Complex.conj_ofReal,-Complex.ofReal_tanh] <;>
    ring_nf <;> simp [← Complex.ofReal_pow,hs,-Complex.ofReal_tanh] <;>
    simp [transition,tauWeight,-Complex.ofReal_tanh] <;> push_cast <;> ring


end TraceEntropy.Bloch


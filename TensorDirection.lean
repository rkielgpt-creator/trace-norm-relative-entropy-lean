module
public import TraceNormV2ExplicitProofAux
public import CompositionCore
public import BlochMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic
@[expose] public section

open scoped BigOperators Kronecker Topology
open Matrix Finset Set Filter Real
noncomputable section
namespace TraceEntropy.Composition

open TraceEntropy.Bloch Unitary

/-- Literal normalized Pauli direction (n·σ)/2, not a scalar surrogate. -/
def pauliHalf (u v z : ℝ) : QubitMatrix := ρ u v z-ρ 0 0 0

theorem pauli_hermitian (u v z : ℝ) : (pauliHalf u v z).IsHermitian :=
  (ρ_hermitian u v z).sub (ρ_hermitian 0 0 0)
theorem pauli_trace (u v z : ℝ) : (pauliHalf u v z).trace=0 := by
  unfold pauliHalf; rw [Matrix.trace_sub,ρ_trace,ρ_trace,sub_self]
theorem pauli_square (u v z : ℝ) :
    pauliHalf u v z*pauliHalf u v z=(((u^2+v^2+z^2)/4:ℝ):ℂ) • (1:QubitMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliHalf,ρ,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring

def Wire : ℕ→Type
  | 0=>Unit
  | n+1=>Fin 2×Wire n

instance wireFintype : (n:ℕ)→Fintype (Wire n)
  | 0=>inferInstanceAs (Fintype Unit)
  | n+1=>by
    letI := wireFintype n
    exact inferInstanceAs (Fintype (Fin 2×Wire n))

instance wireDecidableEq : (n:ℕ)→DecidableEq (Wire n)
  | 0=>inferInstanceAs (DecidableEq Unit)
  | n+1=>by
    letI := wireDecidableEq n
    exact inferInstanceAs (DecidableEq (Fin 2×Wire n))

theorem wire_card (n : ℕ) : Fintype.card (Wire n)=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Fin 2×Wire n)=2^(n+1)
    rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ,mul_comm]

abbrev WMat (n:ℕ) := Matrix (Wire n) (Wire n) ℂ

def tensor : (n:ℕ)→(Fin n→QubitMatrix)→WMat n
  | 0,_ => 1
  | n+1,f => f 0 ⊗ₖ tensor n (fun i=>f i.succ)

theorem tensor_hermitian (n:ℕ) (f : Fin n→QubitMatrix)
    (hf : ∀ i,(f i).IsHermitian) : (tensor n f).IsHermitian := by
  induction n with
  | zero => exact Matrix.isHermitian_one
  | succ n ih =>
    change (f 0 ⊗ₖ tensor n (fun i=>f i.succ)).IsHermitian
    unfold Matrix.IsHermitian
    rw [conjTranspose_kronecker]
    rw [show (f 0)ᴴ=f 0 from hf 0,show (tensor n (fun i=>f i.succ))ᴴ=tensor n (fun i=>f i.succ) from ih _ (fun i=>hf i.succ)]

theorem tensor_mul (n:ℕ) (f g : Fin n→QubitMatrix) :
    tensor n f*tensor n g=tensor n (fun i=>f i*g i) := by
  induction n with
  | zero => simp [tensor]
  | succ n ih =>
    change (f 0 ⊗ₖ tensor n (fun i=>f i.succ))*(g 0 ⊗ₖ tensor n (fun i=>g i.succ))=
      (f 0*g 0) ⊗ₖ tensor n (fun i=>f i.succ*g i.succ)
    rw [← Matrix.mul_kronecker_mul,ih]

theorem tensor_one (n:ℕ) : tensor n (fun _=>1)=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (1:QubitMatrix) ⊗ₖ tensor n (fun _=>1)=(1:Matrix (Fin 2×Wire n) (Fin 2×Wire n) ℂ)
    rw [ih,Matrix.one_kronecker_one]

theorem tensor_smul (n:ℕ) (f : Fin n→QubitMatrix) (s : Fin n→ℂ) :
    tensor n (fun i=>s i • f i)=(∏ i,s i) • tensor n f := by
  induction n with
  | zero => simp [tensor]
  | succ n ih =>
    change (s 0 • f 0) ⊗ₖ tensor n (fun i=>s i.succ • f i.succ)=
      (∏ i,s i) • (f 0 ⊗ₖ tensor n (fun i=>f i.succ))
    rw [Fin.prod_univ_succ,ih,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]

theorem tensor_trace (n:ℕ) (f : Fin n→QubitMatrix) (hn:0<n)
    (hf : ∀ i,(f i).trace=0) : (tensor n f).trace=0 := by
  cases n with
  | zero => omega
  | succ n =>
    change (f 0 ⊗ₖ tensor n (fun i=>f i.succ)).trace=0
    rw [Matrix.trace_kronecker,hf 0,zero_mul]

theorem tensor_unit_square (n:ℕ) (u v z : Fin n→ℝ)
    (h : ∀ i,(u i)^2+(v i)^2+(z i)^2=1) :
    tensor n (fun i=>pauliHalf (u i) (v i) (z i))*
      tensor n (fun i=>pauliHalf (u i) (v i) (z i))=
        ((1/4:ℂ)^n) • (1:WMat n) := by
  rw [tensor_mul]
  have he : (fun i:Fin n=>pauliHalf (u i) (v i) (z i)*
    pauliHalf (u i) (v i) (z i))=fun _=> (1/4:ℂ) • (1:QubitMatrix) := by
    funext i
    rw [pauli_square,h i]
    norm_num
  rw [he,tensor_smul,tensor_one]
  simp

variable {I : Type*} [Fintype I] [DecidableEq I]

def hnTrace (A : Matrix I I ℂ) (h : A.IsHermitian) : ℝ := ∑ i,|h.eigenvalues i|

/-- The maximally mixed BKM form: d times the actual sum of squared
eigenvalues, as obtained by differentiating the relative entropy along
the commuting line I/d+tX. -/
def maxmixQ (A : Matrix I I ℂ) (h : A.IsHermitian) : ℝ :=
  (Fintype.card I:ℝ)*∑ i,(h.eigenvalues i)^2

theorem eigen_square_uniform (A : Matrix I I ℂ) (h : A.IsHermitian)
    (c : ℝ) (hs : A*A=((c^2:ℝ):ℂ) • 1) (i:I) :
    (h.eigenvalues i)^2=c^2 := by
  let U := conjStarAlgAut ℂ _ (star h.eigenvectorUnitary)
  have he := congrArg U hs
  simp only [map_mul,map_smul,map_one] at he
  have hU : U A=diagonal (RCLike.ofReal ∘ h.eigenvalues) := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [hU,Matrix.diagonal_mul_diagonal] at he
  have hh := congrArg (fun B:Matrix I I ℂ=>B i i) he
  simp [Matrix.diagonal_apply,Matrix.one_apply,Function.comp_def] at hh
  rw [pow_two]
  exact_mod_cast hh

theorem trace_metric_square_uniform (A : Matrix I I ℂ) (h : A.IsHermitian)
    (c : ℝ) (hc : 0≤c) (hs : A*A=((c^2:ℝ):ℂ) • 1) :
    hnTrace A h=(Fintype.card I:ℝ)*c ∧
    maxmixQ A h=(Fintype.card I:ℝ)^2*c^2 := by
  have he (i:I) := eigen_square_uniform A h c hs i
  have ha (i:I) : |h.eigenvalues i|=c :=
    (sq_eq_sq₀ (abs_nonneg _) hc).mp (by rw [sq_abs]; exact he i)
  constructor
  · unfold hnTrace; simp [ha,nsmul_eq_mul]
  · unfold maxmixQ; simp [he,nsmul_eq_mul]; ring

/-- Actual relative-entropy Hessian at the maximally mixed reference in
the Hermitian commuting direction. The eigenvalues of I/d+tX are
1/d+tλ_i in X's unitary eigenbasis. -/
def maxmixLine (A : Matrix I I ℂ) (h : A.IsHermitian) (t:ℝ) : ℝ :=
  ∑ i,TraceEntropy.Binary.rel ((Fintype.card I:ℝ)⁻¹+t*h.eigenvalues i) ((Fintype.card I:ℝ)⁻¹)

theorem maxmixLine_hessian (A : Matrix I I ℂ) (h : A.IsHermitian) [Nonempty I] :
    deriv (deriv (maxmixLine A h)) 0=maxmixQ A h := by
  let c:=(Fintype.card I:ℝ)⁻¹
  have hc : 0<c := by dsimp [c]; positivity
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ),∀ i,c+(h.eigenvalues i)*t≠0 := by
    apply Filter.eventually_all.mpr
    intro i
    have hcont : ContinuousAt (fun t:ℝ=>c+h.eigenvalues i*t) 0 := by fun_prop
    exact hcont.eventually (isOpen_compl_singleton.mem_nhds (by simpa using hc.ne'))
  let f1:ℝ→ℝ:=fun t=>∑ i,TraceEntropy.Binary.ar1 c (h.eigenvalues i) c t
  have hfirst : deriv (maxmixLine A h)=ᶠ[𝓝 0] f1 := by
    filter_upwards [hnear] with t ht
    have hh : HasDerivAt (fun t=>∑ i,TraceEntropy.Binary.ar c (h.eigenvalues i) c t)
        (f1 t) t := by
      apply HasDerivAt.fun_sum
      intro i hi; exact TraceEntropy.Binary.ar_deriv _ _ _ _ (ht i)
    have he : (fun x=>∑ i,TraceEntropy.Binary.ar c (h.eigenvalues i) c x)=maxmixLine A h := by
      funext x
      simp [maxmixLine,TraceEntropy.Binary.ar,mul_comm,c]
    rw [he] at hh
    exact hh.deriv
  have hsecond : HasDerivAt f1 (∑ i,TraceEntropy.Binary.ar2 c (h.eigenvalues i) 0) 0 := by
    apply HasDerivAt.fun_sum
    intro i hi
    exact TraceEntropy.Binary.ar1_deriv _ _ _ _ (by simpa using hc.ne')
  rw [(hsecond.congr_of_eventuallyEq hfirst).deriv]
  unfold maxmixQ
  simp [TraceEntropy.Binary.ar2,c,div_inv_eq_mul,← Finset.mul_sum,mul_comm]

/-- Product of actual normalized traceless Pauli directions yields norm 1
and maximally mixed BKM quadratic form 1. -/
theorem tensor_unit_metrics (n:ℕ) (hn:0<n) (u v z:Fin n→ℝ)
    (h : ∀ i,(u i)^2+(v i)^2+(z i)^2=1) :
    let X:=tensor n (fun i=>pauliHalf (u i) (v i) (z i))
    let hX:=tensor_hermitian n _ (fun i=>pauli_hermitian (u i) (v i) (z i))
    X.trace=0 ∧ hnTrace X hX=1 ∧ maxmixQ X hX=1 := by
  let X := tensor n (fun i=>pauliHalf (u i) (v i) (z i))
  let hX := tensor_hermitian n _ (fun i=>pauli_hermitian (u i) (v i) (z i))
  let c:ℝ:=1/(2:ℝ)^n
  have hc : 0<c := by unfold c; positivity
  have hs : X*X=((c^2:ℝ):ℂ) • 1 := by
    have he:=tensor_unit_square n u v z h
    have hpow : (1/4:ℂ)^n=((c^2:ℝ):ℂ):=by
      unfold c
      push_cast
      have hpower : (4:ℂ)^n=((2:ℂ)^n)^2 := by
        calc
          _ = ((2:ℂ)^2)^n := by norm_num
          _ = (2:ℂ)^(2*n) := (pow_mul _ _ _).symm
          _ = (2:ℂ)^(n*2) := by rw [Nat.mul_comm 2 n]
          _ = _ := pow_mul _ _ _
      simp only [div_pow,one_pow,hpower]
    rw [hpow] at he
    exact he
  have hh := trace_metric_square_uniform X hX c hc.le hs
  have hcard : (Fintype.card (Wire n):ℝ)=(2:ℝ)^n := by exact_mod_cast wire_card n
  refine ⟨tensor_trace n _ hn (fun i=>pauli_trace _ _ _),?_,?_⟩
  · rw [hh.1,hcard]; unfold c; field_simp
  · rw [hh.2,hcard]; unfold c; field_simp

/-- The second equality in (71), in the finite (all s_i>0) case.
If a factor s_i=0 the product form equals 1; the artanh expression
has the usual extended-infinity limit and must not be totalized to artanh 1=0. -/
theorem artanh_c (s:ℝ) (hs:s∈Ioc (0:ℝ) 1) :
    Real.artanh (c s)= -(Real.log s)/2 := by
  have hc0 : 0≤c s := by unfold c; exact div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
  have hc1 : c s<1 := by unfold c; apply (div_lt_one (by linarith [hs.1])).2; linarith [hs.1]
  rw [Real.artanh_eq_half_log ⟨by linarith, hc1.le⟩]
  have he : (1+c s)/(1-c s)=1/s := by
    have hd : 1+s≠0 := by linarith [hs.1]
    have hplus : 1+c s=2/(1+s) := by unfold c; field_simp [hd] <;> ring
    have hminus : 1-c s=2*s/(1+s) := by unfold c; field_simp [hd] <;> ring
    rw [hplus,hminus,div_div_div_cancel_right₀ hd]
    field_simp [hs.1.ne'] <;> ring
  rw [he,show 1/s=s⁻¹ from one_div s,Real.log_inv]
  ring

theorem hyperbolic_product (n:ℕ) (s:Fin n→ℝ) (hs:∀ i,s i∈Ioc (0:ℝ) 1) :
    c (∏ i,s i)=Real.tanh (∑ i,Real.artanh (c (s i))) := by
  have hp : 0<∏ i,s i := Finset.prod_pos fun i _=>(hs i).1
  have hp1 : ∏ i,s i≤1 := Finset.prod_le_one₀ (fun i _=>(hs i).1.le)
    (fun i _=>(hs i).2)
  have he := artanh_c (∏ i,s i) ⟨hp,hp1⟩
  have hprodlog : Real.log (∏ i,s i)=∑ i,Real.log (s i) := Real.log_prod fun i _=>(hs i).1.ne'
  have hsum : ∑ i,Real.artanh (c (s i))=Real.artanh (c (∏ i,s i)) := by
    calc
      _ = ∑ i,-(Real.log (s i))/2 := Finset.sum_congr rfl (fun i _=>artanh_c (s i) (hs i))
      _ = -(∑ i,Real.log (s i))/2 := by rw [←Finset.sum_div,Finset.sum_neg_distrib]
      _ = _ := by rw [he,hprodlog]
  rw [hsum]
  have hc0 : 0≤c (∏ i,s i) := by unfold c; exact div_nonneg (sub_nonneg.mpr hp1) (by linarith [hp])
  have hc1 : c (∏ i,s i)<1 := by unfold c; apply (div_lt_one (by linarith [hp])).2; linarith [hp]
  exact (Real.tanh_artanh ⟨by linarith,hc1⟩).symm

theorem tensor_product_ratio (n:ℕ) (s:Fin n→ℝ)
    (hs:∀ i,s i∈Icc (0:ℝ) 1) (hp:∏ i,s i<1) :
    (1-∏ i,s i)^2/(1-(∏ i,s i)^2)=c (∏ i,s i) := by
  have h0 : 0≤∏ i,s i := Finset.prod_nonneg fun i _=>(hs i).1
  unfold c
  field_simp [show 1-(∏ i,s i)^2≠0 by nlinarith,show 1+∏ i,s i≠0 by positivity] <;> ring

theorem repeated_nonisometric_limit (s:ℝ) (hs:s∈Ico (0:ℝ) 1) :
    Tendsto (fun n:ℕ=>c (s^n)) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hs.1 hs.2
  unfold c
  have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have H := (hc.sub h).div (hc.add h) (by norm_num : (1:ℝ)+0≠0)
  change Tendsto (fun n:ℕ=>(1-s^n)/(1+s^n)) atTop (𝓝 ((1-0)/(1+0))) at H
  norm_num at H
  exact H

/-- Scaled actual output Pauli tensors, with norm and quadratic form computed
from their Hermitian spectra even when a factor is singular. -/
theorem tensor_scaled_metrics (n:ℕ) (hn:0<n) (u v z s:Fin n→ℝ)
    (h : ∀ i,(u i)^2+(v i)^2+(z i)^2=1) (hs:∀ i,0≤s i) :
    let Y:=tensor n (fun i=>(s i:ℂ) • pauliHalf (u i) (v i) (z i))
    ∃ hY:Y.IsHermitian, Y.trace=0 ∧ hnTrace Y hY=∏ i,s i ∧
      maxmixQ Y hY=(∏ i,s i)^2 := by
  dsimp only
  let f : Fin n→QubitMatrix := fun i=>pauliHalf (u i) (v i) (z i)
  let p : ℝ := ∏ i,s i
  let X := tensor n f
  have hX := tensor_hermitian n f (fun i=>pauli_hermitian _ _ _)
  let Y := tensor n (fun i=>(s i:ℂ) • f i)
  have he : Y=(p:ℂ) • X := by
    unfold Y X p
    rw [tensor_smul]
    push_cast
    rfl
  have hY : Y.IsHermitian := by
    rw [he]
    change ((p:ℂ) • X)ᴴ=(p:ℂ) • X
    have hstar : star (p:ℂ)=(p:ℂ) := by simp
    have hxherm : Xᴴ=X := hX.eq
    rw [Matrix.conjTranspose_smul,hstar,hxherm]
  have hp : 0≤p:=Finset.prod_nonneg fun i _=>hs i
  let c : ℝ := p/(2:ℝ)^n
  have hc : 0≤c := by unfold c; positivity
  have hpow : (1/4:ℂ)^n=(1/((2:ℂ)^n)^2) := by
    rw [div_pow,one_pow]
    have hpower : (4:ℂ)^n=((2:ℂ)^n)^2 := by
      calc
        _ = ((2:ℂ)^2)^n := by norm_num
        _ = (2:ℂ)^(2*n) := (pow_mul _ _ _).symm
        _ = (2:ℂ)^(n*2) := by rw [Nat.mul_comm 2 n]
        _ = _ := pow_mul _ _ _
    rw [hpower]
  have hsY : Y*Y=((c^2:ℝ):ℂ) • 1 := by
    rw [he,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have hX2 : X*X=((1/4:ℂ)^n) • (1:WMat n) :=
      tensor_unit_square n u v z h
    rw [hX2,smul_smul,hpow]
    congr 1
    unfold c
    push_cast
    field_simp <;> ring
  have hmetr := trace_metric_square_uniform Y hY c hc hsY
  have hcard : (Fintype.card (Wire n):ℝ)=(2:ℝ)^n:=by exact_mod_cast wire_card n
  refine ⟨hY,?_,?_,?_⟩
  · change Y.trace=0
    have hxtr : X.trace=0 := tensor_trace n f hn (fun i=>pauli_trace _ _ _)
    rw [he,Matrix.trace_smul,hxtr,smul_zero]
  · rw [hmetr.1,hcard]; unfold c; field_simp <;> rfl
  · rw [hmetr.2,hcard]; unfold c; field_simp <;> rfl

/-- Equation (71) is attained as an individual actual tangent-direction
quotient for each product of least-singular Pauli directions. The local
map hypothesis says exactly that each displayed Pauli input is mapped to
the scaled unit Pauli output. T is the actual tensor map on pure tensors,
not an assumed bound on its coefficient. -/
theorem tensor_pauli_witness (n:ℕ) (hn:0<n)
    (u v z x y w s : Fin n→ℝ)
    (hi : ∀ i,(u i)^2+(v i)^2+(z i)^2=1)
    (ho : ∀ i,(x i)^2+(y i)^2+(w i)^2=1)
    (hs : ∀ i,s i∈Icc (0:ℝ) 1)
    (L : Fin n→QubitMatrix→ₗ[ℂ] QubitMatrix)
    (T : WMat n→ₗ[ℂ] WMat n)
    (hT : ∀ f:Fin n→QubitMatrix,T (tensor n f)=tensor n (fun i=>L i (f i)))
    (hL : ∀ i,L i (pauliHalf (u i) (v i) (z i))=
      (s i:ℂ) • pauliHalf (x i) (y i) (w i))
    (hp : ∏ i,s i<1) :
    ∃ X:WMat n, ∃ hX:X.IsHermitian, ∃ hTX:(T X).IsHermitian,
      X.trace=0 ∧ 0<maxmixQ X hX-maxmixQ (T X) hTX ∧
      (hnTrace X hX-hnTrace (T X) hTX)^2/
        (maxmixQ X hX-maxmixQ (T X) hTX)=c (∏ i,s i) := by
  let f:Fin n→QubitMatrix:=fun i=>pauliHalf (u i) (v i) (z i)
  let X:=tensor n f
  have hX:=tensor_hermitian n f (fun i=>pauli_hermitian _ _ _)
  have hm:=tensor_unit_metrics n hn u v z hi
  have he : T X=tensor n (fun i=>(s i:ℂ) • pauliHalf (x i) (y i) (w i)) := by
    unfold X
    rw [hT]
    congr 1
    funext i
    exact hL i
  obtain ⟨hY,htr,hN,hQ⟩:=tensor_scaled_metrics n hn x y w s ho (fun i=>(hs i).1)
  have hTX:(T X).IsHermitian := by rw [he]; exact hY
  have hN' : hnTrace (T X) hTX=∏ i,s i := by
    simpa only [he] using hN
  have hQ' : maxmixQ (T X) hTX=(∏ i,s i)^2 := by
    simpa only [he] using hQ
  have hP : 0≤∏ i,s i := Finset.prod_nonneg fun i _=>(hs i).1
  refine ⟨X,hX,hTX,hm.1,?_,?_⟩
  · rw [hm.2.2,hQ']; nlinarith
  · rw [hm.2.1,hm.2.2,hN',hQ']; exact tensor_product_ratio n s hs hp

/-- Exact definition of the maximally mixed tangent-supremum value set.
The product witness is a member by its actual matrix properties.
Boundedness is supplied by the independent universal envelope (Theorem 2.1)
when assembled into the full paper. -/
def tangentValues (n : ℕ) (T : WMat n→ₗ[ℂ] WMat n) : Set ℝ :=
  insert 0 {v:ℝ|∃ X:WMat n, ∃ hX:X.IsHermitian, ∃ hTX:(T X).IsHermitian,
    X.trace=0 ∧ 0<maxmixQ X hX-maxmixQ (T X) hTX ∧
    v=(hnTrace X hX-hnTrace (T X) hTX)^2/
      (maxmixQ X hX-maxmixQ (T X) hTX)}

theorem tensor_witness_lower (n:ℕ) (T:WMat n→ₗ[ℂ] WMat n) (r:ℝ)
    (hr:∃ X:WMat n, ∃ hX:X.IsHermitian, ∃ hTX:(T X).IsHermitian,
      X.trace=0 ∧ 0<maxmixQ X hX-maxmixQ (T X) hTX ∧
      (hnTrace X hX-hnTrace (T X) hTX)^2/
        (maxmixQ X hX-maxmixQ (T X) hTX)=r)
    (hb:BddAbove (tangentValues n T)) : r≤sSup (tangentValues n T) := by
  apply le_csSup hb
  rcases hr with ⟨X,hX,hTX,htr,hden,he⟩
  exact Or.inr ⟨X,hX,hTX,htr,hden,he.symm⟩

end TraceEntropy.Composition


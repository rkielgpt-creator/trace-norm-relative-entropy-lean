module
public import TraceNormV2ExplicitProofAux
public import QuantumChannel
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
@[expose] public section

open Matrix Finset Set
open scoped BigOperators ComplexConjugate ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : QMat I} (h:A.IsHermitian)

/-- Holomorphic powers of a positive definite matrix, expressed through
its actual eigenbasis and scalar exponential. Faithfulness is proved at
all analytic uses and needed for the real exponent one identity. -/
def power (z:ℂ) : QMat I := sp h (fun a=>Complex.exp (z*(Real.log a:ℂ)))

@[simp] theorem power_zero : power h 0=1 := by simp [power]

theorem power_one (ha:A.PosDef) : power h 1=A := by
  unfold power
  calc
    _=sp h (fun a=>(a:ℂ)) := by
      apply sp_congr
      intro i
      have hi : 0<h.eigenvalues i := ha.eigenvalues_pos i
      simp [←Complex.ofReal_exp,Real.exp_log hi]
    _=A:=sp_id h

theorem power_add (z w:ℂ) : power h (z+w)=power h z*power h w := by
  unfold power
  rw [sp_mul]
  apply sp_congr
  intro i; rw [add_mul,Complex.exp_add]

theorem power_conj (z:ℂ) : (power h z)ᴴ=power h (star z) := by
  unfold power
  rw [sp_star]
  apply sp_congr
  intro i
  simp [Complex.star_def,←Complex.exp_conj]

theorem power_imag_unitary (t:ℝ) :
    (power h ((t:ℂ)*Complex.I))ᴴ * power h ((t:ℂ)*Complex.I)=1 := by
  rw [power_conj,←power_add]
  have he : star ((t:ℂ)*Complex.I)+(t:ℂ)*Complex.I=0 := by simp [Complex.star_def]
  rw [he,power_zero]

theorem power_imag_unitary' (t:ℝ) :
    power h ((t:ℂ)*Complex.I) * (power h ((t:ℂ)*Complex.I))ᴴ=1 := by
  rw [power_conj,←power_add]
  have he : (t:ℂ)*Complex.I+star ((t:ℂ)*Complex.I)=0 := by simp [Complex.star_def]
  rw [he,power_zero]

theorem power_half_star_mul (t:ℝ) (ha:A.PosDef) :
    (power h ((1+(t:ℂ)*Complex.I)/2))ᴴ * power h ((1+(t:ℂ)*Complex.I)/2)=A := by
  rw [power_conj,←power_add]
  have he : star ((1+(t:ℂ)*Complex.I)/2)+(1+(t:ℂ)*Complex.I)/2=1 := by simp [Complex.star_def]; ring
  rw [he,power_one h ha]

theorem power_neg_mul (z:ℂ) : power h (-z)*power h z=1 := by
  rw [←power_add,neg_add_cancel,power_zero]

theorem power_mul_neg (z:ℂ) : power h z*power h (-z)=1 := by
  rw [←power_add,add_neg_cancel,power_zero]

theorem power_entry_deriv (a b z:ℂ) (i j:I) :
    HasDerivAt (fun w=>power h (a+b*w) i j)
      (b*(power h (a+b*z)*matLog h) i j) z := by
  unfold power matLog
  rw [sp_mul,sp_apply]
  simp_rw [sp_apply h]
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro k hk
  let c:= (Real.log (h.eigenvalues k):ℂ)
  let u:= (h.eigenvectorUnitary:QMat I) i k
  let v:=star ((h.eigenvectorUnitary:QMat I) j k)
  have hd : HasDerivAt (fun w:ℂ=> (a+b*w)*c) (b*c) z := by
    simpa using ((((hasDerivAt_id z).const_mul b).const_add a).mul_const c)
  have he := ((Complex.hasDerivAt_exp ((a+b*z)*c)).comp z hd).const_mul u
  have hf:=he.mul_const v
  change HasDerivAt (fun w=>u*Complex.exp ((a+b*w)*c)*v)
    (b*(u*(Complex.exp ((a+b*z)*c)*c)*v)) z
  have heq : b*(u*(Complex.exp ((a+b*z)*c)*c)*v)=u*(Complex.exp ((a+b*z)*c)*(b*c))*v:=by ring
  rw [heq]
  exact hf

end TraceEntropy.Quantum

namespace TraceEntropy.Quantum

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Coordinatewise holomorphic derivative of a finite matrix function.
Using coordinates avoids importing unneeded Schatten norm infrastructure. -/
def EntryDeriv (f:ℂ→Matrix m n ℂ) (F:Matrix m n ℂ) (z:ℂ) : Prop :=
    ∀ i j, HasDerivAt (fun w=>f w i j) (F i j) z

namespace EntryDeriv

theorem const (A:Matrix m n ℂ) (z:ℂ) : EntryDeriv (fun _=>A) 0 z := by
  intro i j; simpa using hasDerivAt_const z (A i j)

theorem add {f g:ℂ→Matrix m n ℂ} {F G:Matrix m n ℂ} {z:ℂ}
    (hf:EntryDeriv f F z) (hg:EntryDeriv g G z) :
    EntryDeriv (fun w=>f w+g w) (F+G) z := by
  intro i j
  change HasDerivAt ((fun w=>f w i j)+(fun w=>g w i j)) (F i j+G i j) z
  exact (hf i j).add (hg i j)

theorem mul {f:ℂ→Matrix m n ℂ} {g:ℂ→Matrix n p ℂ}
    {F:Matrix m n ℂ} {G:Matrix n p ℂ} {z:ℂ}
    (hf:EntryDeriv f F z) (hg:EntryDeriv g G z) :
    EntryDeriv (fun w=>f w*g w) (F*g z+f z*G) z := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,←Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro k hk
  convert (hf i k).mul (hg k j) using 1 <;> ring

theorem trace {f:ℂ→Matrix n n ℂ} {F:Matrix n n ℂ} {z:ℂ} (hf:EntryDeriv f F z) :
    HasDerivAt (fun w=>(f w).trace) F.trace z := by
  unfold Matrix.trace
  apply HasDerivAt.fun_sum
  intro i hi
  exact hf i i

end EntryDeriv

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

theorem entryDeriv_power {A:QMat I} (h:A.IsHermitian) (a b z:ℂ) :
    EntryDeriv (fun w=>power h (a+b*w)) (b • (power h (a+b*z)*matLog h)) z := by
  intro i j
  simpa [Matrix.smul_apply,smul_eq_mul] using power_entry_deriv h a b z i j

theorem entryDeriv_lift {f:ℂ→QMat I} {F:QMat I} {z:ℂ} (hf:EntryDeriv f F z) :
    EntryDeriv (fun w=>(Channel.lift (f w):QMat (I×E))) (Channel.lift F) z := by
  intro i j
  by_cases he:i.2=j.2
  · simpa [Channel.lift,he] using hf i.1 j.1
  · simpa [Channel.lift,he] using hasDerivAt_const z (0:ℂ)

/-- A uniform entry bound on the closed strip. Complex powers have this
bound because only the real part of the exponent enters their modulus. -/
def EntryBound (f:ℂ→Matrix m n ℂ) (B:ℝ) : Prop :=
  0≤B ∧ ∀ z, z.re∈Icc (0:ℝ) 1 → ∀ i j, ‖f z i j‖≤B

namespace EntryBound

theorem const (A:Matrix m n ℂ) : ∃ B,EntryBound (fun _=>A) B := by
  let B:=∑ i,∑ j,‖A i j‖
  refine ⟨B,by positivity,?_⟩
  intro z hz i j
  exact (Finset.single_le_sum (fun k _=>norm_nonneg (A i k)) (mem_univ j)).trans
    (Finset.single_le_sum (fun k _=>Finset.sum_nonneg fun j _=>norm_nonneg (A k j)) (mem_univ i))

theorem mul {f:ℂ→Matrix m n ℂ} {g:ℂ→Matrix n p ℂ} {B D:ℝ}
    (hf:EntryBound f B) (hg:EntryBound g D) :
    EntryBound (fun z=>f z*g z) ((Fintype.card n:ℝ)*B*D) := by
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hf.1) hg.1,?_⟩
  intro z hz i j
  change ‖(f z*g z) i j‖≤_
  rw [Matrix.mul_apply]
  calc
    ‖∑ k,f z i k*g z k j‖≤∑ k,‖f z i k*g z k j‖ := norm_sum_le _ _
    _≤∑ k,B*D := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul (hf.2 z hz i k) (hg.2 z hz k j) (norm_nonneg _) hf.1
    _=(Fintype.card n:ℝ)*B*D := by simp; ring

theorem trace {f:ℂ→Matrix n n ℂ} {B:ℝ} (hf:EntryBound f B) :
    ∀ z, z.re∈Icc (0:ℝ) 1 → ‖(f z).trace‖≤(Fintype.card n:ℝ)*B := by
  intro z hz
  unfold Matrix.trace
  simp only [Matrix.diag_apply]
  calc
    ‖∑ i,f z i i‖≤∑ i,‖f z i i‖:=norm_sum_le _ _
    _≤∑ _i:n,B:=Finset.sum_le_sum fun i _=>hf.2 z hz i i
    _=_:=by simp
end EntryBound

theorem affine_power_bound {A:QMat I} (h:A.IsHermitian) (a b:ℝ) :
    ∃ B,EntryBound (fun z=>power h ((a:ℂ)+(b:ℂ)*z)) B := by
  let T:= (h.eigenvectorUnitary:QMat I)
  let S:=∑ i,∑ j,∑ k,‖T i k‖*Real.exp ((|a| + |b|) * |Real.log (h.eigenvalues k)|)*‖T j k‖
  refine ⟨S,by positivity,?_⟩
  intro z hz i j
  change ‖power h ((a:ℂ)+(b:ℂ)*z) i j‖≤S
  rw [power,sp_apply]
  calc
    ‖∑ k,T i k*Complex.exp (((a:ℂ)+(b:ℂ)*z)*(Real.log (h.eigenvalues k):ℂ))*star (T j k)‖
      ≤∑ k, ‖T i k*Complex.exp (((a:ℂ)+(b:ℂ)*z)*(Real.log (h.eigenvalues k):ℂ))*star (T j k)‖ := norm_sum_le _ _
    _≤∑ k,‖T i k‖*Real.exp ((|a| + |b|) * |Real.log (h.eigenvalues k)|)*‖T j k‖ := by
      apply Finset.sum_le_sum
      intro k hk
      have ha : |a+b*z.re| ≤ |a| + |b| := by
        calc |a+b*z.re| ≤ |a| + |b*z.re| := abs_add_le _ _
          _=|a| + |b| * z.re := by rw [abs_mul,abs_of_nonneg hz.1]
          _≤|a| + |b| := by
            have ht:=mul_le_mul_of_nonneg_left hz.2 (abs_nonneg b)
            linarith
      have hm : (a+b*z.re)*Real.log (h.eigenvalues k) ≤ (|a| + |b|) * |Real.log (h.eigenvalues k)| := by
        calc _≤|(a+b*z.re)*Real.log (h.eigenvalues k)| := le_abs_self _
          _=|a+b*z.re| * |Real.log (h.eigenvalues k)| := abs_mul _ _
          _≤_ := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,norm_star]
      gcongr
    _≤S := by
      let F (i j k:I):ℝ:=‖T i k‖*Real.exp ((|a| + |b|) * |Real.log (h.eigenvalues k)|)*‖T j k‖
      have hp (i j k:I):0≤F i j k:=by dsimp [F]; positivity
      change (∑ k,F i j k)≤∑ i':I,∑ j':I,∑ k:I,F i' j' k
      calc
        _≤∑ j':I,∑ k:I,F i j' k:=Finset.single_le_sum (fun j' _=>Finset.sum_nonneg fun k _=>hp i j' k) (mem_univ j)
        _≤_:=Finset.single_le_sum (fun i' _=>Finset.sum_nonneg fun j' _=>Finset.sum_nonneg fun k _=>hp i' j' k) (mem_univ i)

theorem lift_bound {f:ℂ→QMat I} {B:ℝ} (hf:EntryBound f B) :
    EntryBound (fun z=>(Channel.lift (f z):QMat (I×E))) B := by
  refine ⟨hf.1,?_⟩
  intro z hz i j
  by_cases he:i.2=j.2
  · simpa [Channel.lift,he] using hf.2 z hz i.1 j.1
  · simpa [Channel.lift,he] using hf.1

end TraceEntropy.Quantum

module
public import TraceNormV2ExplicitProofAux
public import QuantumUnitalTangent
@[expose] public section

open Matrix Set Finset
open scoped BigOperators ComplexConjugate ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {E:Type*} [Fintype E] [DecidableEq E]

def pauliMin (ell:BlochVec):ℝ:=min |ell 0| (min |ell 1| |ell 2|)

theorem pauliMin_nonneg (ell:BlochVec) : 0≤pauliMin ell:=le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))

theorem pauliMin_le (ell:BlochVec) (i:Fin 3) : pauliMin ell≤|ell i| := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem pauliMin_attain (ell:BlochVec) : ∃ i:Fin 3,pauliMin ell=|ell i| := by
  rcases le_total |ell 0| (min |ell 1| |ell 2|) with h|h
  · exact ⟨0,min_eq_left h⟩
  · rw [pauliMin,min_eq_right h]
    rcases le_total |ell 1| |ell 2| with h|h
    · exact ⟨1,min_eq_left h⟩
    · exact ⟨2,min_eq_right h⟩

def blochAxis (i:Fin 3):BlochVec:=fun j=>if i=j then 1 else 0

theorem blochAxis_unit (i:Fin 3) : blochAxis i∈bSphere:=by
  fin_cases i <;> norm_num [bSphere,bNorm,blochAxis]

/-- Least singular value of a physically diagonal Bloch action is the
minimum absolute multiplier, not the maximum contraction coefficient. -/
theorem diagonal_bloch_least (C:Channel (Fin 2) E) (ell:BlochVec)
    (hd:∀ x:BlochVec,∀ i,blochT C x i=ell i*x i):
    leastSingular C=pauliMin ell := by
  let s:=pauliMin ell
  have hs:0≤s:=pauliMin_nonneg ell
  have hlow (x:BlochVec) (hx:x∈bSphere) : s≤bNorm (blochT C x):=by
    have hn:bNorm x=1:=hx
    have h0:s≤|ell 0|:=pauliMin_le ell 0
    have h1:s≤|ell 1|:=pauliMin_le ell 1
    have h2:s≤|ell 2|:=pauliMin_le ell 2
    have h0sq:s^2≤(ell 0)^2:=by rw [←sq_abs (ell 0)]; exact (sq_le_sq₀ hs (abs_nonneg _)).mpr h0
    have h1sq:s^2≤(ell 1)^2:=by rw [←sq_abs (ell 1)]; exact (sq_le_sq₀ hs (abs_nonneg _)).mpr h1
    have h2sq:s^2≤(ell 2)^2:=by rw [←sq_abs (ell 2)]; exact (sq_le_sq₀ hs (abs_nonneg _)).mpr h2
    have hsum:=bNorm_sq x;rw [hn] at hsum
    have hh:=bNorm_sq (blochT C x);rw [hd,hd,hd] at hh
    have H:s^2≤bNorm (blochT C x)^2:=by
      nlinarith [mul_le_mul_of_nonneg_right h0sq (sq_nonneg (x 0)),
        mul_le_mul_of_nonneg_right h1sq (sq_nonneg (x 1)),
        mul_le_mul_of_nonneg_right h2sq (sq_nonneg (x 2)),congrArg (fun y=>s^2*y) hsum]
    nlinarith [bNorm_nonneg (blochT C x)]
  obtain ⟨i,hi⟩:=pauliMin_attain ell
  have haxis:bNorm (blochT C (blochAxis i))=|ell i|:=by
    unfold bNorm
    rw [hd,hd,hd]
    fin_cases i <;> simp [blochAxis,Real.sqrt_sq_eq_abs]
  obtain ⟨x,hx,hmin,hforall⟩:=leastSingular_attained C
  apply le_antisymm
  · rw [hi]
    calc
      leastSingular C≤bNorm (blochT C (blochAxis i)):=hforall _ (blochAxis_unit i)
      _=|ell i|:=haxis
  · rw [←hmin]
    exact hlow x hx

theorem pauli_coefficient_formula (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (ell:BlochVec)
    (hd:∀ x:BlochVec,∀ i,blochT C x i=ell i*x i):
    coefficient C maximallyMixed=(1-pauliMin ell)/(1+pauliMin ell) ∧
    tangentCoefficient C maximallyMixed=(1-pauliMin ell)/(1+pauliMin ell):=by
  rw [unital_coefficient C hu,exact_unital_tangent_coefficient C hu,diagonal_bloch_least C ell hd]
  exact ⟨rfl,rfl⟩

/-- Literal Pauli matrices, including the complex Y matrix. -/
def pauliOperator (i:Fin 4):QMat (Fin 2) :=
  ![1, !![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]] i

theorem pauli_unitary_left (i:Fin 4): (pauliOperator i)ᴴ*pauliOperator i=1 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauliOperator,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,Matrix.one_apply,Complex.star_def,Complex.I_sq]

theorem pauli_unitary_right (i:Fin 4): pauliOperator i*(pauliOperator i)ᴴ=1 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauliOperator,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,Matrix.one_apply,Complex.star_def,Complex.I_sq]

def actualPauliK (p:Fin 4→ℝ) (i:Fin 4):QMat (Fin 2):=
  ((Real.sqrt (p i)):ℂ) • pauliOperator i

theorem pauliK_tp (p:Fin 4→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1):
    ∑ i,(actualPauliK p i)ᴴ*actualPauliK p i=(1:QMat (Fin 2)) := by
  have he (i:Fin 4):(actualPauliK p i)ᴴ*actualPauliK p i=(p i:ℂ) • (1:QMat (Fin 2)):=by
    unfold actualPauliK
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,pauli_unitary_left,smul_smul]
    simp only [Complex.star_def,Complex.conj_ofReal,←pow_two]
    rw [←Complex.ofReal_pow,Real.sq_sqrt (hp i)]
  simp_rw [he]
  rw [←Finset.sum_smul,←Complex.ofReal_sum,hs,Complex.ofReal_one,one_smul]

def actualPauliChannel (p:Fin 4→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1):Channel (Fin 2) (Fin 4):=
  ⟨actualPauliK p,pauliK_tp p hp hs⟩

def pauliMultipliers (p:Fin 4→ℝ):BlochVec:=
  ![p 0+p 1-p 2-p 3,p 0-p 1+p 2-p 3,p 0-p 1-p 2+p 3]

theorem actualPauliK_action (p:Fin 4→ℝ) (hp:∀ i,0≤p i) (j:Fin 4) (A:QMat (Fin 2)):
    (actualPauliK p j)*A*(actualPauliK p j)ᴴ=
      (p j:ℝ) • (pauliOperator j*A*(pauliOperator j)ᴴ):=by
  unfold actualPauliK
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  simp only [Complex.star_def,Complex.conj_ofReal,←pow_two]
  rw [←Complex.ofReal_pow,Real.sq_sqrt (hp j)]
  rfl

theorem actualPauli_unital (p:Fin 4→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1):
    Fixes (actualPauliChannel p hp hs) maximallyMixed := by
  change (actualPauliChannel p hp hs).apply b0=b0
  rw [b0_scalar]
  change (∑ j:Fin 4,actualPauliK p j*((1/2:ℝ) • (1:QMat (Fin 2)))*(actualPauliK p j)ᴴ)=_
  simp_rw [actualPauliK_action p hp,Matrix.mul_smul,Matrix.smul_mul,mul_one,pauli_unitary_right,smul_smul]
  rw [←Finset.sum_smul,←Finset.sum_mul,hs,one_mul]

theorem actualPauli_diagonal (p:Fin 4→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1) (x:BlochVec) (i:Fin 3):
    blochT (actualPauliChannel p hp hs) x i=pauliMultipliers p i*x i:=by
  change bExtract (∑ j,(actualPauliK p j)*bLin x*(actualPauliK p j)ᴴ) i=_
  simp_rw [actualPauliK_action p hp]
  fin_cases i <;>
    simp [bExtract,bLin,bMat,b0,TraceEntropy.Bloch.ρ,pauliOperator,pauliMultipliers,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.sum_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.im_sum,
      Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.star_def] <;> ring

theorem actualPauli_coefficient (p:Fin 4→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1):
    coefficient (actualPauliChannel p hp hs) maximallyMixed=singularFormula (pauliMin (pauliMultipliers p)) ∧
    tangentCoefficient (actualPauliChannel p hp hs) maximallyMixed=singularFormula (pauliMin (pauliMultipliers p)) :=
  pauli_coefficient_formula _ (actualPauli_unital p hp hs) _ (actualPauli_diagonal p hp hs)

end TraceEntropy.Quantum

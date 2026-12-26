module
public import TraceNormV2ExplicitProofAux
public import BinaryCore
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section

open scoped BigOperators
open Finset Set Filter

noncomputable section

namespace TraceEntropy.Binary

def rel (z c : ℝ) : ℝ := z * (Real.log z - Real.log c)
def ar (A B c x : ℝ) : ℝ := rel (A+B*x) c
def ar1 (A B c x : ℝ) : ℝ := B*(Real.log (A+B*x)-Real.log c+1)
def ar2 (A B x : ℝ) : ℝ := B^2/(A+B*x)
def ar3 (A B x : ℝ) : ℝ := -B^3/(A+B*x)^2
def ar4 (A B x : ℝ) : ℝ := 2*B^4/(A+B*x)^3

theorem affine_deriv (A B x : ℝ) : HasDerivAt (fun y : ℝ => A+B*y) B x := by
  convert (hasDerivAt_const x A).add ((hasDerivAt_id x).const_mul B) using 1
  · rfl
  · ring

theorem ar_deriv (A B c x : ℝ) (hz : A+B*x ≠ 0) :
    HasDerivAt (ar A B c) (ar1 A B c x) x := by
  have h := affine_deriv A B x
  have hl0 : HasDerivAt Real.log ((A+B*x)⁻¹) (A+B*x) := Real.hasDerivAt_log hz
  have hl : HasDerivAt (fun y : ℝ => Real.log (A+B*y)) ((A+B*x)⁻¹*B) x := by
    convert hl0.comp x h using 1
    rfl
  have hp := h.mul (hl.sub (hasDerivAt_const x (Real.log c)))
  convert hp using 1
  · rfl
  · unfold ar1
    simp only [Pi.sub_apply]
    field_simp [hz] <;> ring

theorem ar1_deriv (A B c x : ℝ) (hz : A+B*x ≠ 0) :
    HasDerivAt (ar1 A B c) (ar2 A B x) x := by
  have h := affine_deriv A B x
  have hl := (Real.hasDerivAt_log hz).comp x h
  have hp := ((hl.sub (hasDerivAt_const x (Real.log c))).add (hasDerivAt_const x 1)).const_mul B
  convert hp using 1
  · rfl
  · unfold ar2
    field_simp [hz] <;> ring

theorem ar2_deriv (A B x : ℝ) (hz : A+B*x ≠ 0) :
    HasDerivAt (ar2 A B) (ar3 A B x) x := by
  have hp := (hasDerivAt_const x (B^2)).div (affine_deriv A B x) hz
  convert hp using 1
  · rfl
  · unfold ar3
    field_simp [hz] <;> ring

theorem ar3_deriv (A B x : ℝ) (hz : A+B*x ≠ 0) :
    HasDerivAt (ar3 A B) (ar4 A B x) x := by
  have hz2 : (A+B*x)^2 ≠ 0 := pow_ne_zero _ hz
  have hp := (hasDerivAt_const x (-B^3)).div ((affine_deriv A B x).pow 2) hz2
  convert hp using 1
  · rfl
  · unfold ar4
    simp only [Pi.pow_apply]
    field_simp [hz] <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Experiment
variable (K : Experiment ι)

theorem ν_eq_affine (x : ℝ) (i : ι) : K.ν x i = K.p0 i + K.δ i*x := by
  unfold ν δ; ring

def binaryKL (a x : ℝ) : ℝ := rel x a + rel (1-x) (1-a)
def outputKL (a x : ℝ) : ℝ := ∑ i, rel (K.ν x i) (K.ν a i)

/-- The actual entropy deficit as a function of input mass. -/
def G (a x : ℝ) : ℝ := ar 0 1 a x + ar 1 (-1) (1-a) x -
  ∑ i, ar (K.p0 i) (K.δ i) (K.ν a i) x

theorem G_eq_actual (a x : ℝ) : K.G a x = binaryKL a x - K.outputKL a x := by
  unfold G binaryKL outputKL ar
  simp only [zero_add, one_mul, neg_mul, one_mul, ← sub_eq_add_neg]
  simp_rw [K.ν_eq_affine]

def G1 (a x : ℝ) : ℝ := ar1 0 1 a x + ar1 1 (-1) (1-a) x -
  ∑ i, ar1 (K.p0 i) (K.δ i) (K.ν a i) x

def G2 (x : ℝ) : ℝ := ar2 0 1 x + ar2 1 (-1) x -
  ∑ i, ar2 (K.p0 i) (K.δ i) x

def G3 (x : ℝ) : ℝ := ar3 0 1 x + ar3 1 (-1) x -
  ∑ i, ar3 (K.p0 i) (K.δ i) x

def G4 (x : ℝ) : ℝ := ar4 0 1 x + ar4 1 (-1) x -
  ∑ i, ar4 (K.p0 i) (K.δ i) x

theorem G_deriv (a x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (K.G a) (K.G1 a x) x := by
  have h0 : (0:ℝ)+1*x ≠ 0 := by simpa using hx0.ne'
  have h1 : (1:ℝ)+(-1)*x ≠ 0 := by linarith
  have hs : HasDerivAt
      (fun y => ∑ i, ar (K.p0 i) (K.δ i) (K.ν a i) y)
      (∑ i, ar1 (K.p0 i) (K.δ i) (K.ν a i) x) x := by
    apply HasDerivAt.fun_sum
    intro i hi
    exact ar_deriv _ _ _ _ (by rw [← K.ν_eq_affine]; exact (K.ν_pos x hx0 hx1 i).ne')
  convert ((ar_deriv 0 1 a x h0).add (ar_deriv 1 (-1) (1-a) x h1)).sub hs using 1
  all_goals rfl

theorem G1_deriv (a x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (K.G1 a) (K.G2 x) x := by
  have h0 : (0:ℝ)+1*x ≠ 0 := by simpa using hx0.ne'
  have h1 : (1:ℝ)+(-1)*x ≠ 0 := by linarith
  have hs : HasDerivAt
      (fun y => ∑ i, ar1 (K.p0 i) (K.δ i) (K.ν a i) y)
      (∑ i, ar2 (K.p0 i) (K.δ i) x) x := by
    apply HasDerivAt.fun_sum
    intro i hi
    exact ar1_deriv _ _ _ _ (by rw [← K.ν_eq_affine]; exact (K.ν_pos x hx0 hx1 i).ne')
  convert ((ar1_deriv 0 1 a x h0).add (ar1_deriv 1 (-1) (1-a) x h1)).sub hs using 1
  all_goals rfl

theorem G2_deriv (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt K.G2 (K.G3 x) x := by
  have h0 : (0:ℝ)+1*x ≠ 0 := by simpa using hx0.ne'
  have h1 : (1:ℝ)+(-1)*x ≠ 0 := by linarith
  have hs : HasDerivAt
      (fun y => ∑ i, ar2 (K.p0 i) (K.δ i) y)
      (∑ i, ar3 (K.p0 i) (K.δ i) x) x := by
    apply HasDerivAt.fun_sum
    intro i hi
    exact ar2_deriv _ _ _ (by rw [← K.ν_eq_affine]; exact (K.ν_pos x hx0 hx1 i).ne')
  convert ((ar2_deriv 0 1 x h0).add (ar2_deriv 1 (-1) x h1)).sub hs using 1
  all_goals rfl

theorem G3_deriv (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt K.G3 (K.G4 x) x := by
  have h0 : (0:ℝ)+1*x ≠ 0 := by simpa using hx0.ne'
  have h1 : (1:ℝ)+(-1)*x ≠ 0 := by linarith
  have hs : HasDerivAt
      (fun y => ∑ i, ar3 (K.p0 i) (K.δ i) y)
      (∑ i, ar4 (K.p0 i) (K.δ i) x) x := by
    apply HasDerivAt.fun_sum
    intro i hi
    exact ar3_deriv _ _ _ (by rw [← K.ν_eq_affine]; exact (K.ν_pos x hx0 hx1 i).ne')
  convert ((ar3_deriv 0 1 x h0).add (ar3_deriv 1 (-1) x h1)).sub hs using 1
  all_goals rfl

theorem G2_eq_F2 (x : ℝ) : K.G2 x = K.F2 x := by
  unfold G2 F2 h ar2
  simp only [one_pow, neg_one_sq, zero_add, one_mul, neg_mul, one_mul, ← sub_eq_add_neg, K.ν_eq_affine]

theorem G4_eq_F4 (x : ℝ) : K.G4 x = K.F4 x := by
  unfold G4 F4 h₂ ar4
  norm_num [K.ν_eq_affine, ← sub_eq_add_neg]
  
theorem G_ref (a : ℝ) : K.G a a = 0 := by
  rw [K.G_eq_actual]
  simp [binaryKL, outputKL, rel]

theorem G1_ref (a : ℝ) : K.G1 a a = 0 := by
  unfold G1 ar1
  simp only [zero_add, one_mul, sub_self, zero_add, neg_mul, one_mul, ← sub_eq_add_neg]
  simp_rw [← K.ν_eq_affine]
  simp only [sub_self, zero_add, mul_one, K.sum_δ]

def Xi (a : ℝ) : ℝ := -1/a^2 + 1/(1-a)^2 + ∑ i, (K.δ i)^3/(K.ν a i)^2

theorem G3_ref (a : ℝ) : K.G3 a = K.Xi a := by
  unfold G3 Xi ar3
  simp_rw [← K.ν_eq_affine]
  norm_num [neg_div,Finset.sum_neg_distrib] <;> ring

end Experiment
end TraceEntropy.Binary


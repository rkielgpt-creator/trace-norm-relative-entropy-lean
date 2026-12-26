module
public import TraceNormV2ExplicitProofAux
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section

open scoped BigOperators
open Finset Set

noncomputable section

namespace TraceEntropy.Binary

variable {ι : Type*} [Fintype ι]

/-- A finite-output binary experiment, with symbols absent from both rows discarded. -/
structure Experiment (ι : Type*) [Fintype ι] where
  p0 : ι → ℝ
  p1 : ι → ℝ
  p0_nonneg : ∀ i, 0 ≤ p0 i
  p1_nonneg : ∀ i, 0 ≤ p1 i
  sum_p0 : ∑ i, p0 i = 1
  sum_p1 : ∑ i, p1 i = 1
  support : ∀ i, 0 < p0 i + p1 i

namespace Experiment
variable (K : Experiment ι)

def δ (i : ι) : ℝ := K.p1 i - K.p0 i
def ν (x : ℝ) (i : ι) : ℝ := (1-x) * K.p0 i + x*K.p1 i
def q : ℝ := (∑ i, |K.δ i|) / 2
def ω : ℝ := 1-K.q

def h (x : ℝ) : ℝ := 1/x + 1/(1-x)
def h₂ (x : ℝ) : ℝ := 2/x^3 + 2/(1-x)^3

theorem sum_δ : ∑ i, K.δ i = 0 := by
  simp [δ, Finset.sum_sub_distrib, K.sum_p0, K.sum_p1]

theorem ν_pos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (i : ι) : 0 < K.ν x i := by
  unfold ν
  have h0 := K.p0_nonneg i
  have h1 := K.p1_nonneg i
  have hs := K.support i
  by_cases hp : 0 < K.p0 i
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hx1) hp) (mul_nonneg hx0.le h1)
  · have hp1 : 0 < K.p1 i := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hx1.le) h0) (mul_pos hx0 hp1)

theorem ν_ge_posδ (x : ℝ) (i : ι) : x * K.δ i ≤ K.ν x i := by
  unfold ν δ
  nlinarith [K.p0_nonneg i]

theorem ν_ge_negδ (x : ℝ) (i : ι) : (1-x)*(-K.δ i) ≤ K.ν x i := by
  unfold ν δ
  nlinarith [K.p1_nonneg i]

theorem q_nonneg : 0 ≤ K.q := by unfold q; positivity

theorem sum_posδ : ∑ i, max (K.δ i) 0 = K.q := by
  have hpoint : ∀ i, max (K.δ i) 0 = (|K.δ i| + K.δ i)/2 := by
    intro i
    by_cases h : 0 ≤ K.δ i
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right (le_of_not_ge h), abs_of_neg (lt_of_not_ge h)]; ring
  calc
    _ = (∑ i, (|K.δ i| + K.δ i))/2 := by
      rw [Finset.sum_div]
      simp_rw [hpoint]
    _ = K.q := by rw [Finset.sum_add_distrib, K.sum_δ, add_zero, q]
  
theorem sum_negδ : ∑ i, max (-K.δ i) 0 = K.q := by
  have hpoint : ∀ i, max (-K.δ i) 0 = (|K.δ i| - K.δ i)/2 := by
    intro i
    by_cases h : 0 ≤ K.δ i
    · rw [max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
    · rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge h)), abs_of_neg (lt_of_not_ge h)]; ring
  calc
    _ = (∑ i, (|K.δ i| - K.δ i))/2 := by
      simp_rw [hpoint, div_eq_mul_inv, Finset.sum_mul]
    _ = K.q := by rw [Finset.sum_sub_distrib, K.sum_δ, sub_zero, q]

theorem q_le_one : K.q ≤ 1 := by
  rw [← K.sum_posδ]
  calc
    ∑ i, max (K.δ i) 0 ≤ ∑ i, K.p1 i := by
      apply Finset.sum_le_sum
      intro i hi
      exact max_le (by unfold δ; linarith [K.p0_nonneg i]) (K.p1_nonneg i)
    _ = 1 := K.sum_p1

theorem δpow_bound (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (i : ι) (k : ℕ) :
    |K.δ i| ^ (k+1) / (K.ν x i)^k ≤
      (max (K.δ i) 0)/x^k + (max (-K.δ i) 0)/(1-x)^k := by
  have hp := K.ν_pos x hx0 hx1 i
  by_cases hd : 0 ≤ K.δ i
  · rw [abs_of_nonneg hd, max_eq_left hd, max_eq_right (neg_nonpos.mpr hd), zero_div, add_zero]
    apply (div_le_div_iff₀ (pow_pos hp _) (pow_pos hx0 _)).2
    rw [pow_succ]
    have hm := pow_le_pow_left₀ (mul_nonneg hx0.le hd) (K.ν_ge_posδ x i) k
    rw [mul_pow] at hm
    nlinarith [mul_le_mul_of_nonneg_left hm hd]
  · have hn : 0 ≤ -K.δ i := neg_nonneg.mpr (le_of_not_ge hd)
    rw [abs_of_neg (lt_of_not_ge hd), max_eq_right (le_of_not_ge hd), max_eq_left hn, zero_div, zero_add]
    apply (div_le_div_iff₀ (pow_pos hp _) (pow_pos (sub_pos.mpr hx1) _)).2
    rw [pow_succ]
    have hm := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hx1.le) hn) (K.ν_ge_negδ x i) k
    rw [mul_pow] at hm
    nlinarith [mul_le_mul_of_nonneg_left hm hn]

theorem sum_δpow_bound (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (k : ℕ) :
    (∑ i, |K.δ i| ^ (k+1) / (K.ν x i)^k) ≤ K.q * (1/x^k + 1/(1-x)^k) := by
  calc
    _ ≤ ∑ i, (max (K.δ i) 0 / x^k + max (-K.δ i) 0/(1-x)^k) :=
      Finset.sum_le_sum fun i _ => K.δpow_bound x hx0 hx1 i k
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, K.sum_posδ, K.sum_negδ]
      ring

def F2 (x : ℝ) : ℝ := h x - ∑ i, (K.δ i)^2 / K.ν x i
def F4 (x : ℝ) : ℝ := h₂ x - ∑ i, 2*(K.δ i)^4 / (K.ν x i)^3

theorem curvature2 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    K.ω * h x ≤ K.F2 x := by
  have hb := K.sum_δpow_bound x hx0 hx1 1
  simp only [one_add_one_eq_two, sq_abs, pow_one] at hb
  unfold F2 h ω
  linarith

theorem curvature4 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    K.ω * h₂ x ≤ K.F4 x := by
  have hb := K.sum_δpow_bound x hx0 hx1 3
  have hp : ∀ i, |K.δ i| ^ 4 = (K.δ i)^4 := by
    intro i
    rw [show (4:ℕ)=2*2 by decide, pow_mul, pow_mul, sq_abs]
  simp only [Nat.reduceAdd, hp] at hb
  unfold F4 h₂ ω
  have he : (∑ i, 2 * K.δ i ^ 4 / K.ν x i ^ 3) = 2 * (∑ i, K.δ i ^ 4 / K.ν x i ^ 3) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he]
  calc
    (1-K.q)*(2/x^3+2/(1-x)^3) = 2/x^3+2/(1-x)^3 - 2*(K.q*(1/x^3+1/(1-x)^3)) := by ring
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hb (by norm_num)) _

end Experiment
end TraceEntropy.Binary


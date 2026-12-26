module
public import TraceNormV2ExplicitProofAux
public import BinaryCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic
@[expose] public section

open scoped BigOperators
open Finset Set
open TraceEntropy.Binary

noncomputable section
namespace TraceEntropy.Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- A finite stochastic channel, with a faithful reference and only outputs
of positive reference mass. These are exactly the paper's hypotheses. -/
structure FixedChannel (X Y : Type*) [Fintype X] [Fintype Y] where
  K : X → Y → ℝ
  K_nonneg : ∀ x y,0≤K x y
  row_sum : ∀ x,∑ y,K x y=1
  μ : X→ℝ
  μ_pos : ∀ x,0<μ x
  μ_sum : ∑ x,μ x=1
  output_support : ∀ y,0<∑ x,μ x*K x y

namespace FixedChannel
variable (K : FixedChannel X Y)

def Law (p : X→ℝ) : Prop := (∀ x,0≤p x) ∧ ∑ x,p x=1
def out (p : X→ℝ) (y : Y) : ℝ := ∑ x,p x*K.K x y
def ν : Y→ℝ := K.out K.μ
def Delta (p : X→ℝ) : ℝ :=
  (∑ x,|p x-K.μ x|)-(∑ y,|K.out p y-K.ν y|)
def Sigma (p : X→ℝ) : ℝ :=
  (∑ x,rel (p x) (K.μ x))-(∑ y,rel (K.out p y) (K.ν y))
def massA (p : X→ℝ) (x : X) (y : Y) : ℝ := p x*K.K x y
def massB (p : X→ℝ) (x : X) (y : Y) : ℝ := K.out p y*(K.μ x*K.K x y/K.ν y)

theorem μ_law : Law K.μ := ⟨fun x=>(K.μ_pos x).le,K.μ_sum⟩
theorem ν_pos (y : Y) : 0<K.ν y := K.output_support y

theorem out_nonneg (p : X→ℝ) (hp : Law p) (y : Y) : 0≤K.out p y :=
  Finset.sum_nonneg fun x _=>mul_nonneg (hp.1 x) (K.K_nonneg x y)

theorem out_sum (p : X→ℝ) (hp : Law p) : ∑ y,K.out p y=1 := by
  unfold out
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,K.row_sum,mul_one]
  exact hp.2

theorem massA_nonneg (p : X→ℝ) (hp : Law p) (x : X) (y : Y) : 0≤K.massA p x y :=
  mul_nonneg (hp.1 x) (K.K_nonneg x y)

theorem massB_nonneg (p : X→ℝ) (hp : Law p) (x : X) (y : Y) : 0≤K.massB p x y :=
  mul_nonneg (K.out_nonneg p hp y) (div_nonneg
    (mul_nonneg (K.μ_pos x).le (K.K_nonneg x y)) (K.ν_pos y).le)

theorem massA_le_out (p : X→ℝ) (hp : Law p) (x : X) (y : Y) :
    K.massA p x y≤K.out p y :=
  Finset.single_le_sum (fun x _=>K.massA_nonneg p hp x y) (mem_univ x)

theorem no_bad_zero (p : X→ℝ) (hp : Law p) (x : X) (y : Y)
    (hb : K.massB p x y=0) : K.massA p x y=0 := by
  unfold massB at hb
  rcases mul_eq_zero.mp hb with hq|hk
  · exact le_antisymm (by rw [←hq]; exact K.massA_le_out p hp x y) (K.massA_nonneg p hp x y)
  · rcases div_eq_zero_iff.mp hk with hm|hn
    · rcases mul_eq_zero.mp hm with hμ|hK
      · exact ((K.μ_pos x).ne' hμ).elim
      · simp [massA,hK]
    · exact ((K.ν_pos y).ne' hn).elim

/-- Scalar closed relative entropy identity on the physically feasible
support, including the cases of zero channel entries or zero output mass. -/
theorem term_identity (p : X→ℝ) (hp : Law p) (x : X) (y : Y) :
    rel (K.massA p x y) (K.massB p x y)
      = K.K x y*rel (p x) (K.μ x) -
        p x*K.K x y*(Real.log (K.out p y)-Real.log (K.ν y)) := by
  by_cases hk : K.K x y=0
  · simp [massA,massB,rel,hk]
  by_cases hpx : p x=0
  · simp [massA,massB,rel,hpx]
  have hkpos := lt_of_le_of_ne (K.K_nonneg x y) (Ne.symm hk)
  have hppos := lt_of_le_of_ne (hp.1 x) (Ne.symm hpx)
  have hm : 0<K.μ x := K.μ_pos x
  have hn : 0<K.ν y := K.ν_pos y
  have hq : 0<K.out p y :=
    (mul_pos hppos hkpos).trans_le (K.massA_le_out p hp x y)
  unfold rel massA massB
  rw [Real.log_mul hpx hk,Real.log_mul hq.ne' (div_ne_zero (mul_ne_zero hm.ne' hk) hn.ne'),
    Real.log_div (mul_ne_zero hm.ne' hk) hn.ne',Real.log_mul hm.ne' hk]
  ring

/-- Exact equation (54), with zero entries harmless since rel 0 0 = 0. -/
theorem Sigma_perspective (p : X→ℝ) (hp : Law p) :
    K.Sigma p=∑ x,∑ y,rel (K.massA p x y) (K.massB p x y) := by
  simp_rw [K.term_identity p hp,Finset.sum_sub_distrib]
  unfold Sigma
  have h1 : ∑ x,∑ y,K.K x y*rel (p x) (K.μ x)=∑ x,rel (p x) (K.μ x) := by
    simp_rw [← Finset.sum_mul,K.row_sum,one_mul]
  have h2 : ∑ x,∑ y,p x*K.K x y*(Real.log (K.out p y)-Real.log (K.ν y))=
      ∑ y,rel (K.out p y) (K.ν y) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rfl
  rw [h1,h2]

/-- Relentr has the elementary supporting affine functions aθ-b exp(θ−1).
This holds at the closed feasible zero face as well. -/
theorem rel_support (a b θ : ℝ) (ha : 0≤a) (hb : 0≤b) (hzero : b=0→a=0) :
    a*θ-b*Real.exp (θ-1)≤rel a b := by
  by_cases hz : a=0
  · rw [hz]
    simp [rel]
    exact mul_nonneg hb (Real.exp_pos _).le
  have hapos:=lt_of_le_of_ne ha (Ne.symm hz)
  have hbpos : 0<b := lt_of_le_of_ne hb (fun he=>hz (hzero he.symm))
  have he := Real.add_one_le_exp (θ-1-(Real.log a-Real.log b))
  have hmul:=mul_le_mul_of_nonneg_left he ha
  have hexp : a*Real.exp (θ-1-(Real.log a-Real.log b))=b*Real.exp (θ-1) := by
    rw [Real.exp_sub,Real.exp_sub (Real.log a) (Real.log b),Real.exp_log hapos,Real.exp_log hbpos]
    field_simp [hapos.ne',hbpos.ne'] <;> ring
  rw [hexp] at hmul
  unfold rel
  nlinarith

theorem rel_support_exact (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    rel a b=a*(1+Real.log a-Real.log b)-b*Real.exp ((1+Real.log a-Real.log b)-1) := by
  have he : Real.exp ((1+Real.log a-Real.log b)-1)=a/b := by
    rw [show (1+Real.log a-Real.log b)-1=Real.log a-Real.log b by ring,
      Real.exp_sub,Real.exp_log ha,Real.exp_log hb]
  rw [he]
  unfold rel
  field_simp [hb.ne'] <;> ring

theorem rel_convex_closed (a b a' b' lam μ : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hz : b=0→a=0)
    (ha' : 0≤a') (hb' : 0≤b') (hz' : b'=0→a'=0)
    (hlam : 0≤lam) (hμ : 0≤μ) :
    rel (lam*a+μ*a') (lam*b+μ*b')≤lam*rel a b+μ*rel a' b' := by
  let A:=lam*a+μ*a'
  let B:=lam*b+μ*b'
  change rel A B≤_
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hAB (h : B=0) : A=0 := by
    have h1 : lam*b=0 := by dsimp [B] at h; nlinarith [mul_nonneg hlam hb,mul_nonneg hμ hb']
    have h2 : μ*b'=0 := by dsimp [B] at h; nlinarith [mul_nonneg hlam hb,mul_nonneg hμ hb']
    have ha1 : lam*a=0 := by
      rcases mul_eq_zero.mp h1 with hlam'|hb0
      · simp [hlam']
      · simp [hz hb0]
    have ha2 : μ*a'=0 := by
      rcases mul_eq_zero.mp h2 with hμ'|hb0
      · simp [hμ']
      · simp [hz' hb0]
    simp [A,ha1,ha2]
  by_cases hzero : A=0
  · have h1 : lam*a=0 := by dsimp [A] at hzero; nlinarith [mul_nonneg hlam ha,mul_nonneg hμ ha']
    have h2 : μ*a'=0 := by dsimp [A] at hzero; nlinarith [mul_nonneg hlam ha,mul_nonneg hμ ha']
    have h1' : lam*rel a b=0 := by
      rcases mul_eq_zero.mp h1 with hlam'|ha0 <;> simp [*,rel]
    have h2' : μ*rel a' b'=0 := by
      rcases mul_eq_zero.mp h2 with hμ'|ha0 <;> simp [*,rel]
    rw [hzero,h1',h2']; simp [rel]
  · have hApos : 0<A := lt_of_le_of_ne hA (Ne.symm hzero)
    have hBpos : 0<B := lt_of_le_of_ne hB (fun h=>hzero (hAB h.symm))
    let θ:=1+Real.log A-Real.log B
    have h1:=mul_le_mul_of_nonneg_left (rel_support a b θ ha hb hz) hlam
    have h2:=mul_le_mul_of_nonneg_left (rel_support a' b' θ ha' hb' hz') hμ
    rw [rel_support_exact A B hApos hBpos]
    change A*θ-B*Real.exp (θ-1)≤_
    dsimp [A,B]
    nlinarith

theorem rel_ge_diff (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hzero : b=0→a=0) :
    a-b≤rel a b := by
  simpa using rel_support a b 1 ha hb hzero

theorem Sigma_nonneg (p : X→ℝ) (hp : Law p) : 0≤K.Sigma p := by
  rw [K.Sigma_perspective p hp]
  have h1 : ∑ x,∑ y,K.massA p x y=1 := by
    unfold massA
    simp_rw [← Finset.mul_sum,K.row_sum,mul_one]
    exact hp.2
  have h2 : ∑ x,∑ y,K.massB p x y=1 := by
    unfold massB
    rw [Finset.sum_comm]
    have he (y:Y) : (∑ x,K.out p y*(K.μ x*K.K x y/K.ν y))=K.out p y := by
      rw [← Finset.mul_sum,← Finset.sum_div]
      change K.out p y*(K.ν y/K.ν y)=_
      rw [div_self (K.ν_pos y).ne',mul_one]
    simp_rw [he]
    exact K.out_sum p hp
  have hh : (∑ x,∑ y,(K.massA p x y-K.massB p x y))≤∑ x,∑ y,rel (K.massA p x y) (K.massB p x y) :=
    Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun y _=>
      rel_ge_diff _ _ (K.massA_nonneg p hp x y) (K.massB_nonneg p hp x y) (K.no_bad_zero p hp x y)
  simp_rw [Finset.sum_sub_distrib,h1,h2,sub_self] at hh
  exact hh

def mix (p q : X→ℝ) (lam μ : ℝ) : X→ℝ := fun x=>lam*p x+μ*q x

theorem mix_law (p q : X→ℝ) (hp : Law p) (hq : Law q) (lam μ : ℝ)
    (hlam : 0≤lam) (hμ : 0≤μ) (hs : lam+μ=1) : Law (mix p q lam μ) := by
  refine ⟨fun x=>add_nonneg (mul_nonneg hlam (hp.1 x)) (mul_nonneg hμ (hq.1 x)),?_⟩
  unfold mix
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hp.2,hq.2]
  simpa using hs

theorem out_mix (p q : X→ℝ) (lam μ : ℝ) (y : Y) :
    K.out (mix p q lam μ) y=lam*K.out p y+μ*K.out q y := by
  unfold mix out
  simp_rw [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]

theorem Sigma_mix_convex (p q : X→ℝ) (hp : Law p) (hq : Law q) (lam μ : ℝ)
    (hlam : 0≤lam) (hμ : 0≤μ) (hs : lam+μ=1) :
    K.Sigma (mix p q lam μ)≤lam*K.Sigma p+μ*K.Sigma q := by
  rw [K.Sigma_perspective _ (mix_law p q hp hq lam μ hlam hμ hs),
    K.Sigma_perspective p hp,K.Sigma_perspective q hq]
  have ha (x : X) (y : Y) : K.massA (mix p q lam μ) x y=lam*K.massA p x y+μ*K.massA q x y := by
    unfold massA mix; ring
  have hb (x : X) (y : Y) : K.massB (mix p q lam μ) x y=lam*K.massB p x y+μ*K.massB q x y := by
    unfold massB; rw [K.out_mix]; ring
  simp_rw [ha,hb]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y hy
  exact rel_convex_closed _ _ _ _ _ _
    (K.massA_nonneg p hp x y) (K.massB_nonneg p hp x y) (K.no_bad_zero p hp x y)
    (K.massA_nonneg q hq x y) (K.massB_nonneg q hq x y) (K.no_bad_zero q hq x y) hlam hμ

theorem Sigma_ref : K.Sigma K.μ=0 := by simp [Sigma,ν,rel]

theorem Delta_ref : K.Delta K.μ=0 := by simp [Delta,ν]

theorem Delta_mix_ref (p : X→ℝ) (s : ℝ) (hs : 0≤s) :
    K.Delta (mix K.μ p (1-s) s)=s*K.Delta p := by
  have hin (x : X) : mix K.μ p (1-s) s x-K.μ x=s*(p x-K.μ x) := by unfold mix; ring
  have hout (y : Y) : K.out (mix K.μ p (1-s) s) y-K.ν y=s*(K.out p y-K.ν y) := by
    rw [K.out_mix]; unfold ν; ring
  unfold Delta
  simp_rw [hin,hout,abs_mul,abs_of_nonneg hs,← Finset.mul_sum]
  ring

theorem Sigma_mix_ref (p : X→ℝ) (hp : Law p) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    K.Sigma (mix K.μ p (1-s) s)≤s*K.Sigma p := by
  have h := K.Sigma_mix_convex K.μ p K.μ_law hp (1-s) s
      (sub_nonneg.mpr hs.2) hs.1 (by ring)
  simpa [K.Sigma_ref] using h

theorem rel_density (z c : ℝ) (hc : 0<c) :
    rel z c=c*(z/c)*Real.log (z/c) := by
  by_cases hz : z=0
  · simp [hz,rel]
  · unfold rel
    rw [Real.log_div hz hc.ne']
    field_simp [hc.ne'] <;> ring

/-- Exact likelihood-ratio form in equation (49). -/
theorem Sigma_density (p : X→ℝ) :
    K.Sigma p=(∑ x,K.μ x*(p x/K.μ x)*Real.log (p x/K.μ x))-
      ∑ y,K.ν y*(K.out p y/K.ν y)*Real.log (K.out p y/K.ν y) := by
  unfold Sigma
  simp_rw [rel_density _ _ (K.μ_pos _),rel_density _ _ (K.ν_pos _)]


end FixedChannel
end TraceEntropy.Classical


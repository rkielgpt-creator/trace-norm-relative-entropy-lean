module
public import TraceNormV2ExplicitProofAux
public import ClassicalReset
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic
@[expose] public section

open scoped BigOperators
open Finset Set
open TraceEntropy.Binary TraceEntropy.Binary.Experiment
noncomputable section
namespace TraceEntropy.Classical
namespace FixedChannel

/-- Binary Pinsker in the closed positive-decrement half interval,
proved here from the actual entropy derivative and curvature. -/
theorem binary_pinsker (a t:ℝ) (ha:0<a) (ha':a<1) (ht:0≤t) (ht':a+t≤1) :
    2*t^2≤binaryKL a (a+t) := by
  let f:ℝ→ℝ:=fun x=>binaryKL a x-2*(x-a)^2
  let g:ℝ→ℝ:=fun x=>Real.log x-Real.log a-Real.log (1-x)+Real.log (1-a)-4*(x-a)
  have hder (x:ℝ) (hx:x∈Ioo (0:ℝ) 1) : HasDerivAt f (g x) x := by
    have h1:=ar_deriv 0 1 a x (by simpa using hx.1.ne')
    have h2:=ar_deriv 1 (-1) (1-a) x (by linarith [hx.2])
    have h3:=((hasDerivAt_id x).sub_const a).pow 2
    convert (h1.add h2).sub (h3.const_mul 2) using 1
    · ext y; simp [f,binaryKL,ar,neg_mul]; ring
    · simp [g,ar1,neg_mul]; ring
  have hgder (x:ℝ) (hx:x∈Ioo (0:ℝ) 1) :
      HasDerivAt g (1/x+1/(1-x)-4) x := by
    have h1:=Real.hasDerivAt_log hx.1.ne'
    have h2:HasDerivAt (fun z:ℝ=>1-z) (-1) x:=by
      convert (hasDerivAt_const x 1).sub (hasDerivAt_id x) using 1
      · rfl
      · ring
    have h30 : HasDerivAt Real.log ((1-x)⁻¹) (1-x) := Real.hasDerivAt_log (by linarith [hx.2])
    have h3:HasDerivAt (fun z:ℝ=>Real.log (1-z)) ((1-x)⁻¹*(-1)) x:=by
      convert h30.comp x h2 using 1
      rfl
    convert (((h1.sub_const _).sub h3).add_const _).sub (((hasDerivAt_id x).sub_const a).const_mul 4) using 1
    · rfl
    · ring
  have hmono : MonotoneOn g (Ioo (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · intro x hx; exact (hgder x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioo] at hx; exact (hgder x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hgder x hx).deriv]
      have hden : 0<x*(1-x):=mul_pos hx.1 (sub_pos.mpr hx.2)
      have he:1/x+1/(1-x)-4=(2*x-1)^2/(x*(1-x)):=by
        field_simp [hx.1.ne',show 1-x≠0 by linarith [hx.2]] <;> ring
      rw [he]
      positivity
  have hzero : g a=0:=by unfold g; ring
  have hfcont : Continuous f:=by
    unfold f binaryKL
    exact ((rel_continuous a).add ((rel_continuous (1-a)).comp (continuous_const.sub continuous_id))).sub
      ((continuous_id.sub continuous_const).pow 2 |>.const_mul 2)
  have hfmono : MonotoneOn f (Icc a 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a 1)
    · exact hfcont.continuousOn
    · intro x hx; rw [interior_Icc] at hx
      exact (hder x ⟨ha.trans hx.1,hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hder x ⟨ha.trans hx.1,hx.2⟩).deriv,← hzero]
      exact hmono ⟨ha,ha'⟩ ⟨ha.trans hx.1,hx.2⟩ hx.1.le
  have h := hfmono ⟨le_rfl,ha'.le⟩ ⟨by linarith,ht'⟩ (by linarith : a≤a+t)
  simp [f,binaryKL,rel] at h
  unfold binaryKL rel
  nlinarith

variable {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (K:FixedChannel X Y)

def refMass (A:Finset X):ℝ:=∑ x∈A,K.μ x

theorem refMass_pos (A:Finset X) (h:A.Nonempty):0<K.refMass A:=by
  unfold refMass
  exact Finset.sum_pos (fun x hx=>K.μ_pos x) h

theorem refMass_compl (A:Finset X):K.refMass Aᶜ=1-K.refMass A:=by
  unfold refMass
  linarith [Finset.sum_add_sum_compl A K.μ,K.μ_sum]

theorem decrement_feasible (A:Finset X) (p:X→ℝ) (hp:Law p) (hc:K.Chamber A p)
    (hd:0<K.Delta p) :
    0<K.refMass A ∧ K.refMass A<1 ∧ K.refMass A+K.Delta p/2≤1 := by
  have he:=K.E_sum A p hp hc
  have hA:A.Nonempty:=by
    by_contra hn
    have h0:A=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    rw [h0] at he
    have hE (y:Y):K.E ∅ p y=0:=by
      unfold E U inCell refCell
      have hV:0≤K.V ∅ p y:=by simpa [h0] using K.V_nonneg A p hc y
      simp [min_eq_left hV]
    simp [hE] at he
    linarith
  have href (B:Finset X) : ∑ y,K.refCell B y=K.refMass B:=by
    unfold refCell refMass
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,K.row_sum,mul_one]
  have hbound : ∑ y,K.E A p y≤∑ y,K.refCell Aᶜ y:=
    sum_le_sum fun y _=>(min_le_right _ _).trans (K.V_le_ref A p hp y)
  rw [he,href,K.refMass_compl] at hbound
  exact ⟨K.refMass_pos A hA,by linarith,by linarith⟩

/-- The one-output constant channel, which is exactly equivalent to the
state-space reset to μ for all entropy and trace-distance losses. -/
def reset : FixedChannel X Unit where
  K:=fun _ _=>1
  K_nonneg:=by intros; norm_num
  row_sum:=by intro x; simp
  μ:=K.μ
  μ_pos:=K.μ_pos
  μ_sum:=K.μ_sum
  output_support:=by intro y; simp [K.μ_sum]

theorem reset_out (p:X→ℝ) (hp:Law p) (y:Unit):K.reset.out p y=1:=by
  simp [out,reset,hp.2]
theorem reset_ν (y:Unit):K.reset.ν y=1:= K.reset_out K.μ K.μ_law y
theorem reset_delta (p:X→ℝ) (hp:Law p):K.reset.Delta p=∑ x,|p x-K.μ x|:=by
  unfold Delta
  simp [K.reset_out p hp,K.reset_ν,show K.reset.μ=K.μ from rfl]
theorem reset_sigma (p:X→ℝ) (hp:Law p):K.reset.Sigma p=∑ x,rel (p x) (K.μ x):=by
  unfold Sigma
  simp [K.reset_out p hp,K.reset_ν,show K.reset.μ=K.μ from rfl,rel]

/-- Literal two-level input with specified reference Hahn mass and lost
positive mass t. Its entropy is exactly the binary relative entropy. -/
def resetInput (A:Finset X) (t:ℝ) (i:X):ℝ:=
  if i∈A then K.μ i*(K.refMass A+t)/K.refMass A
  else K.μ i*(1-K.refMass A-t)/(1-K.refMass A)

theorem resetInput_mass (A:Finset X) (t:ℝ) (ha:0<K.refMass A) (ha':K.refMass A<1):
    ∑ i∈A,K.resetInput A t i=K.refMass A+t ∧
    ∑ i∈Aᶜ,K.resetInput A t i=1-K.refMass A-t := by
  have h1:∀ i∈A,K.resetInput A t i=K.μ i*((K.refMass A+t)/K.refMass A):=by
    intro i hi; simp [resetInput,hi,mul_div_assoc]
  have h2:∀ i∈Aᶜ,K.resetInput A t i=K.μ i*((1-K.refMass A-t)/(1-K.refMass A)):=by
    intro i hi; simp [resetInput,show i∉A by simpa using hi,mul_div_assoc]
  constructor
  · rw [Finset.sum_congr rfl h1,← Finset.sum_mul]
    change K.refMass A*((K.refMass A+t)/K.refMass A)=_
    field_simp [ha.ne']
  · rw [Finset.sum_congr rfl h2,← Finset.sum_mul]
    change K.refMass Aᶜ*((1-K.refMass A-t)/(1-K.refMass A))=_
    rw [K.refMass_compl]
    field_simp [show 1-K.refMass A≠0 by linarith]

theorem resetInput_law (A:Finset X) (t:ℝ) (ha:0<K.refMass A) (ha':K.refMass A<1)
    (ht:0≤t) (ht':K.refMass A+t≤1):Law (K.resetInput A t) := by
  refine ⟨?_,?_⟩
  · intro i; unfold resetInput
    split_ifs
    · exact div_nonneg (mul_nonneg (K.μ_pos i).le (by linarith)) ha.le
    · exact div_nonneg (mul_nonneg (K.μ_pos i).le (by linarith)) (by linarith)
  · rw [← Finset.sum_add_sum_compl A]
    rcases K.resetInput_mass A t ha ha' with ⟨h1,h2⟩
    rw [h1,h2]; ring

theorem resetInput_chamber (A:Finset X) (t:ℝ) (ha:0<K.refMass A) (ha':K.refMass A<1)
    (ht:0≤t) : K.reset.Chamber A (K.resetInput A t) := by
  constructor
  · intro i hi; change K.μ i≤_
    rw [resetInput,if_pos hi]
    apply (le_div_iff₀ ha).2
    nlinarith [mul_nonneg (K.μ_pos i).le ht]
  · intro i hi; change _≤K.μ i
    rw [resetInput,if_neg hi]
    apply (div_le_iff₀ (by linarith : 0<1-K.refMass A)).2
    nlinarith [mul_nonneg (K.μ_pos i).le ht]

theorem scaled_rel (μ r:ℝ) (hμ:0<μ) (hr:0≤r) : rel (μ*r) μ=μ*r*Real.log r := by
  by_cases hz:r=0
  · simp [hz,rel]
  unfold rel
  rw [Real.log_mul hμ.ne' hz]
  ring

/-- Exact equality for each feasible positive (a,t) represented by a
reference Hahn event. This proves the paper's sharpness witness. -/
theorem resetInput_exact (A:Finset X) (t:ℝ) (ha:0<K.refMass A) (ha':K.refMass A<1)
    (ht:0≤t) (ht':K.refMass A+t≤1) :
    Law (K.resetInput A t) ∧ K.reset.Delta (K.resetInput A t)=2*t ∧
    K.reset.Sigma (K.resetInput A t)=binaryKL (K.refMass A) (K.refMass A+t) := by
  let a:=K.refMass A
  have hp:=K.resetInput_law A t ha ha' ht ht'
  have hch:=K.resetInput_chamber A t ha ha' ht
  have hm:=K.resetInput_mass A t ha ha'
  refine ⟨hp,?_,?_⟩
  · rw [K.reset_delta _ hp]
    change (∑ x,|K.resetInput A t x-K.reset.μ x|)=2*t
    rw [K.reset.chamber_abs A _ hp hch]
    unfold massDiff
    rw [Finset.sum_sub_distrib,hm.1]
    change 2*(a+t-a)=_
    ring
  · rw [K.reset_sigma _ hp,← Finset.sum_add_sum_compl A]
    let r:ℝ:=(a+t)/a
    let s:ℝ:=(1-a-t)/(1-a)
    have hr:0≤r:=by dsimp [r,a]; positivity
    have hs:0≤s:=by dsimp [s,a]; apply div_nonneg <;> linarith
    have h1:∀ i∈A,rel (K.resetInput A t i) (K.μ i)=K.μ i*(r*Real.log r):=by
      intro i hi
      rw [resetInput,if_pos hi,mul_div_assoc,scaled_rel _ _ (K.μ_pos i) hr]
      ring
    have h2:∀ i∈Aᶜ,rel (K.resetInput A t i) (K.μ i)=K.μ i*(s*Real.log s):=by
      intro i hi
      rw [resetInput,if_neg (by simpa using hi),mul_div_assoc,scaled_rel _ _ (K.μ_pos i) hs]
      ring
    rw [Finset.sum_congr rfl h1,Finset.sum_congr rfl h2,← Finset.sum_mul,← Finset.sum_mul]
    change a*(r*Real.log r)+K.refMass Aᶜ*(s*Real.log s)=_
    rw [K.refMass_compl]
    change a*(r*Real.log r)+(1-a)*(s*Real.log s)=binaryKL a (a+t)
    unfold binaryKL
    rw [rel_density _ _ ha,rel_density _ _ (by linarith : 0<1-a)]
    have he:1-(a+t)=1-a-t:=by ring
    rw [he]
    dsimp [r,s,a]
    ring

theorem coefficient_values_bounded : BddAbove K.ratioValues := by
  refine ⟨1,?_⟩
  intro c hc
  rcases hc with hc|⟨p,hp,hS,rfl⟩
  · rw [hc]; norm_num
  · by_cases hz:K.Delta p=0
    · simp [actualRatio,hz]
    have hd:0<K.Delta p:=lt_of_le_of_ne (K.Delta_nonneg p) (Ne.symm hz)
    obtain ⟨A,hA⟩:=K.chamber_cover p
    obtain ⟨ha,ha',ht⟩:=K.decrement_feasible A p hp hA hd
    have hpins:=binary_pinsker (K.refMass A) (K.Delta p/2) ha ha' (by positivity) ht
    have hh:=hpins.trans (K.classical_reset_benchmark A p hp hA)
    unfold actualRatio
    apply (div_le_one (by positivity)).2
    nlinarith

/-- Fixed-reference classical reset extremality, actual supremum constants. -/
theorem reset_extremal : K.coefficient≤K.reset.coefficient := by
  unfold coefficient
  apply csSup_le ⟨0,mem_insert _ _⟩
  intro r hr
  have hzero : 0≤sSup K.reset.ratioValues:=le_csSup K.reset.coefficient_values_bounded (mem_insert _ _)
  rcases hr with hr|⟨p,hp,hS,rfl⟩
  · rwa [hr]
  · by_cases hz:K.Delta p=0
    · simpa [actualRatio,hz] using hzero
    have hd:0<K.Delta p:=lt_of_le_of_ne (K.Delta_nonneg p) (Ne.symm hz)
    obtain ⟨A,hA⟩:=K.chamber_cover p
    obtain ⟨ha,ha',ht⟩:=K.decrement_feasible A p hp hA hd
    let t:=K.Delta p/2
    have he:=K.resetInput_exact A t ha ha' (by dsimp [t]; positivity) ht
    have hden:0<K.reset.Sigma (K.resetInput A t):=by
      apply K.reset.Sigma_pos_of_Delta_pos _ he.1
      rw [he.2.1]; dsimp [t]; linarith
    have hmember:K.reset.actualRatio (K.resetInput A t)∈K.reset.ratioValues:=
      Or.inr ⟨_,he.1,hden,rfl⟩
    apply le_trans _ (le_csSup K.reset.coefficient_values_bounded hmember)
    unfold actualRatio
    rw [he.2.1,show 2*t=K.Delta p by dsimp [t]; ring]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    rw [he.2.2]
    exact mul_le_mul_of_nonneg_left (K.classical_reset_benchmark A p hp hA) (by norm_num)

/-- The zero-decrement equality is realized on every law by the actual
lossless identity channel. -/
def identity : FixedChannel X X where
  K:=fun x y=>if x=y then 1 else 0
  K_nonneg:=by intro x y; split_ifs <;> norm_num
  row_sum:=by intro x; simp
  μ:=K.μ
  μ_pos:=K.μ_pos
  μ_sum:=K.μ_sum
  output_support:=by
    intro y; rw [Finset.sum_eq_single y]
    · rw [if_pos rfl,mul_one]; exact K.μ_pos y
    · intro x hx hxy; rw [if_neg hxy,mul_zero]
    · exact fun hy=>False.elim (hy (Finset.mem_univ y))

theorem identity_out (p:X→ℝ) (y:X):K.identity.out p y=p y:=by
  simp [identity,out,mul_ite,eq_comm]
theorem identity_lossless (p:X→ℝ) : K.identity.Delta p=0 ∧ K.identity.Sigma p=0 := by
  simp [Delta,Sigma,ν,K.identity_out,show K.identity.μ=K.μ from rfl,rel]

end FixedChannel
end TraceEntropy.Classical


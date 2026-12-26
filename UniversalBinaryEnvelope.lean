module
public import TraceNormV2ExplicitProofAux
public import ClassicalResetSharp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic
@[expose] public section

open scoped BigOperators
open Finset Set
open TraceEntropy.Binary TraceEntropy.Binary.Experiment
open TraceEntropy.Classical.FixedChannel
noncomputable section
namespace TraceEntropy.Universal

/-- The binary objective appearing in the exact universal envelope (3).
t is half the L1 distance, and a is the reference mass of the positive
Hahn event. The faithful binary laws are sufficient even at the boundary
a+t=1. -/
def binaryDecrement (a t:ℝ):ℝ:=binaryKL a (a+t)
def binaryDomain (t:ℝ):Set ℝ:=Ioc 0 (1-t)
def binaryValues (t:ℝ):Set ℝ:=(fun a=>binaryDecrement a t) '' binaryDomain t
def L (V:ℝ):ℝ:=sInf (binaryValues (V/2))

theorem binary_nonneg (a t:ℝ) (ha:0<a) (ha':a<1) (ht:0≤t) (ht':a+t≤1):
    0≤binaryDecrement a t := by
  exact (by positivity : 0≤2*t^2).trans (binary_pinsker a t ha ha' ht ht')

theorem binary_mono (a:ℝ) (ha:0<a) (ha':a<1) :
    MonotoneOn (binaryDecrement a) (Icc 0 (1-a)) := by
  let g:ℝ→ℝ:=fun t=>Real.log (a+t)-Real.log a-Real.log (1-a-t)+Real.log (1-a)
  have hcont:Continuous (binaryDecrement a):=by
    unfold binaryDecrement binaryKL
    exact ((rel_continuous a).comp (continuous_const.add continuous_id)).add
      ((rel_continuous (1-a)).comp (continuous_const.sub (continuous_const.add continuous_id)))
  have hder (t:ℝ) (ht:t∈Ioo (0:ℝ) (1-a)) : HasDerivAt (binaryDecrement a) (g t) t := by
    have h1:=ar_deriv a 1 a t (by linarith [ht.1])
    have h2:=ar_deriv (1-a) (-1) (1-a) t (by linarith [ht.2])
    convert h1.add h2 using 1
    · ext z; simp [binaryDecrement,binaryKL,ar,neg_mul]; ring
    · simp [g,ar1,neg_mul]; ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1-a)) hcont.continuousOn
  · intro t ht; rw [interior_Icc] at ht
    exact (hder t ht).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    rw [(hder t ht).deriv]
    unfold g
    linarith [Real.log_le_log ha (show a≤a+t by linarith [ht.1]),
      Real.log_le_log (show 0<1-a-t by linarith [ht.2]) (show 1-a-t≤1-a by linarith [ht.1])]

theorem binary_small_mass_lower (a t:ℝ) (ha:0<a) (ha':a<1) (ht:0≤t)
    (ht':a+t≤1): -1-t*Real.log a≤binaryDecrement a t := by
  have hx : (a+t)-1≤(a+t)*Real.log (a+t) := by
    simpa [rel] using rel_ge_diff (a+t) 1 (by positivity) zero_le_one (by norm_num)
  have hy : (1-a-t)-1≤(1-a-t)*Real.log (1-a-t) := by
    simpa [rel] using rel_ge_diff (1-a-t) 1 (by linarith) zero_le_one (by norm_num)
  have hla : Real.log a≤0:=Real.log_nonpos ha.le ha'.le
  have hlb : Real.log (1-a)≤0:=Real.log_nonpos (by linarith) (by linarith)
  have hcharge : 0≤-a*Real.log a-(1-a-t)*Real.log (1-a):=by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hla,
      mul_nonpos_of_nonneg_of_nonpos (show 0≤1-a-t by linarith) hlb]
  unfold binaryDecrement binaryKL rel
  rw [show 1-(a+t)=1-a-t by ring]
  nlinarith

/-- The infimum is attained by a genuine faithful binary reference for
every positive distance V<2. Near a=0, the explicit logarithmic lower
bound excludes the open endpoint. -/
theorem binary_attainment (t:ℝ) (ht:0<t) (ht':t<1) :
    ∃ a∈binaryDomain t, ∀ b∈binaryDomain t,binaryDecrement a t≤binaryDecrement b t := by
  let a0:ℝ:=(1-t)/2
  have ha0 : a0∈binaryDomain t:=by constructor <;> dsimp [a0] <;> linarith
  let M:=binaryDecrement a0 t
  let ε:=min a0 (Real.exp (-(M+2)/t))
  have hε:0<ε:=lt_min ha0.1 (Real.exp_pos _)
  have hε0:ε≤a0:=min_le_left _ _
  have hcut:ε≤Real.exp (-(M+2)/t):=min_le_right _ _
  have hε1 : ε≤1-t:=hε0.trans ha0.2
  have hcont : ContinuousOn (fun a:ℝ=>binaryDecrement a t) (Icc ε (1-t)):=by
    intro a ha
    have ha1:0<a:=hε.trans_le ha.1
    have ha2:a<1:=by linarith [ha.2]
    unfold binaryDecrement binaryKL rel
    have h1 : ContinuousAt (fun a:ℝ=>Real.log a) a:=Real.continuousAt_log ha1.ne'
    have h2 : ContinuousAt (fun a:ℝ=>Real.log (1-a)) a:=
      (Real.continuousAt_log (by linarith : 1-a≠0)).comp (continuous_const.sub continuous_id).continuousAt
    have hc1 : ContinuousAt (fun a:ℝ=>(a+t)*Real.log (a+t)) a :=
      Real.continuous_mul_log.continuousAt.comp (continuous_id.add continuous_const).continuousAt
    have hc2 : ContinuousAt (fun a:ℝ=>(1-(a+t))*Real.log (1-(a+t))) a :=
      Real.continuous_mul_log.continuousAt.comp (continuous_const.sub (continuous_id.add continuous_const)).continuousAt
    have hpa : ContinuousAt (fun a:ℝ=>a+t) a := continuous_id.continuousAt.add continuous_const.continuousAt
    have hpac : ContinuousAt (fun a:ℝ=>1-(a+t)) a := continuous_const.continuousAt.sub hpa
    have hh := (hc1.sub (hpa.mul h1)).add (hc2.sub (hpac.mul h2))
    convert hh.continuousWithinAt using 1
    ext b; simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]; ring
  obtain ⟨a,ha,hmin⟩:=isCompact_Icc.exists_isMinOn
    (show (Icc ε (1-t)).Nonempty from ⟨a0,hε0,ha0.2⟩) hcont
  refine ⟨a,⟨hε.trans_le ha.1,ha.2⟩,?_⟩
  intro b hb
  by_cases hbε:ε≤b
  · exact hmin ⟨hbε,hb.2⟩
  · have hbcut:b≤Real.exp (-(M+2)/t):= (le_of_not_ge hbε).trans hcut
    have hb1:b<1:=by linarith [hb.2]
    have hl:=Real.log_le_log hb.1 hbcut
    rw [Real.log_exp] at hl
    have hM : M+1≤binaryDecrement b t := by
      have hlow:=binary_small_mass_lower b t hb.1 hb1 ht.le (by linarith [hb.2])
      have hcharge := mul_le_mul_of_nonneg_left hl ht.le
      have hid:t*(-(M+2)/t)=-(M+2):=by field_simp [ht.ne']
      rw [hid] at hcharge
      linarith
    exact (hmin ⟨hε0,ha0.2⟩).trans (by change M≤_; linarith)

theorem L_attained (V:ℝ) (hV:0<V) (hV':V<2):
    ∃ a∈binaryDomain (V/2),L V=binaryDecrement a (V/2) := by
  obtain ⟨a,ha,hmin⟩:=binary_attainment (V/2) (by positivity) (by linarith)
  refine ⟨a,ha,?_⟩
  unfold L binaryValues
  have hGLB:IsGLB ((fun b=>binaryDecrement b (V/2)) '' binaryDomain (V/2))
    (binaryDecrement a (V/2)):=by
      constructor
      · rintro r ⟨b,hb,rfl⟩; exact hmin b hb
      · intro l hl; exact hl ⟨a,ha,rfl⟩
  exact hGLB.csInf_eq ⟨_,⟨a,ha,rfl⟩⟩

/-- At zero distance all finite KL objectives vanish; a faithful a=1/2
realizes the value. No spurious top endpoint a=1 is used in the proof. -/
theorem L_zero : L 0=0 := by
  have hvals:binaryValues 0={0}:=by
    ext r
    constructor
    · rintro ⟨a,ha,rfl⟩
      simp [binaryDecrement,binaryKL,rel]
    · intro hr; have he:r=0:=by simpa using hr
      subst r
      exact ⟨1/2,by norm_num [binaryDomain],by simp [binaryDecrement,binaryKL,rel]⟩
  simp [L,hvals]

theorem L_pinsker (V:ℝ) (hV:0≤V) (hV':V<2):V^2/2≤L V:=by
  by_cases hz:V=0
  · simp [hz,L_zero]
  have hp:0<V:=lt_of_le_of_ne hV (Ne.symm hz)
  obtain ⟨a,ha,he⟩:=L_attained V hp hV'
  rw [he]
  have h:=binary_pinsker a (V/2) ha.1 (by linarith [ha.2]) (by positivity) (by linarith [ha.2])
  unfold binaryDecrement
  nlinarith

theorem L_mono (V W:ℝ) (hV:0≤V) (hVW:V≤W) (hW:W<2):L V≤L W := by
  by_cases hz:V=0
  · rw [hz,L_zero]; exact (by positivity : 0≤W^2/2).trans (L_pinsker W (hV.trans hVW) hW)
  have hVp:0<V:=lt_of_le_of_ne hV (Ne.symm hz)
  have hWp:0<W:=hVp.trans_le hVW
  obtain ⟨a,ha,he⟩:=L_attained W hWp hW
  have hVa:a∈binaryDomain (V/2):=⟨ha.1,by linarith [ha.2]⟩
  obtain ⟨b,hb,hbmin⟩:=binary_attainment (V/2) (by positivity) (by linarith)
  have hBdd:BddBelow (binaryValues (V/2)):=⟨_,by rintro _ ⟨c,hc,rfl⟩; exact hbmin c hc⟩
  calc
    L V≤binaryDecrement a (V/2):=csInf_le hBdd ⟨a,hVa,rfl⟩
    _≤binaryDecrement a (W/2):=binary_mono a ha.1 (by linarith [ha.2])
      ⟨by positivity,by linarith [ha.2]⟩ ⟨by positivity,by linarith [ha.2]⟩ (by linarith)
    _=L W:=he.symm

variable {X:Type*} [Fintype X] [DecidableEq X]

/-- Literal finite law and relative entropy, with no zero-reference positive
mass. Infinite-divergence pairs cannot decrease the envelope. -/
def law (p:X→ℝ):Prop:=(∀ i,0≤p i)∧∑ i,p i=1
def absDistance (p q:X→ℝ):ℝ:=∑ i,|p i-q i|
def kl (p q:X→ℝ):ℝ:=∑ i,rel (p i) (q i)
def positiveEvent (p q:X→ℝ):Finset X:=univ.filter fun i=>q i<p i

theorem event_distance (p q:X→ℝ) (hp:law p) (hq:law q) :
    absDistance p q=2*(∑ i∈positiveEvent p q,(p i-q i)) := by
  let A:=positiveEvent p q
  have h1:∀ i∈A,|p i-q i|=p i-q i:=by
    intro i hi; exact abs_of_nonneg (sub_nonneg.mpr (show q i<p i by simpa [A,positiveEvent] using hi).le)
  have h2:∀ i∈Aᶜ,|p i-q i|=-(p i-q i):=by
    intro i hi
    apply abs_of_nonpos
    exact sub_nonpos.mpr (le_of_not_gt (by simpa [A,positiveEvent] using hi))
  have hsum:=sum_add_sum_compl A (fun i=>p i-q i)
  have hz : (∑ i,(p i-q i))=0 := by rw [Finset.sum_sub_distrib,hp.2,hq.2,sub_self]
  rw [hz] at hsum
  unfold absDistance
  rw [← sum_add_sum_compl A,Finset.sum_congr rfl h1,Finset.sum_congr rfl h2,Finset.sum_neg_distrib]
  linarith

theorem finite_kl_nonneg (p q:X→ℝ) (hp:law p) (hq:law q) (hz:∀ i,q i=0→p i=0):
    0≤kl p q := by
  have h:=rel_logsum univ p q (fun i _=>hp.1 i) (fun i _=>hq.1 i) (fun i _=>hz i)
  simpa [kl,hp.2,hq.2,rel] using h

/-- Binary measurements suffice for (3), for every finite pair with finite
relative entropy. This is the actual deterministic positive Hahn event
coarse-graining, not a stated contraction hypothesis. -/
theorem finite_kl_envelope (p q:X→ℝ) (hp:law p) (hq:law q)
    (hz:∀ i,q i=0→p i=0) (hV:absDistance p q<2):
    L (absDistance p q)≤kl p q := by
  let V:=absDistance p q
  let A:=positiveEvent p q
  let a:=∑ i∈A,q i
  let x:=∑ i∈A,p i
  have hV0:0≤V:=sum_nonneg fun i _=>abs_nonneg _
  by_cases hVz:V=0
  · change L V≤kl p q
    rw [hVz,L_zero]
    exact finite_kl_nonneg p q hp hq hz
  have hVp:0<V:=lt_of_le_of_ne hV0 (Ne.symm hVz)
  have hx:x=a+V/2:=by
    have hh:=event_distance p q hp hq
    unfold x a V A
    rw [Finset.sum_sub_distrib] at hh
    linarith
  have ha0:0≤a:=sum_nonneg fun i _=>hq.1 i
  have hapos:0<a:=by
    by_contra h
    have ha:a=0:=le_antisymm (le_of_not_gt h) ha0
    have hq0:∀ i∈A,q i=0:=by
      intro i hi
      have hqle:q i≤a:=single_le_sum (fun j _=>hq.1 j) hi
      rw [ha] at hqle
      exact le_antisymm hqle (hq.1 i)
    have hx0:x=0:=sum_eq_zero fun i hi=>hz i (hq0 i hi)
    linarith
  have hx1:x≤1:=by
    have hh:=sum_add_sum_compl A p
    have hn:0≤∑ i∈Aᶜ,p i:=sum_nonneg fun i _=>hp.1 i
    change x+_=_ at hh
    rw [hp.2] at hh; linarith
  have ha:a∈binaryDomain (V/2):=⟨hapos,by linarith⟩
  have hqC:∑ i∈Aᶜ,q i=1-a:=by
    have hh:=sum_add_sum_compl A q
    change a+(∑ i∈Aᶜ,q i)=∑ i,q i at hh
    linarith [hh,hq.2]
  have hpC:∑ i∈Aᶜ,p i=1-x:=by
    have hh:=sum_add_sum_compl A p
    change x+(∑ i∈Aᶜ,p i)=∑ i,p i at hh
    linarith [hh,hp.2]
  have h1:=rel_logsum A p q (fun i _=>hp.1 i) (fun i _=>hq.1 i) (fun i _=>hz i)
  have h2:=rel_logsum Aᶜ p q (fun i _=>hp.1 i) (fun i _=>hq.1 i) (fun i _=>hz i)
  change rel x a≤_ at h1
  rw [hpC,hqC] at h2
  have hKL:binaryDecrement a (V/2)≤kl p q:=by
    have hh:=add_le_add h1 h2
    unfold kl binaryDecrement binaryKL
    rw [← hx,← sum_add_sum_compl A]
    exact hh
  obtain ⟨b,hb,hmin⟩:=binary_attainment (V/2) (by positivity) (by linarith)
  have hBdd:BddBelow (binaryValues (V/2)):=⟨_,by rintro _ ⟨c,hc,rfl⟩; exact hmin c hc⟩
  exact (show L V≤binaryDecrement a (V/2) from csInf_le hBdd ⟨a,ha,rfl⟩).trans hKL

end TraceEntropy.Universal


module
public import TraceNormV2ExplicitProofAux
public import ClassicalFrontier
@[expose] public section

open scoped BigOperators
open Finset Set Filter
open TraceEntropy.Binary

noncomputable section
namespace TraceEntropy.Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
namespace FixedChannel
variable (K : FixedChannel X Y)

theorem rel_eq_diff_iff (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hz : b=0→a=0) :
    rel a b=a-b ↔ a=b := by
  constructor
  · intro h
    by_cases hA : a=0
    · simp [hA,rel] at h; linarith
    have hapos : 0<a := lt_of_le_of_ne ha (Ne.symm hA)
    have hbpos : 0<b := lt_of_le_of_ne hb (fun h=>hA (hz h.symm))
    by_contra hne
    have hratio : b/a≠1 := by intro hh; exact hne (by field_simp [hA] at hh; linarith)
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hbpos hapos) hratio
    rw [Real.log_div hbpos.ne' hapos.ne'] at hlog
    have hh := mul_lt_mul_of_pos_left hlog hapos
    have he : a*(b/a-1)=b-a := by field_simp [hA] <;> ring
    rw [he] at hh
    unfold rel at h
    nlinarith
  · rintro rfl; simp [rel]

def recovery (y : Y) (x : X) : ℝ := K.μ x*K.K x y/K.ν y

theorem recovery_nonneg (y : Y) (x : X) : 0≤K.recovery y x :=
  div_nonneg (mul_nonneg (K.μ_pos x).le (K.K_nonneg x y)) (K.ν_pos y).le

theorem recovery_row_sum (y : Y) : ∑ x,K.recovery y x=1 := by
  unfold recovery
  rw [← Finset.sum_div]
  change K.ν y/K.ν y=1
  exact div_self (K.ν_pos y).ne'

theorem recovery_ref (x : X) : ∑ y,K.ν y*K.recovery y x=K.μ x := by
  have he (y : Y) : K.ν y*K.recovery y x=K.μ x*K.K x y := by
    unfold recovery
    field_simp [(K.ν_pos y).ne']
  simp_rw [he,← Finset.mul_sum,K.row_sum,mul_one]

theorem massB_sum (p : X→ℝ) (hp : Law p) : ∑ x,∑ y,K.massB p x y=1 := by
  unfold massB
  rw [Finset.sum_comm]
  have he : ∀ y, (∑ x,K.out p y*(K.μ x*K.K x y/K.ν y))=K.out p y := by
    intro y
    change (∑ x,K.out p y*K.recovery y x)=_
    rw [← Finset.mul_sum,K.recovery_row_sum,mul_one]
  simp_rw [he]
  exact K.out_sum p hp

theorem massA_sum (p : X→ℝ) (hp : Law p) : ∑ x,∑ y,K.massA p x y=1 := by
  unfold massA
  simp_rw [← Finset.mul_sum,K.row_sum,mul_one]
  exact hp.2

theorem Sigma_zero_recovery (p : X→ℝ) (hp : Law p) (hs : K.Sigma p=0) :
    ∀ x y,K.massA p x y=K.massB p x y := by
  let g : X→Y→ℝ := fun x y=>rel (K.massA p x y) (K.massB p x y)-
    (K.massA p x y-K.massB p x y)
  have hnn : ∀ x y,0≤g x y := fun x y=>sub_nonneg.mpr
    (rel_ge_diff _ _ (K.massA_nonneg p hp x y) (K.massB_nonneg p hp x y) (K.no_bad_zero p hp x y))
  have hsum : ∑ x,∑ y,g x y=0 := by
    unfold g
    simp_rw [Finset.sum_sub_distrib,← K.Sigma_perspective p hp,K.massA_sum p hp,K.massB_sum p hp,hs]
    ring
  intro x y
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x _=>Finset.sum_nonneg (fun y _=>hnn x y))).mp hsum x (mem_univ x)
  have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun y _=>hnn x y)).mp hx y (mem_univ y)
  exact (rel_eq_diff_iff _ _ (K.massA_nonneg p hp x y) (K.massB_nonneg p hp x y)
    (K.no_bad_zero p hp x y)).mp (sub_eq_zero.mp hy)

theorem Delta_zero_if_Sigma_zero (p : X→ℝ) (hp : Law p) (hs : K.Sigma p=0) :
    K.Delta p=0 := by
  have hrec (x : X) : p x=∑ y,K.out p y*K.recovery y x := by
    calc
      _ = ∑ y,p x*K.K x y := by rw [← Finset.mul_sum,K.row_sum,mul_one]
      _ = _ := Finset.sum_congr rfl fun y _=>K.Sigma_zero_recovery p hp hs x y
  have he (x : X) : p x-K.μ x=∑ y,(K.out p y-K.ν y)*K.recovery y x := by
    simp_rw [sub_mul,Finset.sum_sub_distrib,K.recovery_ref,←hrec]
  have hle : ∑ x,|p x-K.μ x|≤∑ y,|K.out p y-K.ν y| := by
    calc
      _ ≤ ∑ x,∑ y,|K.out p y-K.ν y| *K.recovery y x := by
        apply Finset.sum_le_sum
        intro x hx
        rw [he]
        calc
          _ ≤ ∑ y,|(K.out p y-K.ν y)*K.recovery y x| := Finset.abs_sum_le_sum_abs _ _
          _ = _ := by simp_rw [abs_mul,abs_of_nonneg (K.recovery_nonneg _ _)]
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum,K.recovery_row_sum,mul_one]
  exact le_antisymm (sub_nonpos.mpr hle) (K.Delta_nonneg p)

theorem Sigma_pos_of_Delta_pos (p : X→ℝ) (hp : Law p) (hd : 0<K.Delta p) : 0<K.Sigma p := by
  exact lt_of_le_of_ne (K.Sigma_nonneg p hp) (fun h=>hd.ne' (K.Delta_zero_if_Sigma_zero p hp h.symm))

/-- Closed exponential-cone epigraph for relentr, with the a=0 face explicit. -/
def RelentrCone (a b r : ℝ) : Prop :=
  0≤a ∧ 0≤b ∧ ((a=0∧0≤r)∨(0<a∧0<b∧a*Real.exp (-r/a)≤b))

theorem relentrCone_iff (a b r : ℝ) (ha : 0≤a) (hb : 0≤b) (hz : b=0→a=0) :
    RelentrCone a b r↔rel a b≤r := by
  unfold RelentrCone
  by_cases hA : a=0
  · simp [hA,rel,hb]
  have ha' := lt_of_le_of_ne ha (Ne.symm hA)
  have hb' := lt_of_le_of_ne hb (fun h=>hA (hz h.symm))
  simp only [ha,hb,true_and,hA,false_and,false_or,ha',hb']
  unfold rel
  have hprod : a*Real.exp (-r/a)≤b ↔ Real.exp (-r/a)≤b/a := by
    rw [le_div_iff₀ ha',mul_comm]
  rw [hprod,← Real.exp_log (div_pos hb' ha'),Real.exp_le_exp,Real.log_div hb'.ne' ha'.ne']
  constructor
  · intro h
    have hh := mul_le_mul_of_nonneg_left h ha
    field_simp [ha'.ne'] at hh
    nlinarith
  · intro h
    apply (div_le_iff₀ ha').2
    nlinarith

/-- Exact epigraph variables of the paper's per-chamber exponential-cone
program. Zero channel entries can be omitted because both masses vanish. -/
def ConeFeasible (A : Finset X) (t c : ℝ) (p : X→ℝ) (v : Y→ℝ) (r : X→Y→ℝ) : Prop :=
  Law p ∧ K.Chamber A p ∧
    (∀ y,K.out p y-K.ν y≤v y∧-(K.out p y-K.ν y)≤v y) ∧
    (∑ y,v y)/2-K.massDiff A p+t≤0 ∧
    (∀ x y,RelentrCone (K.massA p x y) (K.massB p x y) (r x y)) ∧ ∑ x,∑ y,r x y≤c

theorem cone_program_equivalence (A : Finset X) (t c : ℝ) (p : X→ℝ) :
    (∃ (v:Y→ℝ) (r:X→Y→ℝ),K.ConeFeasible A t c p v r) ↔
      K.ChamberFeasible A t p ∧ K.Sigma p≤c := by
  constructor
  · rintro ⟨v,r,hp,hc,hv,hm,hr,hs⟩
    have hv' : ∑ y,|K.out p y-K.ν y|≤∑ y,v y :=
      Finset.sum_le_sum fun y _=>abs_le.mpr ⟨by linarith [(hv y).2],(hv y).1⟩
    have hr' : ∀ x y,rel (K.massA p x y) (K.massB p x y)≤r x y := fun x y=>
      (relentrCone_iff _ _ _ (K.massA_nonneg p hp x y) (K.massB_nonneg p hp x y) (K.no_bad_zero p hp x y)).mp (hr x y)
    refine ⟨⟨hp,hc,by linarith⟩,?_⟩
    rw [K.Sigma_perspective p hp]
    exact (Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun y _=>hr' x y).trans hs
  · rintro ⟨⟨hp,hc,hm⟩,hs⟩
    let v : Y→ℝ := fun y=>|K.out p y-K.ν y|
    let r : X→Y→ℝ := fun x y=>rel (K.massA p x y) (K.massB p x y)
    refine ⟨v,r,hp,hc,?_,hm,?_,?_⟩
    · intro y; exact ⟨le_abs_self _,neg_le_abs _⟩
    · intro x y
      exact (relentrCone_iff _ _ _ (K.massA_nonneg p hp x y)
        (K.massB_nonneg p hp x y) (K.no_bad_zero p hp x y)).mpr le_rfl
    · rw [K.Sigma_perspective p hp] at hs
      exact hs

def tmax (A : Finset X) : ℝ :=
  sSup ((fun p:X→ℝ=>K.Delta p/2) '' {p:X→ℝ|Law p∧K.Chamber A p})

theorem chamber_tmax (A : Finset X) :
    ∃ p:X→ℝ,Law p∧K.Chamber A p∧K.Delta p/2=K.tmax A ∧
      ∀ q : X→ℝ,Law q→K.Chamber A q→K.Delta q/2≤K.tmax A := by
  let S : Set (X→ℝ):={p|Law p∧K.Chamber A p}
  have hm : K.Chamber A K.μ := ⟨fun _ _=>le_rfl,fun _ _=>le_rfl⟩
  have hS : S.Nonempty := ⟨K.μ,K.μ_law,hm⟩
  have hc : IsCompact S := law_compact.inter_right (K.chamber_closed A)
  have hcont : Continuous (fun p:X→ℝ=>K.Delta p/2) := K.Delta_continuous.div_const 2
  obtain ⟨p,hp,hmax⟩ := hc.exists_isMaxOn hS hcont.continuousOn
  have he : K.tmax A=K.Delta p/2 := by
    unfold tmax
    have hLub : IsLUB ((fun p:X→ℝ=>K.Delta p/2) '' S) (K.Delta p/2) := by
      refine ⟨?_,?_⟩
      · rintro x ⟨q,hq,rfl⟩; exact hmax hq
      · intro u hu; exact hu (mem_image_of_mem _ hp)
    exact hLub.csSup_eq ⟨_,mem_image_of_mem _ hp⟩
  refine ⟨p,hp.1,hp.2,he.symm,?_⟩
  intro q hq hA
  rw [he]
  exact hmax ⟨hq,hA⟩

theorem chamber_feasible_range (A : Finset X) (t : ℝ) :
    (∃ p:X→ℝ,K.ChamberFeasible A t p)↔t≤K.tmax A := by
  obtain ⟨p,hp,hA,ht,hmax⟩:=K.chamber_tmax A
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨hq',hc,he⟩:=(K.ChamberFeasible_iff A t q).mp hq
    linarith [hmax q hq' hc]
  · intro h
    exact ⟨p,(K.ChamberFeasible_iff A t p).mpr ⟨hp,hA,by linarith [ht]⟩⟩

/-- Every positive feasible t has an attained, positive chamber optimum
on the actual equality set, not merely the inequality relaxation. -/
theorem positive_chamber_min (A : Finset X) (t : ℝ) (ht : 0<t) (hf : t≤K.tmax A) :
    ∃ p:X→ℝ,Law p∧K.Chamber A p∧K.Delta p=2*t∧0<K.Sigma p∧
      K.FA A t=(K.Sigma p:EReal) ∧
      (∀ r:X→ℝ,K.ChamberFeasible A t r→K.Sigma p≤K.Sigma r) := by
  have hS : ({p:X→ℝ|K.ChamberFeasible A t p}:Set (X→ℝ)).Nonempty :=
    (K.chamber_feasible_range A t).mpr hf
  obtain ⟨q,hq,hmin⟩ := (K.feasible_compact A t).exists_isMinOn hS K.Sigma_continuous.continuousOn
  obtain ⟨hql,hqc,hqd⟩ := (K.ChamberFeasible_iff A t q).mp hq
  obtain ⟨p,hp,hpc,hpd,hps⟩ := K.scale_to_equality A (2*t) (by positivity) q hql hqc hqd
  have hpf : K.ChamberFeasible A t p := (K.ChamberFeasible_iff A t p).mpr ⟨hp,hpc,hpd.ge⟩
  have he : K.Sigma p=K.Sigma q := le_antisymm hps (hmin hpf)
  refine ⟨p,hp,hpc,hpd,K.Sigma_pos_of_Delta_pos p hp (by rw [hpd]; positivity),?_,?_⟩
  swap
  · intro r hr; rw [he]; exact hmin hr
  unfold FA
  rw [if_pos hS,he]
  congr 1
  have hGLB : IsGLB (K.Sigma '' {p:X→ℝ|K.ChamberFeasible A t p}) (K.Sigma q) := by
    refine ⟨?_,?_⟩
    · rintro x ⟨r,hr,rfl⟩; exact hmin hr
    · intro u hu; exact hu (mem_image_of_mem _ hq)
  exact hGLB.csInf_eq (hS.image K.Sigma)

/-- The fixed-channel coefficient and the chamber scores are exactly cofinal.
The inserted zero handles the lossless/degenerate case as in equation (55). -/
def actualRatio (p : X→ℝ) : ℝ := K.Delta p^2/(2*K.Sigma p)
def ratioValues : Set ℝ :=
  insert 0 {r | ∃ p:X→ℝ,Law p ∧ 0<K.Sigma p ∧ r=K.actualRatio p}
def chamberScores : Set ℝ :=
  insert 0 {r | ∃ (A:Finset X) (t:ℝ),0<t∧t≤K.tmax A∧r=2*t^2/(K.FA A t).toReal}
def coefficient : ℝ := sSup K.ratioValues

theorem coefficient_chamber_formula : K.coefficient=sSup K.chamberScores := by
  unfold coefficient
  apply csSup_eq_csSup_of_forall_exists_le
  · intro r hr
    rcases hr with hr|hr
    · exact ⟨0,mem_insert _ _,by simpa using le_of_eq hr⟩
    · obtain ⟨p,hp,hS,rfl⟩ := hr
      by_cases hD : K.Delta p=0
      · exact ⟨0,mem_insert _ _,by simp [actualRatio,hD]⟩
      have hDpos : 0<K.Delta p := lt_of_le_of_ne (K.Delta_nonneg p) (Ne.symm hD)
      let t := K.Delta p/2
      have ht : 0<t := by dsimp [t]; positivity
      obtain ⟨A,hA⟩:=K.chamber_cover p
      have hpf : K.ChamberFeasible A t p := (K.ChamberFeasible_iff A t p).mpr
        ⟨hp,hA,by dsimp [t]; linarith⟩
      have htf : t≤K.tmax A := (K.chamber_feasible_range A t).mp ⟨p,hpf⟩
      obtain ⟨q,hql,hqc,hqd,hqs,hF,hmin⟩ := K.positive_chamber_min A t ht htf
      refine ⟨2*t^2/(K.FA A t).toReal,Or.inr ⟨A,t,ht,htf,rfl⟩,?_⟩
      rw [hF,EReal.toReal_coe]
      have he : K.actualRatio p=2*t^2/K.Sigma p := by unfold actualRatio; dsimp [t]; ring
      rw [he]
      exact div_le_div_of_nonneg_left (by positivity) hqs (hmin p hpf)
  · intro r hr
    rcases hr with hr|hr
    · exact ⟨0,mem_insert _ _,by simpa using le_of_eq hr⟩
    · obtain ⟨A,t,ht,hf,rfl⟩:=hr
      obtain ⟨p,hp,hpc,hpd,hps,hF,hmin⟩:=K.positive_chamber_min A t ht hf
      refine ⟨K.actualRatio p,Or.inr ⟨p,hp,hps,rfl⟩,?_⟩
      rw [hF,EReal.toReal_coe,actualRatio,hpd]
      apply le_of_eq
      field_simp [hps.ne'] <;> ring

theorem coefficient_zero_if_no_positive_chamber (h : ∀ A:Finset X,K.tmax A≤0) :
    K.coefficient=0 := by
  rw [K.coefficient_chamber_formula]
  have he : K.chamberScores={0} := by
    ext r
    constructor
    · intro hr
      rcases hr with he|⟨A,t,ht,hf,he⟩
      · exact he
      · exact (not_lt_of_ge ((hf.trans (h A))) ht).elim
    · exact fun hr=>Or.inl hr
  rw [he,csSup_singleton]


end FixedChannel
end TraceEntropy.Classical


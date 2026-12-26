module
public import TraceNormV2ExplicitProofAux
public import PottsFrontier
@[expose] public section

open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary

noncomputable section
namespace TraceEntropy.Potts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M : Mixture ι)

def g1 (a t : ℝ) : ℝ := (Real.log (a+t)-Real.log a)-
  (Real.log (1-a-t)-Real.log (1-a))

theorem g_deriv (a t : ℝ) (ha : a∈Ioo (0:ℝ) 1) (ht : t∈Experiment.domain a) :
    HasDerivAt (g a) (g1 a t) t := by
  have hpos : 0<a+t := by linarith [ht.1]
  have hneg : a+t<1 := by linarith [ht.2]
  have hl : HasDerivAt (fun t:ℝ=>a+t) 1 t := by
    simpa using (hasDerivAt_id t).const_add a
  have hh := (reset.G_deriv a (a+t) hpos hneg).comp t hl
  have he : (fun x=>reset.G a (a+x))=g a := funext (reset_G a)
  change HasDerivAt (fun x => reset.G a (a+x)) (reset.G1 a (a+t)*1) t at hh
  rw [he] at hh
  have harg : 1 + -(a+t)=1-a-t := by ring
  have harg' : 1-(a+t)=1-a-t := by ring
  have hg : reset.G1 a (a+t)*1=g1 a t := by
    simp [Experiment.G1,ar1,Experiment.δ,reset,g1,harg,harg'] <;> ring
  rw [hg] at hh
  exact hh

def H (a t : ℝ) : ℝ := g a (-t)-g a t

theorem H_cont (a : ℝ) : Continuous (H a) := by
  have hg : Continuous (g a) := by
    have h : g a=fun x=>reset.G a (a+x) := funext fun x=>(reset_G a x).symm
    rw [h]
    exact (reset.G_cont a).comp (by fun_prop)
  exact (hg.comp continuous_neg).sub hg

theorem H_deriv (a t : ℝ) (ha : a∈Ioo (0:ℝ) (1/2)) (ht : t∈Ioo 0 a) :
    HasDerivAt (H a)
      (Real.log ((1-a)^2-t^2)-Real.log ((1-a)^2)-
      (Real.log (a^2-t^2)-Real.log (a^2))) t := by
  have ha' : a∈Ioo (0:ℝ) 1 := ⟨ha.1,by linarith [ha.2]⟩
  have h1 : t∈Experiment.domain a := ⟨by linarith [ht.1,ha.1],by linarith [ht.2,ha.2]⟩
  have h2 : -t∈Experiment.domain a := ⟨by linarith [ht.2],by linarith [ht.1,ha.2]⟩
  have hh := ((g_deriv a (-t) ha' h2).comp t (hasDerivAt_id t).neg).sub (g_deriv a t ha' h1)
  change HasDerivAt (H a) (g1 a (-t)*(-1)-g1 a t) t at hh
  convert hh using 1
  have hp : 0<a-t := by linarith [ht.2]
  have hp' : 0<a+t := by linarith [ha.1,ht.1]
  have hq : 0<1-a-t := by linarith [ha.2,ht.2]
  have hq' : 0<1-a+t := by linarith [ha.2,ht.1]
  rw [show (1-a)^2-t^2=(1-a-t)*(1-a+t) by ring,
    show a^2-t^2=(a-t)*(a+t) by ring,
    Real.log_mul hq.ne' hq'.ne',Real.log_mul hp.ne' hp'.ne',
    pow_two,pow_two,Real.log_mul (sub_pos.mpr ha'.2).ne' (sub_pos.mpr ha'.2).ne',
    Real.log_mul ha.1.ne' ha.1.ne']
  unfold g1
  ring_nf

theorem H_strictMono (a : ℝ) (ha : a∈Ioo (0:ℝ) (1/2)) :
    StrictMonoOn (H a) (Icc (0:ℝ) a) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 a) (H_cont a).continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(H_deriv a t ha ht).deriv]
  have hp : 0<a := ha.1
  have hq : 0<1-a := by linarith [ha.2]
  have hp2 : 0<a^2-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0<a+t by linarith [ht.1])]
  have hq2 : 0<(1-a)^2-t^2 := by nlinarith [mul_pos (show 0<1-a-t by linarith [ht.2,ha.2]) (show 0<1-a+t by linarith [ht.1,ha.2])]
  rw [← Real.log_div hq2.ne' (sq_pos_of_pos hq).ne',
      ← Real.log_div hp2.ne' (sq_pos_of_pos hp).ne']
  apply sub_pos.mpr
  apply Real.log_lt_log (div_pos hp2 (sq_pos_of_pos hp))
  apply (div_lt_div_iff₀ (sq_pos_of_pos hp) (sq_pos_of_pos hq)).2
  nlinarith [mul_pos (sq_pos_of_pos ht.1) (show 0<(1-a)^2-a^2 by nlinarith [ha.2])]

theorem complement_symmetry (a t : ℝ) : g (1-a) t=g a (-t) := by
  unfold g Experiment.binaryKL
  rw [show 1-(1-a)=a by ring,show 1-(1-a+t)=a+(-t) by ring,
      show 1-a+t=1-(a+(-t)) by ring]
  ring

theorem complement_domination (a t : ℝ) (ha : a∈Ioo (0:ℝ) (1/2)) (ht : t∈Icc (0:ℝ) a) :
    M.G a t≤M.G (1-a) t := by
  have hh := (H_strictMono a ha).monotoneOn
  have hδ : ∀ j, H a (M.ρ j*t)≤H a t := by
    intro j
    have h0 : 0≤M.ρ j*t := mul_nonneg (M.ρ_nonneg j) ht.1
    have hl : M.ρ j*t≤t := mul_le_of_le_one_left ht.1 (M.ρ_le j)
    exact hh ⟨h0,hl.trans ht.2⟩ ht hl
  have hs : ∑ j,M.w j*H a (M.ρ j*t) ≤ H a t := by
    calc
      _ ≤ ∑ j,M.w j*H a t := Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hδ j) (M.w_pos j).le
      _ = _ := by rw [← Finset.sum_mul,M.w_sum,one_mul]
  unfold H at hs
  simp_rw [mul_sub,Finset.sum_sub_distrib] at hs
  unfold G
  simp_rw [complement_symmetry]
  linarith

theorem complement_strict (a t : ℝ) (ha : a∈Ioo (0:ℝ) (1/2)) (ht : t∈Ioc (0:ℝ) a) :
    M.G a t<M.G (1-a) t := by
  obtain ⟨k,hk⟩ := M.nonident
  have hm := H_strictMono a ha
  have hmem : ∀ j, M.ρ j*t∈Icc (0:ℝ) a := by
    intro j
    exact ⟨mul_nonneg (M.ρ_nonneg j) ht.1.le,(mul_le_of_le_one_left ht.1.le (M.ρ_le j)).trans ht.2⟩
  have hδ : ∀ j, H a (M.ρ j*t)≤H a t := fun j=>
    hm.monotoneOn (hmem j) ⟨ht.1.le,ht.2⟩ (mul_le_of_le_one_left ht.1.le (M.ρ_le j))
  have hs : ∑ j,M.w j*H a (M.ρ j*t) < H a t := by
    calc
      _ < ∑ j,M.w j*H a t := by
        apply Finset.sum_lt_sum
        · intro j hj; exact mul_le_mul_of_nonneg_left (hδ j) (M.w_pos j).le
        · exact ⟨k,mem_univ _,mul_lt_mul_of_pos_left
            (hm (hmem k) ⟨ht.1.le,ht.2⟩ (mul_lt_of_lt_one_left ht.1 hk)) (M.w_pos k)⟩
      _ = _ := by rw [← Finset.sum_mul,M.w_sum,one_mul]
  unfold H at hs
  simp_rw [mul_sub,Finset.sum_sub_distrib] at hs
  unfold G
  simp_rw [complement_symmetry]
  linarith

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

def probLaw (p : α→ℝ) : Prop := (∀ i, 0≤p i) ∧ ∑ i,p i=1
def hahn (p : α→ℝ) : Finset α := univ.filter fun i=>uniform α<p i
def fraction (A : Finset α) : ℝ := cardR A*uniform α
def mass (A : Finset α) (p : α→ℝ) : ℝ := ∑ i∈A,p i
def chamberLaw (A : Finset α) (t : ℝ) (i : α) : ℝ :=
  if i∈A then uniform α+t/cardR A else uniform α-t/cardR Aᶜ

theorem uniform_pos : 0<uniform α := by unfold uniform; positivity

theorem frac_compl (A : Finset α) : fraction Aᶜ=1-fraction A := by
  have hq : (Fintype.card α:ℝ)≠0 := by positivity
  have hcard : (Aᶜ.card:ℝ)+(A.card:ℝ)=Fintype.card α := by
    exact_mod_cast (Finset.card_compl_add_card A)
  unfold fraction cardR uniform
  field_simp [hq]
  linarith

theorem frac_mem (A : Finset α) (hA : A.Nonempty) (hc : Aᶜ.Nonempty) :
    fraction A∈Ioo (0:ℝ) 1 := by
  have hcard : 0<cardR A := by unfold cardR; exact_mod_cast hA.card_pos
  have hcard' : 0<cardR Aᶜ := by unfold cardR; exact_mod_cast hc.card_pos
  have hu := uniform_pos (α:=α)
  constructor
  · exact mul_pos hcard hu
  · have hh : 0<fraction Aᶜ := mul_pos hcard' hu
    rw [frac_compl] at hh
    linarith

theorem mass_compl (A : Finset α) (p : α→ℝ) (hp : probLaw p) :
    mass Aᶜ p=1-mass A p := by
  have hs := Finset.sum_add_sum_compl A p
  unfold mass
  rw [hp.2] at hs
  linarith

theorem chamberLaw_mass (A : Finset α) (hA : A.Nonempty) (hc : Aᶜ.Nonempty) (t : ℝ) :
    mass A (chamberLaw A t)=fraction A+t ∧ mass Aᶜ (chamberLaw A t)=fraction Aᶜ-t := by
  have hn : cardR A≠0 := by unfold cardR; exact_mod_cast hA.card_ne_zero
  have hn' : cardR Aᶜ≠0 := by unfold cardR; exact_mod_cast hc.card_ne_zero
  unfold mass chamberLaw fraction
  constructor
  · have he : ∀ i∈A, (if i∈A then uniform α+t/cardR A else uniform α-t/cardR Aᶜ)
        =uniform α+t/cardR A := by intro i hi; rw [if_pos hi]
    rw [Finset.sum_congr rfl he]
    simp only [Finset.sum_const,nsmul_eq_mul]
    change cardR A*(uniform α+t/cardR A)=cardR A*uniform α+t
    field_simp [hn] <;> ring
  · have he : ∀ i∈Aᶜ, (if i∈A then uniform α+t/cardR A else uniform α-t/cardR Aᶜ)
        =uniform α-t/cardR Aᶜ := by intro i hi; simp [show i∉A from by simpa using hi]
    rw [Finset.sum_congr rfl he]
    simp [Finset.sum_sub_distrib,cardR]
    field_simp [cardR,hn'] <;> ring

theorem chamberLaw_prob (A : Finset α) (hA : A.Nonempty) (hc : Aᶜ.Nonempty) (t : ℝ)
    (ht : t∈Icc (0:ℝ) (1-fraction A)) : probLaw (chamberLaw A t) := by
  have hn : 0<cardR A := by unfold cardR; exact_mod_cast hA.card_pos
  have hn' : 0<cardR Aᶜ := by unfold cardR; exact_mod_cast hc.card_pos
  have he := frac_compl A
  refine ⟨?_,?_⟩
  · intro i
    unfold chamberLaw
    split
    · exact add_nonneg (uniform_pos (α:=α)).le (div_nonneg ht.1 hn.le)
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ hn').2
      have ht' : t≤1-cardR A*uniform α := ht.2
      unfold fraction at he
      linarith [ht',show uniform α*cardR Aᶜ=cardR Aᶜ*uniform α by ring]
  · have hsplit := Finset.sum_add_sum_compl A (chamberLaw A t)
    change mass A (chamberLaw A t)+mass Aᶜ (chamberLaw A t)=_ at hsplit
    obtain ⟨h1,h2⟩:=chamberLaw_mass A hA hc t
    linarith

theorem twoLevel_density (A : Finset α) (hA : A.Nonempty) (hc : Aᶜ.Nonempty)
    (p : α→ℝ) (hp : probLaw p) (t : ℝ) (ht : mass A p=fraction A+t) :
    twoLevel A (fun i=>p i/uniform α)=fun i=>chamberLaw A t i/uniform α := by
  have hu := uniform_pos (α:=α)
  have ha : 0<cardR A := by unfold cardR; exact_mod_cast hA.card_pos
  have hb : 0<cardR Aᶜ := by unfold cardR; exact_mod_cast hc.card_pos
  have hp' := mass_compl A p hp
  have hf := frac_compl A
  funext i
  unfold twoLevel chamberLaw mean
  by_cases hi : i∈A
  · rw [if_pos hi,if_pos hi,← Finset.sum_div]
    change (mass A p/uniform α)/cardR A=_
    rw [ht,fraction]
    field_simp [hu.ne',ha.ne'] <;> ring
  · rw [if_neg hi,if_neg hi,← Finset.sum_div]
    change (mass Aᶜ p/uniform α)/cardR Aᶜ=_
    rw [hp',ht,show 1-(fraction A+t)=fraction Aᶜ-t by linarith [hf],fraction]
    field_simp [hu.ne',hb.ne'] <;> ring

theorem chamber_entropy_min (A : Finset α) (hA : A.Nonempty) (hc : Aᶜ.Nonempty)
    (p : α→ℝ) (hp : probLaw p) (t : ℝ) (ht : mass A p=fraction A+t) :
    M.entropy (chamberLaw A t)≤M.entropy p ∧
    (M.entropy (chamberLaw A t)=M.entropy p ↔ p=chamberLaw A t) := by
  have hu := uniform_pos (α:=α)
  have hh := M.chamber_unique A hA hc (fun i=>p i/uniform α) (fun i=>div_nonneg (hp.1 i) hu.le)
  rw [twoLevel_density A hA hc p hp t ht] at hh
  rw [M.entropy_formula,M.entropy_formula]
  refine ⟨mul_le_mul_of_nonneg_left hh.1 hu.le,?_⟩
  constructor
  · intro he
    have he' := mul_left_cancel₀ hu.ne' he
    have he'' := hh.2.mp he'
    funext i
    have hi := congrFun he'' i
    exact (div_left_inj' hu.ne').mp hi
  · intro h; rw [←h]

theorem chamber_entropy_value (A : Finset α) (hA : A.Nonempty) (hc : Aᶜ.Nonempty) (t : ℝ) :
    M.entropy (chamberLaw A t)=M.G (fraction A) t := by
  have ha := frac_mem A hA hc
  have hu := uniform_pos (α:=α)
  have hn : cardR A≠0 := by unfold cardR; exact_mod_cast hA.card_ne_zero
  have hn' : cardR Aᶜ≠0 := by unfold cardR; exact_mod_cast hc.card_ne_zero
  have hf := frac_compl A
  rw [M.entropy_formula]
  unfold totalΦ
  rw [← Finset.sum_add_sum_compl A]
  have he1 : ∀ i∈A, chamberLaw A t i/uniform α=(fraction A+t)/fraction A := by
    intro i hi
    simp [chamberLaw,hi,fraction]
    field_simp [hu.ne',hn] <;> ring
  have he2 : ∀ i∈Aᶜ, chamberLaw A t i/uniform α=(1-fraction A-t)/(1-fraction A) := by
    intro i hi
    rw [← hf,chamberLaw,if_neg (show i∉A from by simpa using hi)]
    unfold fraction
    field_simp [hu.ne',hn'] <;> ring
  rw [Finset.sum_congr rfl (fun i hi=>congrArg M.φ (he1 i hi)),
      Finset.sum_congr rfl (fun i hi=>congrArg M.φ (he2 i hi))]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_add]
  rw [← M.branch_xlog (fraction A) t ha.1 ha.2]
  unfold fraction cardR at hf ⊢
  rw [← hf]
  ring

end Mixture
end TraceEntropy.Potts


module
public import TraceNormV2ExplicitProofAux
public import PottsCoefficient
@[expose] public section

open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary

noncomputable section
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M : Mixture ι)
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

theorem zero_decrement_uniform (p : α→ℝ) (h : M.decrement p=0) :
    ∀ i,p i=uniform α := by
  rw [M.decrement_formula] at h
  have hs := (mul_eq_zero.mp h).resolve_left M.β_pos.ne'
  intro i
  have he : |p i-uniform α|≤∑ i,|p i-uniform α| :=
    Finset.single_le_sum (f:=fun j:α=>|p j-uniform α|) (fun j hj=>abs_nonneg _) (mem_univ i)
  rw [hs] at he
  have hz : |p i-uniform α|=0 := le_antisymm he (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

theorem normalized_mass_eq_of_ratio (p : α→ℝ) (hp : M.admissible p)
    (a z t : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hz : z∈Ico (0:ℝ) (1-a))
    (ht : 0<t) (hd : M.decrement p=2*M.β*t)
    (hr : M.actualRatio p=2*M.β^2/M.Q a z) :
    M.entropy p=t^2*M.Q a z := by
  have hq := M.Q_pos a z ha ⟨by linarith [ha.1,hz.1],hz.2.le⟩
  unfold actualRatio at hr
  rw [hd] at hr
  have he := (div_eq_div_iff (mul_ne_zero (by norm_num) hp.2.ne') hq.ne').mp hr
  have hh : 4*M.β^2*(t^2*M.Q a z-M.entropy p)=0 := by
    linear_combination he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 M.β_pos.ne')))).symm

theorem central_optimizer_classification (hn : 2≤Fintype.card α) (z : ℝ)
    (hz : z∈Ico (0:ℝ) (1-central α))
    (hmin : ∀ t∈Icc (0:ℝ) (1-central α),M.Q (central α) z≤M.Q (central α) t∧
      (M.Q (central α) z=M.Q (central α) t↔t=z))
    (p : α→ℝ) (hp : M.admissible p)
    (hr : M.actualRatio p=2*M.β^2/M.Q (central α) z) :
    0<z∧∃ A:Finset α,A.card=Fintype.card α/2∧p=chamberLaw A z := by
  have hnu := M.admissible_nonuniform p hp
  let A := hahn p
  let t := mass A p-fraction A
  have hA : A.Nonempty := hahn_nonempty p hp.1 hnu
  have hAc : Aᶜ.Nonempty := hahn_compl_nonempty p hp.1
  have ha := frac_mem A hA hAc
  have ht : 0<t := hahn_mass_pos p hp.1 hnu
  have ht' : t≤1-fraction A := by dsimp [t]; linarith [mass_le_one A p hp.1]
  have hcenter := central_mem (α:=α) hn
  have hc : central α∈Ioo (0:ℝ) 1 := ⟨hcenter.1,by linarith [hcenter.2]⟩
  have hdec : M.decrement p=2*M.β*t := by rw [M.decrement_formula,abs_mass_hahn p hp.1]; dsimp [A,t]; ring
  have hent := M.normalized_mass_eq_of_ratio p hp _ _ _ hc hz ht hdec hr
  have hmass : mass A p=fraction A+t := by dsimp [t]; ring
  have hcmin := M.chamber_entropy_min A hA hAc p hp.1 t hmass
  have hval := M.chamber_entropy_value A hA hAc t
  have hlow : M.G (fraction A) t≤M.entropy p := by rw [←hval]; exact hcmin.1
  have hal : fraction A≤1/2 := by
    by_contra hn'
    have hh : fraction Aᶜ∈Ioo (0:ℝ) (1/2) := by
      rw [frac_compl]; exact ⟨by linarith [ha.2],by linarith [lt_of_not_ge hn']⟩
    have htd : t∈Ioc (0:ℝ) (fraction Aᶜ) := ⟨ht,by rw [frac_compl]; exact ht'⟩
    have hs := M.complement_strict (fraction Aᶜ) t hh htd
    rw [frac_compl, show 1-(1-fraction A)=fraction A by ring] at hs
    have hel : eligible Aᶜ t := ⟨hAc,by simpa using hA,hh.2.le,by rw [frac_compl]; linarith [lt_of_not_ge hn',ht']⟩
    have hlc := eligible_le_central Aᶜ t hel
    have hh' := frac_mem Aᶜ hAc (by simpa using hA)
    have hb := (M.Q_global_branch_bound (central α) z (fraction Aᶜ) t hc hcenter.2 hz hmin
      hh' hlc ⟨ht.le,hel.2.2.2⟩).1
    rw [M.G_eq_Q _ _ ht.ne',M.G_eq_Q _ _ ht.ne'] at hs
    rw [M.G_eq_Q _ _ ht.ne',hent] at hlow
    have hmul := mul_le_mul_of_nonneg_left hb (sq_nonneg t)
    rw [frac_compl] at hmul
    linarith
  have hel : eligible A t := ⟨hA,hAc,hal,ht'⟩
  have hle := eligible_le_central A t hel
  have hQ := M.Q_global_branch_bound (central α) z (fraction A) t hc hcenter.2 hz hmin
    ha hle ⟨ht.le,ht'⟩
  rw [M.G_eq_Q _ _ ht.ne',hent] at hlow
  have hQ' : M.Q (fraction A) t≤M.Q (central α) z := by
    exact le_of_mul_le_mul_left hlow (sq_pos_of_pos ht)
  have heq := le_antisymm hQ.1 hQ'
  obtain ⟨hf,hte⟩ := hQ.2.mp heq
  have hcard : A.card=Fintype.card α/2 := by
    unfold fraction cardR uniform central at hf
    have hq : (Fintype.card α:ℝ)≠0 := by positivity
    have hh : (A.card:ℝ)=((Fintype.card α/2:ℕ):ℝ) := by field_simp [hq] at hf; exact hf
    exact_mod_cast hh
  have hvaleq : M.entropy (chamberLaw A t)=M.entropy p := by
    rw [hval,M.G_eq_Q _ _ ht.ne',hent,←heq]
  have hpeq := hcmin.2.mp hvaleq
  exact ⟨by rwa [←hte],A,hcard,by rwa [←hte]⟩

theorem even_nonattainment (hn : 2≤Fintype.card α) (he : Even (Fintype.card α))
    (p : α→ℝ) (hp : M.admissible p) : M.actualRatio p≠M.coefficient α := by
  obtain ⟨z,hz,hcoef,hzero,hmin⟩:=M.central_coefficient (α:=α) hn
  have hz0 := hzero.mpr (central_even (α:=α) hn he)
  intro hr
  rw [hcoef] at hr
  have hh := (M.central_optimizer_classification hn z hz hmin p hp hr).1
  rw [hz0] at hh
  exact (lt_irrefl 0) hh

theorem odd_complete_optimizer (hn : 2≤Fintype.card α) (ho : Odd (Fintype.card α)) :
    ∃ z∈Ioo (0:ℝ) (1-central α),
      z*(deriv (M.G (central α)) z)=2*M.G (central α) z ∧
      M.coefficient α=2*M.β^2/M.Q (central α) z ∧
      (∀ p:α→ℝ, M.admissible p→
        (M.actualRatio p=M.coefficient α↔
          ∃ A:Finset α,A.card=Fintype.card α/2 ∧ p=chamberLaw A z)) := by
  have hcenter := central_mem (α:=α) hn
  have ha : central α∈Ioo (0:ℝ) 1 := ⟨hcenter.1,by linarith [hcenter.2]⟩
  obtain ⟨z,hz,hroot,hmin,hzero⟩ := M.branch_optimum (central α) ha hcenter.2
  have hlt := (central_odd (α:=α) hn ho).1
  have hnz : z≠0 := fun h=>ne_of_lt hlt (hzero.mp h)
  have hz0 : 0<z := lt_of_le_of_ne hz.1 (Ne.symm hnz)
  have hzd : z∈Experiment.domain (central α) := ⟨by linarith [hcenter.1,hz0],hz.2⟩
  let K := M.experiment (central α) ha
  have hstat := K.optimizer_stationary (central α) z ha hzd hroot hnz
  have hd : HasDerivAt (M.G (central α)) (K.G1 (central α) (central α+z)) z := by
    have hd1 : HasDerivAt (fun x=>central α+x) 1 z := by simpa using (hasDerivAt_id z).const_add (central α)
    have hh := (K.G_deriv (central α) (central α+z) (by linarith [hcenter.1,hz0]) (by linarith [hz.2])).comp z hd1
    have he : (fun x=> K.G (central α) (central α+x))=M.G (central α) := funext (M.G_flag _ ha)
    change HasDerivAt (fun x=>K.G (central α) (central α+x)) (K.G1 (central α) (central α+z)*1) z at hh
    rw [he] at hh
    simpa only [mul_one] using hh
  have hcoef : M.coefficient α=2*M.β^2/M.Q (central α) z := by
    have hLUB := M.central_ratio_isLUB (α:=α) hn z hz hmin
    obtain ⟨A,hcard,hA,hAc,hf⟩ := central_exists (α:=α) hn
    have ht : z∈Ioc (0:ℝ) (1-fraction A) := ⟨hz0,by rw [hf]; exact hz.2.le⟩
    have hp : M.admissible (chamberLaw A z) :=
      ⟨chamberLaw_prob A hA hAc z ⟨hz0.le,ht.2⟩,M.branch_positive_entropy A hA hAc z ht⟩
    exact hLUB.csSup_eq ⟨_,⟨_,hp,rfl⟩⟩
  refine ⟨z,⟨hz0,hz.2⟩,?_,hcoef,?_⟩
  · rw [hd.deriv,← M.G_flag (central α) ha z]; exact hstat
  · intro p hp
    rw [hcoef]
    constructor
    · intro hr; exact (M.central_optimizer_classification hn z hz hmin p hp hr).2
    · rintro ⟨A,hcard,rfl⟩
      have hA : A.Nonempty := Finset.card_pos.mp (by omega)
      have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
      have hf : fraction A=central α := by simp [fraction,cardR,uniform,central,hcard,div_eq_mul_inv]
      rw [M.branch_ratio A hA hAc z ⟨hz0,by rw [hf]; exact hz.2.le⟩,hf]

end Mixture
end TraceEntropy.Potts


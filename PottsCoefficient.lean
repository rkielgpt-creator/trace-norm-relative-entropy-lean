module
public import TraceNormV2ExplicitProofAux
public import PottsSelection
@[expose] public section

open scoped BigOperators Interval Topology
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary

noncomputable section
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M : Mixture ι)
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

def central (α : Type*) [Fintype α] : ℝ := ((Fintype.card α/2:ℕ):ℝ)/(Fintype.card α:ℝ)

theorem central_exists (hn : 2≤Fintype.card α) :
    ∃ A:Finset α,A.card=Fintype.card α/2 ∧ A.Nonempty ∧ Aᶜ.Nonempty ∧ fraction A=central α := by
  obtain ⟨A,hsub,hcard⟩ := Finset.exists_subset_card_eq (s:=(univ:Finset α))
    (n:=Fintype.card α/2) (by simp; omega)
  have hpos : 0<A.card := by omega
  have hcmp : 0<Aᶜ.card := by rw [Finset.card_compl]; omega
  refine ⟨A,hcard,Finset.card_pos.mp hpos,Finset.card_pos.mp hcmp,?_⟩
  simp [fraction,cardR,uniform,central,hcard,div_eq_mul_inv]

theorem central_mem (hn : 2≤Fintype.card α) : central α∈Ioc (0:ℝ) (1/2) := by
  have hq : 0<(Fintype.card α:ℝ) := by positivity
  have h1 : 0<Fintype.card α/2 := by omega
  have h2 : (Fintype.card α/2)*2≤Fintype.card α := by omega
  unfold central
  refine ⟨div_pos (by exact_mod_cast h1) hq,?_⟩
  apply (div_le_iff₀ hq).2
  have hh : ((Fintype.card α/2:ℕ):ℝ)*2≤Fintype.card α := by exact_mod_cast h2
  linarith

theorem eligible_le_central (A : Finset α) (t : ℝ) (hA : eligible A t) :
    fraction A≤central α := by
  have hc := (eligible_card A t hA).2.1
  unfold fraction cardR uniform central
  rw [one_div,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem Q_pos (a t : ℝ) (ha : a∈Ioo (0:ℝ) 1) (ht : t∈Icc (-a) (1-a)) :
    0<M.Q a t := by
  rw [M.Q_eq_Rclosed a ha]
  have hh := (M.experiment a ha).Rclosed_lower a t ha ht
  rw [M.ω_eq_β a ha] at hh
  linarith [M.β_pos]

theorem G_eq_Q (a t : ℝ) (ht : t≠0) : M.G a t=t^2*M.Q a t := by
  rw [Q,if_neg ht]
  field_simp [ht] <;> ring

theorem Q_global_branch_bound (a₀ z a t : ℝ)
    (ha₀ : a₀∈Ioo (0:ℝ) 1) (ha₀' : a₀≤1/2)
    (hz : z∈Ico (0:ℝ) (1-a₀))
    (hmin : ∀ s∈Icc (0:ℝ) (1-a₀),M.Q a₀ z≤M.Q a₀ s ∧ (M.Q a₀ z=M.Q a₀ s ↔ s=z))
    (ha : a∈Ioo (0:ℝ) 1) (hord : a≤a₀) (ht : t∈Icc (0:ℝ) (1-a)) :
    M.Q a₀ z≤M.Q a t ∧ (M.Q a₀ z=M.Q a t ↔ a=a₀∧t=z) := by
  rcases lt_or_eq_of_le hord with hl|he
  · obtain ⟨x,hx,hroot,hxmin,hzero⟩ := M.branch_optimum a ha (hord.trans ha₀')
    let κ := (1/2-a₀)/(1/2-a)
    have hc := M.central_comparison a a₀ x ha.1 hl ha₀' hx
    have hκ0 : 0≤κ := by dsimp [κ]; exact div_nonneg (by linarith [ha₀']) (by linarith [ha₀'])
    have hκ1 : κ<1 := by dsimp [κ]; exact (div_lt_one (by linarith)).mpr (by linarith)
    have hrel : a₀-1/2=κ*(a-1/2) := by
      have hd : 1/2-a≠0 := by linarith
      have hk : κ*(1/2-a)=1/2-a₀ := div_mul_cancel₀ _ hd
      linarith
    have hxt : κ*x∈Icc (0:ℝ) (1-a₀) := by
      constructor
      · exact mul_nonneg hκ0 hx.1
      · have hh := mul_le_mul_of_nonneg_left hx.2.le hκ0
        have he' : κ*(1-a)=κ/2-(a₀-1/2) := by linarith [hrel]
        linarith
    have hlt : M.Q a₀ z<M.Q a t :=
      ((hmin (κ*x) hxt).1.trans_lt hc).trans_le (hxmin t ht).1
    exact ⟨hlt.le,by simp [ne_of_lt hl,ne_of_lt hlt]⟩
  · subst a
    exact ⟨(hmin t ht).1,by simp [(hmin t ht).2]⟩

def actualRatio (p : α→ℝ) : ℝ := (M.decrement p)^2/(2*M.entropy p)
def admissible (p : α→ℝ) : Prop := probLaw p ∧ 0<M.entropy p
def coefficient (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] : ℝ :=
  sSup {v:ℝ | ∃ p:α→ℝ, M.admissible p ∧ v=M.actualRatio p}

theorem entropy_uniform (p : α→ℝ) (hp : ∀ i,p i=uniform α) : M.entropy p=0 := by
  unfold entropy pottsOutput
  have he : ∀ j, M.ρ j*uniform α+(1-M.ρ j)*uniform α=uniform α := by intro j; ring
  simp [hp,he,rel]

theorem admissible_nonuniform (p : α→ℝ) (hp : M.admissible p) : ∃ i,p i≠uniform α := by
  by_contra h
  push_neg at h
  have hpos := hp.2
  rw [M.entropy_uniform p h] at hpos
  exact (lt_irrefl 0) hpos

theorem branch_positive_entropy (A : Finset α) (hA : A.Nonempty) (hc : Aᶜ.Nonempty)
    (t : ℝ) (ht : t∈Ioc (0:ℝ) (1-fraction A)) :
    0<M.entropy (chamberLaw A t) := by
  have ha := frac_mem A hA hc
  have ht' : t∈Icc (-fraction A) (1-fraction A) := ⟨by linarith [ha.1,ht.1],ht.2⟩
  rw [M.chamber_entropy_value A hA hc t,M.G_eq_Q _ _ ht.1.ne']
  exact mul_pos (sq_pos_of_pos ht.1) (M.Q_pos _ _ ha ht')

theorem branch_ratio (A : Finset α) (hA : A.Nonempty) (hc : Aᶜ.Nonempty)
    (t : ℝ) (ht : t∈Ioc (0:ℝ) (1-fraction A)) :
    M.actualRatio (chamberLaw A t)=2*M.β^2/M.Q (fraction A) t := by
  have ha := frac_mem A hA hc
  have hq := M.Q_pos (fraction A) t ha ⟨by linarith [ha.1,ht.1],ht.2⟩
  unfold actualRatio
  rw [M.chamber_decrement A hA hc t ht,M.chamber_entropy_value A hA hc t,
      M.G_eq_Q _ _ ht.1.ne']
  field_simp [ht.1.ne',hq.ne'] <;> ring

theorem central_ratio_isLUB (hn : 2≤Fintype.card α) (z : ℝ)
    (hz : z∈Ico (0:ℝ) (1-central α))
    (hmin : ∀ t∈Icc (0:ℝ) (1-central α),M.Q (central α) z≤M.Q (central α) t ∧
      (M.Q (central α) z=M.Q (central α) t↔t=z)) :
    IsLUB {v:ℝ | ∃ p:α→ℝ,M.admissible p∧v=M.actualRatio p}
      (2*M.β^2/M.Q (central α) z) := by
  have ha : central α∈Ioo (0:ℝ) 1 := ⟨(central_mem hn).1,by linarith [(central_mem hn).2]⟩
  have hq := M.Q_pos (central α) z ha ⟨by linarith [ha.1,hz.1],hz.2.le⟩
  refine ⟨?_,?_⟩
  · intro v hv
    obtain ⟨p,hp,rfl⟩ := hv
    have hnu := M.admissible_nonuniform p hp
    let A := hahn p
    let t := mass A p-fraction A
    have ht : 0<t := hahn_mass_pos p hp.1 hnu
    have hdec : M.decrement p=2*M.β*t := by
      rw [M.decrement_formula,abs_mass_hahn p hp.1]; dsimp [A,t]; ring
    obtain ⟨B,hB,hG⟩ := M.choose_eligible p hp.1 hnu
    have hb := frac_mem B hB.1 hB.2.1
    have hos := eligible_le_central B t hB
    have hQ := (M.Q_global_branch_bound (central α) z (fraction B) t ha (central_mem hn).2
      hz hmin hb hos ⟨ht.le,hB.2.2.2⟩).1
    rw [M.G_eq_Q _ _ ht.ne'] at hG
    have hh : t^2*M.Q (central α) z≤M.entropy p :=
      (mul_le_mul_of_nonneg_left hQ (sq_nonneg t)).trans hG
    unfold actualRatio
    rw [hdec]
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hp.2) hq).2
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤4*M.β^2 by positivity)]
  · intro u hu
    obtain ⟨A,hAc,hA,hC,hfrac⟩ := central_exists (α:=α) hn
    by_cases hz0 : z=0
    · by_contra h
      have hl : u<2*M.β^2/M.Q (central α) z := lt_of_not_ge h
      let f : ℝ→ℝ:=fun t=>2*M.β^2/M.Q (central α) t
      have hc : ContinuousAt f z := continuousAt_const.div (M.Q_cont _ ha).continuousAt hq.ne'
      have he : ∀ᶠ t in 𝓝 z,u<f t := hc.tendsto.eventually (lt_mem_nhds hl)
      rw [hz0] at he
      obtain ⟨ε,hε,hball⟩:=Metric.eventually_nhds_iff_ball.mp he
      let t:=min (ε/2) ((1-central α)/2)
      have ht : 0<t := by dsimp [t]; exact lt_min (half_pos hε) (half_pos (sub_pos.mpr ha.2))
      have ht' : t≤1-central α := by dsimp [t]; linarith [min_le_right (ε/2) ((1-central α)/2)]
      have hsm : t<ε := by dsimp [t]; linarith [min_le_left (ε/2) ((1-central α)/2)]
      have htb : t∈Metric.ball (0:ℝ) ε := by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using hsm
      have htA : t∈Ioc (0:ℝ) (1-fraction A) := ⟨ht,by rw [hfrac]; exact ht'⟩
      have hp : M.admissible (chamberLaw A t) :=
        ⟨chamberLaw_prob A hA hC t ⟨ht.le,htA.2⟩,M.branch_positive_entropy A hA hC t htA⟩
      have hu' := hu (show M.actualRatio (chamberLaw A t) ∈
        {v:ℝ | ∃ p:α→ℝ,M.admissible p∧v=M.actualRatio p} from ⟨_,hp,rfl⟩)
      rw [M.branch_ratio A hA hC t htA,hfrac] at hu'
      exact not_lt_of_ge hu' (hball t htb)
    · have hzpos := lt_of_le_of_ne hz.1 (Ne.symm hz0)
      have hzA : z∈Ioc (0:ℝ) (1-fraction A) := ⟨hzpos,by rw [hfrac]; exact hz.2.le⟩
      have hp : M.admissible (chamberLaw A z) :=
        ⟨chamberLaw_prob A hA hC z ⟨hz.1,hzA.2⟩,M.branch_positive_entropy A hA hC z hzA⟩
      have hh := hu (show M.actualRatio (chamberLaw A z) ∈
        {v:ℝ | ∃ p:α→ℝ,M.admissible p∧v=M.actualRatio p} from ⟨_,hp,rfl⟩)
      rwa [M.branch_ratio A hA hC z hzA,hfrac] at hh

theorem central_coefficient (hn : 2≤Fintype.card α) :
    ∃ z∈Ico (0:ℝ) (1-central α),
      M.coefficient α=2*M.β^2/M.Q (central α) z ∧
      (z=0↔central α=1/2) ∧
      (∀ t∈Icc (0:ℝ) (1-central α),M.Q (central α) z≤M.Q (central α) t∧
        (M.Q (central α) z=M.Q (central α) t↔t=z)) := by
  have h := central_mem (α:=α) hn
  have ha : central α∈Ioo (0:ℝ) 1 := ⟨h.1,by linarith [h.2]⟩
  obtain ⟨z,hz,hroot,hmin,hzero⟩ := M.branch_optimum (central α) ha h.2
  refine ⟨z,hz,?_,hzero,hmin⟩
  have hLUB := M.central_ratio_isLUB (α:=α) hn z hz hmin
  obtain ⟨A,hcard,hA,hAc,hfr⟩:=central_exists (α:=α) hn
  let t := (1-central α)/2
  have ht : t∈Ioc (0:ℝ) (1-fraction A) := ⟨by dsimp [t]; exact half_pos (sub_pos.mpr ha.2),by rw [hfr]; dsimp [t]; linarith [ha.2]⟩
  have hp : M.admissible (chamberLaw A t) :=
    ⟨chamberLaw_prob A hA hAc t ⟨ht.1.le,ht.2⟩,M.branch_positive_entropy A hA hAc t ht⟩
  unfold coefficient
  exact hLUB.csSup_eq ⟨_,⟨_,hp,rfl⟩⟩

theorem central_even (hn : 2≤Fintype.card α) (he : Even (Fintype.card α)) :
    central α=1/2 := by
  obtain ⟨k,hk⟩:=he
  have hq : (Fintype.card α:ℝ)≠0 := by positivity
  have h : (Fintype.card α/2:ℕ)*2=Fintype.card α := by omega
  have hreal : ((Fintype.card α/2:ℕ):ℝ)*2=Fintype.card α := by exact_mod_cast h
  unfold central
  field_simp [hq]
  linarith

theorem even_coefficient (hn : 2≤Fintype.card α) (he : Even (Fintype.card α)) :
    M.coefficient α=M.β^2/(1-M.moment 2) := by
  obtain ⟨z,hz,hcoef,hzero,hmin⟩ := M.central_coefficient (α:=α) hn
  have hc := central_even (α:=α) hn he
  have hh : Experiment.h (1/2)=4 := by norm_num [Experiment.h]
  rw [hcoef,hzero.mpr hc,hc,Q,if_pos rfl,hh]
  have hp := (sub_pos.mpr (M.moment_lt_one 2 (by decide))).ne'
  field_simp [hp] <;> ring

theorem central_odd (hn : 2≤Fintype.card α) (ho : Odd (Fintype.card α)) :
    central α<1/2 ∧ 4*central α*(1-central α)=1-1/(Fintype.card α:ℝ)^2 := by
  obtain ⟨k,hk⟩:=ho
  have hq : 0<(Fintype.card α:ℝ) := by positivity
  have h : (Fintype.card α/2:ℕ)*2+1=Fintype.card α := by omega
  have hreal : ((Fintype.card α/2:ℕ):ℝ)*2+1=Fintype.card α := by exact_mod_cast h
  unfold central
  constructor
  · exact (div_lt_iff₀ hq).2 (by linarith)
  · field_simp [hq.ne'] <;> nlinarith [sq_nonneg (((Fintype.card α/2:ℕ):ℝ)*2+1)]

theorem odd_coefficient_bounds (hn : 2≤Fintype.card α) (ho : Odd (Fintype.card α)) :
    M.β^2/(1-M.moment 2)*(1-1/(Fintype.card α:ℝ)^2)<M.coefficient α ∧
      M.coefficient α≤M.β^2/(1-M.moment 2) := by
  have ha := central_mem (α:=α) hn
  have ha' : central α∈Ioo (0:ℝ) 1 := ⟨ha.1,by linarith [ha.2]⟩
  obtain ⟨hodd,he⟩:=central_odd (α:=α) hn ho
  obtain ⟨z,hz,hcoef,hzero,hmin⟩:=M.central_coefficient (α:=α) hn
  have hz0 : z≠0 := fun hz'=>ne_of_lt hodd (hzero.mp hz')
  have hq0 := M.Q_pos (central α) 0 ha' ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hq := M.Q_pos (central α) z ha' ⟨by linarith [ha.1,hz.1],hz.2.le⟩
  have hpos := sub_pos.mpr (M.moment_lt_one 2 (by decide))
  have hlt : M.Q (central α) z<M.Q (central α) 0 := by
    have hm := hmin 0 ⟨le_rfl,by linarith [ha.2]⟩
    exact lt_of_le_of_ne hm.1 (fun he=>hz0 ((hm.2.mp he).symm))
  have htan : 2*M.β^2/M.Q (central α) 0=M.β^2/(1-M.moment 2)*(1-1/(Fintype.card α:ℝ)^2) := by
    have hH : Experiment.h (central α)=1/(central α*(1-central α)) := by
      rw [h_eq _ ha']
      congr 1
      ring
    rw [Q,if_pos rfl,hH,← he]
    field_simp [hpos.ne',ha.1.ne',(sub_pos.mpr ha'.2).ne'] <;> ring
  have hb : 2*(1-M.moment 2)≤M.Q (central α) z :=
    M.moment_lower _ _ ha' ⟨by linarith [ha.1,hz.1],hz.2⟩
  refine ⟨?_,?_⟩
  · rw [←htan,hcoef]
    exact div_lt_div_of_pos_left (mul_pos (by norm_num) (sq_pos_of_pos M.β_pos)) hq hlt
  · rw [hcoef]
    have hh := div_le_div_of_nonneg_left (show 0≤2*M.β^2 by positivity) (mul_pos (by norm_num : (0:ℝ)<2) hpos) hb
    have heq : 2*M.β^2/(2*(1-M.moment 2))=M.β^2/(1-M.moment 2) := by field_simp [hpos.ne']
    rwa [heq] at hh

end Mixture
end TraceEntropy.Potts


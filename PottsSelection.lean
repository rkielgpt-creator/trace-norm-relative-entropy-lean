module
public import TraceNormV2ExplicitProofAux
public import PottsFinite
@[expose] public section

open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary

noncomputable section
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M : Mixture ι)
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

theorem sum_uniform : ∑ _i : α,uniform α=1 := by
  unfold uniform
  simp [nsmul_eq_mul, show (Fintype.card α:ℝ)≠0 by positivity]

theorem mass_le_one (A : Finset α) (p : α→ℝ) (hp : probLaw p) : mass A p≤1 := by
  unfold mass
  rw [← hp.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i hi hia=>hp.1 i)

theorem hahn_nonempty (p : α→ℝ) (hp : probLaw p)
    (hn : ∃ i, p i≠uniform α) : (hahn p).Nonempty := by
  by_contra he
  have hle : ∀ i, p i≤uniform α := by
    intro i
    by_contra hn'
    exact he ⟨i,by simp [hahn,lt_of_not_ge hn']⟩
  obtain ⟨i,hi⟩ := hn
  have hs : ∑ i,p i<∑ _i:α,uniform α := by
    apply Finset.sum_lt_sum
    · intro j hj; exact hle j
    · exact ⟨i,mem_univ _,lt_of_le_of_ne (hle i) hi⟩
  rw [hp.2,sum_uniform] at hs
  linarith

theorem hahn_compl_nonempty (p : α→ℝ) (hp : probLaw p) : (hahn p)ᶜ.Nonempty := by
  by_contra he
  have hlt : ∀ i, uniform α<p i := by
    intro i
    by_contra hi
    exact he ⟨i,by simp [hahn,le_of_not_gt hi]⟩
  have hs : ∑ _i:α,uniform α<∑ i,p i := Finset.sum_lt_sum_of_nonempty
    Finset.univ_nonempty (fun j hj=>hlt j)
  rw [hp.2,sum_uniform] at hs
  linarith

theorem hahn_mass_pos (p : α→ℝ) (hp : probLaw p) (hn : ∃ i, p i≠uniform α) :
    0<mass (hahn p) p-fraction (hahn p) := by
  unfold mass fraction cardR
  have hsum : ∑ _i∈hahn p,uniform α=(hahn p).card*uniform α := by simp [nsmul_eq_mul]
  rw [← hsum]
  apply sub_pos.mpr
  apply Finset.sum_lt_sum_of_nonempty (hahn_nonempty p hp hn)
  intro i hi
  simpa [hahn] using hi

theorem abs_mass_hahn (p : α→ℝ) (hp : probLaw p) :
    ∑ i,|p i-uniform α|=2*(mass (hahn p) p-fraction (hahn p)) := by
  let A := hahn p
  have h1 : ∀ i∈A, |p i-uniform α|=p i-uniform α := by
    intro i hi
    apply abs_of_nonneg
    exact sub_nonneg.mpr (show uniform α<p i from by simpa [A,hahn] using hi).le
  have h2 : ∀ i∈Aᶜ, |p i-uniform α|=uniform α-p i := by
    intro i hi
    have hneg : p i≤uniform α := by
      have hnot : i∉A := by simpa using hi
      exact le_of_not_gt (by simpa [A,hahn] using hnot)
    rw [abs_of_nonpos (sub_nonpos.mpr hneg)]
    ring
  change _=2*(mass A p-fraction A)
  rw [← Finset.sum_add_sum_compl A,
    Finset.sum_congr rfl h1,Finset.sum_congr rfl h2,
    Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  change mass A p-(∑ _i∈A,uniform α)+((∑ _i∈Aᶜ,uniform α)-mass Aᶜ p)=_
  simp only [Finset.sum_const,nsmul_eq_mul]
  rw [mass_compl A p hp]
  have he := frac_compl A
  unfold fraction cardR at he ⊢
  linarith

theorem hahn_chamberLaw (A : Finset α) (hA : A.Nonempty) (hc : Aᶜ.Nonempty)
    (t : ℝ) (ht : 0<t) : hahn (chamberLaw A t)=A := by
  have h1 : 0<cardR A := by unfold cardR; exact_mod_cast hA.card_pos
  have h2 : 0<cardR Aᶜ := by unfold cardR; exact_mod_cast hc.card_pos
  ext i
  simp only [hahn,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hi : i∈A
  · rw [chamberLaw,if_pos hi]
    exact iff_of_true (lt_add_of_pos_right _ (div_pos ht h1)) hi
  · rw [chamberLaw,if_neg hi]
    exact iff_of_false (by linarith [div_pos ht h2]) hi

theorem chamber_decrement (A : Finset α) (hA : A.Nonempty) (hc : Aᶜ.Nonempty)
    (t : ℝ) (ht : t∈Ioc (0:ℝ) (1-fraction A)) :
    M.decrement (chamberLaw A t)=2*M.β*t := by
  have hp := chamberLaw_prob A hA hc t ⟨ht.1.le,ht.2⟩
  rw [M.decrement_formula,abs_mass_hahn _ hp,hahn_chamberLaw _ hA hc _ ht.1,
      (chamberLaw_mass A hA hc t).1]
  ring

def eligible (A : Finset α) (t : ℝ) : Prop :=
  A.Nonempty ∧ Aᶜ.Nonempty ∧ fraction A≤1/2 ∧ t≤1-fraction A

theorem choose_eligible (p : α→ℝ) (hp : probLaw p)
    (hn : ∃ i,p i≠uniform α) :
    let A := hahn p
    let t := mass A p-fraction A
    ∃ B : Finset α, eligible B t ∧ M.G (fraction B) t≤M.entropy p := by
  dsimp only
  let A := hahn p
  let t := mass A p-fraction A
  have hA : A.Nonempty := hahn_nonempty p hp hn
  have hc : Aᶜ.Nonempty := hahn_compl_nonempty p hp
  have ht : 0<t := hahn_mass_pos p hp hn
  have ht' : t≤1-fraction A := by dsimp [t]; linarith [mass_le_one A p hp]
  have hmass : mass A p=fraction A+t := by dsimp [t]; ring
  have hmin := (M.chamber_entropy_min A hA hc p hp t hmass).1
  rw [M.chamber_entropy_value A hA hc t] at hmin
  by_cases h : fraction A≤1/2
  · exact ⟨A,⟨hA,hc,h,ht'⟩,hmin⟩
  · have hfrac := frac_mem A hA hc
    have hcb : fraction Aᶜ∈Ioo (0:ℝ) (1/2) := by
      rw [frac_compl]
      exact ⟨by linarith [hfrac.2],by linarith [lt_of_not_ge h]⟩
    have htd : t∈Icc (0:ℝ) (fraction Aᶜ) := ⟨ht.le,by rw [frac_compl]; exact ht'⟩
    have hd := M.complement_domination (fraction Aᶜ) t hcb htd
    rw [frac_compl,show 1-(1-fraction A)=fraction A by ring] at hd
    refine ⟨Aᶜ,⟨hc,by simpa using hA,hcb.2.le,?_⟩,?_⟩
    · rw [frac_compl]; linarith [ht',lt_of_not_ge h]
    · rw [frac_compl]
      exact hd.trans hmin

/-- Exact finite frontier, including the complete set of discrete branch competitors. -/
theorem frontier (t : ℝ) (ht : 0<t) (he : ∃ A : Finset α, eligible A t) :
    ∃ A : Finset α, eligible A t ∧
      (∀ B : Finset α, eligible B t→M.G (fraction A) t≤M.G (fraction B) t) ∧
      probLaw (chamberLaw A t) ∧ M.decrement (chamberLaw A t)=2*M.β*t ∧
      M.entropy (chamberLaw A t)=M.G (fraction A) t ∧
      (∀ p:α→ℝ, probLaw p→M.decrement p=2*M.β*t→M.entropy (chamberLaw A t)≤M.entropy p) := by
  classical
  let S : Finset (Finset α) := univ.filter fun A=>eligible A t
  have hS : S.Nonempty := by obtain ⟨A,hA⟩:=he; exact ⟨A,by simp [S,hA]⟩
  obtain ⟨A,ha,hmin⟩ := S.exists_min_image (fun A=>M.G (fraction A) t) hS
  have hA : eligible A t := by simpa [S] using ha
  have hm : ∀ B:Finset α, eligible B t→M.G (fraction A) t≤M.G (fraction B) t :=
    fun B hB=>hmin B (by simp [S,hB])
  have hprob := chamberLaw_prob A hA.1 hA.2.1 t ⟨ht.le,hA.2.2.2⟩
  have hdec := M.chamber_decrement A hA.1 hA.2.1 t ⟨ht,hA.2.2.2⟩
  have hval := M.chamber_entropy_value A hA.1 hA.2.1 t
  refine ⟨A,hA,hm,hprob,hdec,hval,?_⟩
  intro p hp hd
  have hn : ∃ i,p i≠uniform α := by
    by_contra h
    push_neg at h
    have hd0 : M.decrement p=0 := by rw [M.decrement_formula]; simp [h]
    nlinarith [mul_pos M.β_pos ht]
  have heq : mass (hahn p) p-fraction (hahn p)=t := by
    rw [M.decrement_formula,abs_mass_hahn p hp] at hd
    have hzero : 2*M.β*(mass (hahn p) p-fraction (hahn p)-t)=0 := by
      linear_combination hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero (by norm_num) M.β_pos.ne'))
  obtain ⟨B,hB,hv⟩ := M.choose_eligible p hp hn
  rw [heq] at hB hv
  rw [hval]
  exact (hm B hB).trans hv

/-- Exact chamber count is bounded by floor of half the population. -/
theorem eligible_card (A : Finset α) (t : ℝ) (hA : eligible A t) :
    1≤A.card ∧ A.card≤Fintype.card α/2 ∧ t≤1-(A.card:ℝ)/(Fintype.card α:ℝ) := by
  have hq : 0<(Fintype.card α:ℝ) := by positivity
  have he : fraction A=(A.card:ℝ)/(Fintype.card α:ℝ) := by simp [fraction,cardR,uniform,div_eq_mul_inv]
  have hcardR : (A.card:ℝ)*2≤Fintype.card α := by
    have h := hA.2.2.1
    rw [he] at h
    have hh := (div_le_iff₀ hq).mp h
    linarith
  refine ⟨hA.1.card_pos,?_,by rw [← he]; exact hA.2.2.2⟩
  have hn : A.card*2≤Fintype.card α := by exact_mod_cast hcardR
  omega

end Mixture
end TraceEntropy.Potts


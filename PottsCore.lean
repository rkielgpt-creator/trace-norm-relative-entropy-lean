module
public import TraceNormV2ExplicitProofAux
public import BinaryOptimizer
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
@[expose] public section

open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary

noncomputable section
namespace TraceEntropy.Potts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Mixture (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  ρ : ι → ℝ
  w_pos : ∀ j, 0 < w j
  w_sum : ∑ j, w j = 1
  ρ_nonneg : ∀ j, 0 ≤ ρ j
  ρ_le : ∀ j, ρ j ≤ 1
  nonident : ∃ j, ρ j < 1

namespace Mixture
variable (M : Mixture ι)

def moment (n : ℕ) : ℝ := ∑ j, M.w j * M.ρ j ^ n
def β : ℝ := 1 - M.moment 1
def scale (ρ r : ℝ) : ℝ := 1 - ρ + ρ*r
def xlog (r : ℝ) : ℝ := r*Real.log r
def φ (r : ℝ) : ℝ := xlog r - ∑ j, M.w j * xlog (scale (M.ρ j) r)
def φ1 (r : ℝ) : ℝ := Real.log r+1 -
  ∑ j, M.w j*M.ρ j*(Real.log (scale (M.ρ j) r)+1)
def φ2 (r : ℝ) : ℝ := ∑ j, M.w j *
  ((1-M.ρ j)*(1+M.ρ j*r)/(r*scale (M.ρ j) r))

theorem scale_nonneg (r : ℝ) (hr : 0≤r) (j : ι) : 0≤scale (M.ρ j) r := by
  unfold scale
  exact add_nonneg (sub_nonneg.mpr (M.ρ_le j)) (mul_nonneg (M.ρ_nonneg j) hr)

theorem scale_pos (r : ℝ) (hr : 0<r) (j : ι) : 0<scale (M.ρ j) r := by
  unfold scale
  by_cases hj : M.ρ j=0
  · simp [hj]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (M.ρ_le j))
      (mul_pos (lt_of_le_of_ne (M.ρ_nonneg j) (Ne.symm hj)) hr)

theorem moment_lt_one (n : ℕ) (hn : 0<n) : M.moment n < 1 := by
  obtain ⟨j,hj⟩ := M.nonident
  unfold moment
  rw [← M.w_sum]
  apply Finset.sum_lt_sum
  · intro i hi
    simpa using mul_le_mul_of_nonneg_left
      (show M.ρ i ^ n ≤ 1 from pow_le_one₀ (M.ρ_nonneg i) (M.ρ_le i))
      (M.w_pos i).le
  · refine ⟨j,mem_univ _,?_⟩
    have hpow : M.ρ j ^ n < 1 := pow_lt_one₀ (M.ρ_nonneg j) hj hn.ne'
    simpa using mul_lt_mul_of_pos_left hpow (M.w_pos j)

theorem β_pos : 0<M.β := sub_pos.mpr (M.moment_lt_one 1 (by decide))

theorem φ_cont : Continuous M.φ := by
  unfold φ xlog scale
  apply Real.continuous_mul_log.sub
  exact continuous_finsetSum _ fun j hj =>
    continuous_const.mul (Real.continuous_mul_log.comp (by fun_prop))

theorem φ_deriv (r : ℝ) (hr : 0<r) : HasDerivAt M.φ (M.φ1 r) r := by
  have h0 := ar_deriv 0 1 1 r (by simpa using hr.ne')
  have hj : ∀ j : ι, HasDerivAt
      (fun x=>M.w j*ar (1-M.ρ j) (M.ρ j) 1 x)
      (M.w j*ar1 (1-M.ρ j) (M.ρ j) 1 r) r := by
    intro j
    exact (ar_deriv _ _ _ _ (M.scale_pos r hr j).ne').const_mul _
  have hs : HasDerivAt
      (fun x=>∑ j, M.w j*ar (1-M.ρ j) (M.ρ j) 1 x)
      (∑ j, M.w j*ar1 (1-M.ρ j) (M.ρ j) 1 r) r := by
    apply HasDerivAt.fun_sum
    intro j h
    exact hj j
  convert h0.sub hs using 1
  · funext x; simp [φ,xlog,ar,rel,scale]
  · simp [φ1,ar1,scale,mul_assoc]

theorem φ1_deriv (r : ℝ) (hr : 0<r) : HasDerivAt M.φ1 (M.φ2 r) r := by
  have h0 := ar1_deriv 0 1 1 r (by simpa using hr.ne')
  have hs : HasDerivAt
      (fun x=>∑ j, M.w j*ar1 (1-M.ρ j) (M.ρ j) 1 x)
      (∑ j, M.w j*ar2 (1-M.ρ j) (M.ρ j) r) r := by
    apply HasDerivAt.fun_sum
    intro j hj
    exact (ar1_deriv _ _ _ _ (M.scale_pos r hr j).ne').const_mul _
  have he : M.φ2 r=1/r-∑ j, M.w j*ar2 (1-M.ρ j) (M.ρ j) r := by
    have he1 : ∀ j, (1-M.ρ j)*(1+M.ρ j*r)/(r*scale (M.ρ j) r)
          =1/r - ar2 (1-M.ρ j) (M.ρ j) r := by
      intro j
      have hj := M.scale_pos r hr j
      unfold scale at hj ⊢
      unfold ar2
      field_simp [hr.ne',hj.ne'] <;> ring
    unfold φ2
    simp_rw [he1, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, M.w_sum, one_mul]
  rw [he]
  convert h0.sub hs using 1
  · funext x; simp [φ1,ar1,scale,mul_assoc]
  · simp [ar2,scale,mul_assoc,one_div]

theorem φ2_pos (r : ℝ) (hr : 0<r) : 0<M.φ2 r := by
  obtain ⟨j,hj⟩ := M.nonident
  unfold φ2
  apply Finset.sum_pos'
  · intro i hi
    have hi0:=M.ρ_nonneg i
    exact mul_nonneg (M.w_pos i).le
      (div_nonneg (mul_nonneg (sub_nonneg.mpr (M.ρ_le i)) (by positivity))
        (mul_nonneg hr.le (M.scale_nonneg r hr.le i)))
  · exact ⟨j,mem_univ _,mul_pos (M.w_pos j)
      (div_pos (mul_pos (sub_pos.mpr hj) (by have := M.ρ_nonneg j; positivity))
        (mul_pos hr (M.scale_pos r hr j)))⟩

theorem φ_strictConvex : StrictConvexOn ℝ (Ici (0:ℝ)) M.φ := by
  apply strictConvexOn_of_deriv2_pos (convex_Ici 0) M.φ_cont.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hp : 0<x := hx
  change 0 < deriv (deriv M.φ) x
  have h : HasDerivAt (deriv M.φ) (M.φ2 x) x := by
    apply (M.φ1_deriv x hp).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hp] with y hy
    exact (M.φ_deriv y hy).deriv
  rw [h.deriv]
  exact M.φ2_pos x hp

variable {α : Type*} [Fintype α] [DecidableEq α]

def cardR (A : Finset α) : ℝ := A.card
def mean (A : Finset α) (r : α → ℝ) : ℝ := (∑ i ∈ A, r i)/cardR A

theorem uniform_jensen (A : Finset α) (hA : A.Nonempty) (r : α → ℝ)
    (hr : ∀ i∈A, 0≤r i) :
    cardR A * M.φ (mean A r) ≤ ∑ i∈A, M.φ (r i) := by
  have hc : 0<cardR A := by unfold cardR; exact_mod_cast hA.card_pos
  let w : α→ℝ := fun _=>1/cardR A
  have hsum : ∑ i∈A, w i = 1 := by
    simp only [w,Finset.sum_const,nsmul_eq_mul]
    change cardR A*(1/cardR A)=1
    field_simp [hc.ne']
  have he : ∑ i∈A, w i • r i = mean A r := by
    unfold mean
    simp only [w,smul_eq_mul]
    rw [←Finset.mul_sum]
    ring
  have h := M.φ_strictConvex.convexOn.map_sum_le
    (fun i hi=>show 0≤w i from by simp [w,hc.le]) hsum hr
  rw [he] at h
  simp only [w,smul_eq_mul,← Finset.mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left h hc.le
  have hcancel : cardR A*(1/cardR A*(∑ i∈A,M.φ (r i)))=∑ i∈A,M.φ (r i) := by
    field_simp [hc.ne']
  rw [hcancel] at hh
  exact hh

theorem uniform_jensen_eq (A : Finset α) (hA : A.Nonempty) (r : α → ℝ)
    (hr : ∀ i∈A, 0≤r i)
    (heq : cardR A * M.φ (mean A r) = ∑ i∈A, M.φ (r i)) :
    ∀ i∈A, r i=mean A r := by
  have hc : 0<cardR A := by unfold cardR; exact_mod_cast hA.card_pos
  let w : α→ℝ := fun _=>1/cardR A
  have hsum : ∑ i∈A,w i=1 := by
    simp only [w,Finset.sum_const,nsmul_eq_mul]
    change cardR A*(1/cardR A)=1
    field_simp [hc.ne']
  have he : ∑ i∈A,w i • r i=mean A r := by
    unfold mean
    simp only [w,smul_eq_mul]
    rw [←Finset.mul_sum]
    ring
  have he' : M.φ (∑ i∈A,w i • r i)=∑ i∈A,w i • M.φ (r i) := by
    rw [he]
    simp only [w,smul_eq_mul,← Finset.mul_sum,← heq]
    field_simp [hc.ne']
  have hall := (M.φ_strictConvex.map_sum_eq_iff_of_pos
    (fun i hi=>show 0<w i from one_div_pos.mpr hc) hsum hr).1 he'
  intro i hi
  unfold mean
  have hs : ∑ j∈A, r j = cardR A * r i := by
    calc
      _ = ∑ j∈A, r i := Finset.sum_congr rfl (fun j hj=>hall hj hi)
      _ = _ := by simp [cardR,nsmul_eq_mul]
  rw [hs]
  field_simp [hc.ne']

/-- Chamber in the density variable, allowing zero probabilities at the boundary. -/
def twoLevel (A : Finset α) (r : α→ℝ) (i : α) : ℝ :=
  if i∈A then mean A r else mean Aᶜ r

def totalΦ (r : α→ℝ) : ℝ := ∑ i, M.φ (r i)

theorem chamber_unique (A : Finset α) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (r : α→ℝ) (hr : ∀ i, 0≤r i) :
    M.totalΦ (twoLevel A r) ≤ M.totalΦ r ∧
    (M.totalΦ (twoLevel A r)=M.totalΦ r ↔ r=twoLevel A r) := by
  have h1 := M.uniform_jensen A hA r (fun i _=>hr i)
  have h2 := M.uniform_jensen Aᶜ hAc r (fun i _=>hr i)
  have hsplit (f : α→ℝ) : (∑ i∈A,f i)+(∑ i∈Aᶜ,f i)=∑ i,f i :=
    Finset.sum_add_sum_compl A f
  have ht : M.totalΦ (twoLevel A r) =
      cardR A * M.φ (mean A r) + cardR Aᶜ * M.φ (mean Aᶜ r) := by
    unfold totalΦ
    rw [← hsplit]
    congr 1
    · calc
        _ = ∑ i∈A,M.φ (mean A r) := Finset.sum_congr rfl fun i hi=>by simp [twoLevel,hi]
        _ = _ := by simp [cardR,nsmul_eq_mul]
    · calc
        _ = ∑ i∈Aᶜ,M.φ (mean Aᶜ r) := Finset.sum_congr rfl fun i hi=>by simp [twoLevel,show i∉A from by simpa using hi]
        _ = _ := by simp [cardR,nsmul_eq_mul]
  have hs : M.totalΦ r=(∑ i∈A,M.φ (r i))+(∑ i∈Aᶜ,M.φ (r i)) := (hsplit _).symm
  refine ⟨by rw [ht,hs]; linarith,?_⟩
  constructor
  · intro he
    rw [ht,hs] at he
    have e1 : cardR A*M.φ (mean A r)=∑ i∈A,M.φ (r i) := by linarith
    have e2 : cardR Aᶜ*M.φ (mean Aᶜ r)=∑ i∈Aᶜ,M.φ (r i) := by linarith
    have c1 := M.uniform_jensen_eq A hA r (fun i _=>hr i) e1
    have c2 := M.uniform_jensen_eq Aᶜ hAc r (fun i _=>hr i) e2
    funext i
    by_cases hi : i∈A
    · simpa [twoLevel,hi] using c1 i hi
    · simpa [twoLevel,hi] using c2 i (by simpa using hi)
  · intro he
    rw [← he]

/-- Actual flag-retained output probability at each symbol. -/
def uniform (α : Type*) [Fintype α] : ℝ := 1/(Fintype.card α:ℝ)
def pottsOutput (j : ι) (p : α→ℝ) (x : α) : ℝ :=
  M.ρ j*p x + (1-M.ρ j)*uniform α

def decrement (p : α→ℝ) : ℝ :=
  (∑ x, |p x-uniform α|) - ∑ j, M.w j*(∑ x, |M.pottsOutput j p x-uniform α|)

def entropy (p : α→ℝ) : ℝ :=
  (∑ x, rel (p x) (uniform α)) - ∑ j, M.w j*(∑ x, rel (M.pottsOutput j p x) (uniform α))

theorem decrement_formula (p : α→ℝ) :
    M.decrement p=M.β*(∑ x,|p x-uniform α|) := by
  have he : ∀ j x, M.pottsOutput j p x-uniform α=M.ρ j*(p x-uniform α) := by
    intro j x; unfold pottsOutput; ring
  unfold decrement β moment
  simp_rw [he,abs_mul,abs_of_nonneg (M.ρ_nonneg _),← Finset.mul_sum]
  simp_rw [pow_one,← mul_assoc,← Finset.sum_mul]
  ring

theorem scale_xlog_eq_rel (z c : ℝ) (hc : 0<c) : c*xlog (z/c)=rel z c := by
  by_cases hz : z=0
  · simp [hz,xlog,rel]
  · unfold xlog rel
    rw [Real.log_div hz hc.ne']
    field_simp [hc.ne']

theorem entropy_formula [Nonempty α] (p : α→ℝ) :
    M.entropy p=uniform α*M.totalΦ (fun x=>p x/uniform α) := by
  have hc : 0<uniform α := by unfold uniform; positivity
  have he : ∀ j x, M.pottsOutput j p x/uniform α=scale (M.ρ j) (p x/uniform α) := by
    intro j x
    unfold pottsOutput scale
    field_simp [hc.ne'] <;> ring
  unfold entropy totalΦ φ
  simp_rw [← scale_xlog_eq_rel _ _ hc, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- Real binary branch probabilities and the paper's actual entropy difference. -/
def g (a t : ℝ) : ℝ := TraceEntropy.Binary.Experiment.binaryKL a (a+t)
def G (a t : ℝ) : ℝ := g a t - ∑ j, M.w j * g a (M.ρ j*t)

theorem branch_xlog (a t : ℝ) (ha : 0<a) (ha' : a<1) :
    a*M.φ ((a+t)/a)+(1-a)*M.φ ((1-a-t)/(1-a)) = M.G a t := by
  have h1 : ∀ j, scale (M.ρ j) ((a+t)/a)=(a+M.ρ j*t)/a := by
    intro j; unfold scale; field_simp [ha.ne'] <;> ring
  have h2 : ∀ j, scale (M.ρ j) ((1-a-t)/(1-a))=(1-a-M.ρ j*t)/(1-a) := by
    intro j; unfold scale; field_simp [(sub_pos.mpr ha').ne'] <;> ring
  unfold φ G g TraceEntropy.Binary.Experiment.binaryKL
  simp_rw [h1,h2,mul_sub,Finset.mul_sum]
  rw [show 1-(a+t)=1-a-t by ring]
  simp_rw [scale_xlog_eq_rel _ _ ha,scale_xlog_eq_rel _ _ (sub_pos.mpr ha')]
  simp_rw [show ∀ j, 1-(a+M.ρ j*t)=1-a-M.ρ j*t by intro j; ring]
  simp_rw [mul_left_comm a (M.w _),mul_left_comm (1-a) (M.w _),
    scale_xlog_eq_rel _ _ ha,scale_xlog_eq_rel _ _ (sub_pos.mpr ha'),mul_add,Finset.sum_add_distrib]
  ring

end Mixture
end TraceEntropy.Potts


module
public import TraceNormV2ExplicitProofAux
public import ClassicalCone
public import Mathlib.Tactic
@[expose] public section

open scoped BigOperators
open Finset Set
open TraceEntropy.Binary TraceEntropy.Binary.Experiment
noncomputable section
namespace TraceEntropy.Classical
namespace FixedChannel

/-- Closed finite log-sum inequality from the proved elementary relative
entropy perspective, with support condition retained at each zero face. -/
theorem rel_logsum {ι:Type*} (S:Finset ι) (a b:ι→ℝ)
    (ha:∀ i∈S,0≤a i) (hb:∀ i∈S,0≤b i)
    (hz:∀ i∈S,b i=0→a i=0) :
    rel (∑ i∈S,a i) (∑ i∈S,b i)≤∑ i∈S,rel (a i) (b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rel]
  | @insert i S hi ih =>
    have hia:=ha i (mem_insert_self _ _)
    have hib:=hb i (mem_insert_self _ _)
    have hzi:=hz i (mem_insert_self _ _)
    have hAS:∀ j∈S,0≤a j:=fun j hj=>ha j (mem_insert_of_mem hj)
    have hBS:∀ j∈S,0≤b j:=fun j hj=>hb j (mem_insert_of_mem hj)
    have hZS:∀ j∈S,b j=0→a j=0:=fun j hj=>hz j (mem_insert_of_mem hj)
    have hzero : (∑ j∈S,b j)=0 → (∑ j∈S,a j)=0 := by
      intro h
      apply Finset.sum_eq_zero
      intro j hj
      apply hZS j hj
      have hle := Finset.single_le_sum hBS hj
      rw [h] at hle
      exact le_antisymm hle (hBS j hj)
    have hc:=rel_convex_closed (a i) (b i) (∑ j∈S,a j) (∑ j∈S,b j) 1 1
      hia hib hzi (sum_nonneg hAS) (sum_nonneg hBS) hzero zero_le_one zero_le_one
    simp only [one_mul] at hc
    simp only [Finset.sum_insert hi]
    exact hc.trans (add_le_add_right (ih hAS hBS hZS) _)

/-- Exact two-cell decrement inequality. Reference cell masses are a,b;
input masses a+u,b−v. Output forgets the cell. The minimum cost of
losing e=min(u,v) is attained when output mass equals reference mass.
This is an elementary proof of the finite two-cell step of the
Gushchin (2016) specialization, not an assumed divergence theorem. -/
theorem two_cell_increment (a b u v : ℝ)
    (ha:0≤a) (hb:0≤b) (hu:0≤u) (hv:0≤v) (hvb:v≤b) (hlab:0<a+b)
    (hza:a=0→u=0) (hzb:b=0→v=0) :
    let e:=min u v
    let r:=(a+b+u-v)/(a+b)
    rel (a+e) a+rel (b-e) b≤
      rel (a+u) (a*r)+rel (b-v) (b*r) := by
  let e := min u v
  let r := (a+b+u-v)/(a+b)
  have he0 : 0≤e:=le_min hu hv
  have heu : e≤u:=min_le_left _ _
  have hev : e≤v:=min_le_right _ _
  have heb : e≤b:=hev.trans hvb
  have hr : 0≤r:=div_nonneg (by linarith) hlab.le
  by_cases haz : a=0
  · have huz:=hza haz
    have hb' : b≠0:=by linarith
    have hrb : b*r=b-v:=by unfold r; rw [haz,huz]; field_simp [hb'] <;> ring
    change rel (a+e) a+rel (b-e) b≤rel (a+u) (a*r)+rel (b-v) (b*r)
    rw [hrb]
    simp [haz,huz,e,min_eq_left hv,rel]
  by_cases hbz : b=0
  · have hvz:=hzb hbz
    have ha' : a≠0:=by linarith
    have hra : a*r=a+u:=by unfold r; rw [hbz,hvz]; field_simp [ha'] <;> ring
    change rel (a+e) a+rel (b-e) b≤rel (a+u) (a*r)+rel (b-v) (b*r)
    rw [hra]
    simp [hbz,hvz,e,min_eq_right hu,rel]
  have hap : 0<a:=lt_of_le_of_ne ha (Ne.symm haz)
  have hbp : 0<b:=lt_of_le_of_ne hb (Ne.symm hbz)
  have hA : 0<a+e:=by linarith
  have hAp : 0<a+u:=by linarith
  have hrp : 0<r:=div_pos (by linarith) hlab
  change rel (a+e) a+rel (b-e) b ≤ rel (a+u) (a*r)+rel (b-v) (b*r)
  by_cases hBz : b-e=0
  · have hve : v=e:=by linarith
    have hvb' : v=b:=by linarith
    have hbe : e=b:=by linarith
    have h1 : a+u=(a+b)*r:=by
      unfold r
      rw [hvb']
      field_simp [hlab.ne'] <;> ring
    have heq : rel (a+u) (a*r)=r*rel (a+b) a := by
      rw [h1]
      unfold rel
      rw [Real.log_mul hlab.ne' hrp.ne',Real.log_mul haz hrp.ne']
      ring
    have hr1 : 1≤r:=by unfold r; apply (le_div_iff₀ hlab).2; linarith
    have hl : 0≤Real.log (a+b)-Real.log a:=
      sub_nonneg.mpr (Real.log_le_log hap (by linarith))
    have hrel : 0≤rel (a+b) a:=mul_nonneg hlab.le hl
    rw [hbe,hvb',sub_self,heq]
    simp only [rel,zero_mul,add_zero] at *
    exact le_mul_of_one_le_left hrel hr1
  have hBp : 0<b-e:=lt_of_le_of_ne (sub_nonneg.mpr heb) (Ne.symm hBz)
  let θA := 1+Real.log (a+e)-Real.log a
  let θB := 1+Real.log (b-e)-Real.log b
  have hθA : Real.exp (θA-1)=(a+e)/a:=by
    dsimp [θA]
    rw [show 1+Real.log (a+e)-Real.log a-1=Real.log (a+e)-Real.log a by ring,
      Real.exp_sub,Real.exp_log hA,Real.exp_log hap]
  have hθB : Real.exp (θB-1)=(b-e)/b:=by
    dsimp [θB]
    rw [show 1+Real.log (b-e)-Real.log b-1=Real.log (b-e)-Real.log b by ring,
      Real.exp_sub,Real.exp_log hBp,Real.exp_log hbp]
  have h1:=rel_support (a+u) (a*r) θA hAp.le (mul_nonneg ha hr) (fun h=>False.elim ((mul_pos hap hrp).ne' h))
  have h2:=rel_support (b-v) (b*r) θB (sub_nonneg.mpr hvb) (mul_nonneg hb hr)
    (fun h=>False.elim ((mul_pos hbp hrp).ne' h))
  rw [hθA] at h1
  rw [hθB] at h2
  have h1':(a+u)*θA-r*(a+e)≤rel (a+u) (a*r):=by
    convert h1 using 1 <;> field_simp [haz] <;> ring
  have h2':(b-v)*θB-r*(b-e)≤rel (b-v) (b*r):=by
    convert h2 using 1 <;> field_simp [hbz] <;> ring
  have hθA0 : 1≤θA:=by
    dsimp [θA]
    linarith [Real.log_le_log hap (show a≤a+e by linarith)]
  have hθB0 : θB≤1:=by
    dsimp [θB]
    linarith [Real.log_le_log hBp (show b-e≤b by linarith)]
  have hdiff : 0≤(u-e)*(θA-1)+(v-e)*(1-θB):=
    add_nonneg (mul_nonneg (sub_nonneg.mpr heu) (sub_nonneg.mpr hθA0))
      (mul_nonneg (sub_nonneg.mpr hev) (sub_nonneg.mpr hθB0))
  have hrid : r*(a+b)=a+b+u-v:=by unfold r; field_simp [hlab.ne']
  have hrel0 : rel (a+e) a+rel (b-e) b=(a+e)*θA+(b-e)*θB-(a+b):=by
    unfold rel θA θB; ring
  rw [hrel0]
  nlinarith

variable {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (K:FixedChannel X Y)

def refCell (A:Finset X) (y:Y):ℝ := ∑ x∈A,K.μ x*K.K x y
def inCell (A:Finset X) (p:X→ℝ) (y:Y):ℝ := ∑ x∈A,p x*K.K x y
def U (A:Finset X) (p:X→ℝ) (y:Y):ℝ := K.inCell A p y-K.refCell A y
def V (A:Finset X) (p:X→ℝ) (y:Y):ℝ := K.refCell Aᶜ y-K.inCell Aᶜ p y
def E (A:Finset X) (p:X→ℝ) (y:Y):ℝ := min (K.U A p y) (K.V A p y)

theorem refCell_nonneg (A:Finset X) (y:Y) : 0≤K.refCell A y :=
  sum_nonneg fun x hx=>mul_nonneg (K.μ_pos x).le (K.K_nonneg x y)
theorem inCell_nonneg (A:Finset X) (p:X→ℝ) (hp:Law p) (y:Y) : 0≤K.inCell A p y :=
  sum_nonneg fun x hx=>mul_nonneg (hp.1 x) (K.K_nonneg x y)
theorem refCell_zero (A:Finset X) (p:X→ℝ) (y:Y) (h:K.refCell A y=0) :
    K.inCell A p y=0 := by
  apply sum_eq_zero
  intro x hx
  have hh:=single_le_sum (fun z hz=>mul_nonneg (K.μ_pos z).le (K.K_nonneg z y)) hx
  change K.μ x*K.K x y≤K.refCell A y at hh
  rw [h] at hh
  have hz:K.μ x*K.K x y=0:=le_antisymm hh (mul_nonneg (K.μ_pos x).le (K.K_nonneg x y))
  have hk:K.K x y=0:= (mul_eq_zero.mp hz).resolve_left (K.μ_pos x).ne'
  rw [hk,mul_zero]

theorem refCell_split (A:Finset X) (y:Y) : K.refCell A y+K.refCell Aᶜ y=K.ν y:=by
  exact sum_add_sum_compl A _
theorem inCell_split (A:Finset X) (p:X→ℝ) (y:Y) :
    K.inCell A p y+K.inCell Aᶜ p y=K.out p y:=by
  exact sum_add_sum_compl A _
theorem U_nonneg (A:Finset X) (p:X→ℝ) (hc:K.Chamber A p) (y:Y):0≤K.U A p y:=by
  unfold U inCell refCell
  rw [sub_nonneg]
  exact sum_le_sum fun x hx=>mul_le_mul_of_nonneg_right (hc.1 x hx) (K.K_nonneg x y)
theorem V_nonneg (A:Finset X) (p:X→ℝ) (hc:K.Chamber A p) (y:Y):0≤K.V A p y:=by
  unfold V inCell refCell
  rw [sub_nonneg]
  exact sum_le_sum fun x hx=>mul_le_mul_of_nonneg_right (hc.2 x (by simpa using hx)) (K.K_nonneg x y)
theorem V_le_ref (A:Finset X) (p:X→ℝ) (hp:Law p) (y:Y):
    K.V A p y≤K.refCell Aᶜ y:=by
  unfold V
  linarith [K.inCell_nonneg Aᶜ p hp y]
theorem E_nonneg (A:Finset X) (p:X→ℝ) (hc:K.Chamber A p) (y:Y):0≤K.E A p y:=
  le_min (K.U_nonneg A p hc y) (K.V_nonneg A p hc y)

theorem E_sum (A:Finset X) (p:X→ℝ) (hp:Law p) (hc:K.Chamber A p) :
    ∑ y,K.E A p y=K.Delta p/2 := by
  have hcell (S:Finset X) (f:X→ℝ) :
      (∑ y,∑ x∈S,f x*K.K x y)=∑ x∈S,f x := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,K.row_sum,mul_one]
  have hU : ∑ y,K.U A p y=K.massDiff A p := by
    unfold U inCell refCell massDiff
    rw [Finset.sum_sub_distrib,hcell,hcell,Finset.sum_sub_distrib]
  have hV : ∑ y,K.V A p y=K.massDiff A p := by
    have hh : (∑ y,K.V A p y)=∑ x∈Aᶜ,(K.μ x-p x) := by
      unfold V inCell refCell
      rw [Finset.sum_sub_distrib,hcell,hcell,Finset.sum_sub_distrib]
    rw [hh]
    have hz : (∑ x,(p x-K.μ x))=0 := by
      rw [Finset.sum_sub_distrib,hp.2,K.μ_sum,sub_self]
    have hsum := sum_add_sum_compl A (fun x=>p x-K.μ x)
    rw [hz] at hsum
    unfold massDiff
    have hneg : (∑ x∈Aᶜ,(K.μ x-p x))=-(∑ x∈Aᶜ,(p x-K.μ x)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hneg]
    linarith
  have hsplit (y:Y) : K.U A p y-K.V A p y=K.out p y-K.ν y:=by
    unfold U V
    linarith [K.refCell_split A y,K.inCell_split A p y]
  have he (y:Y) : 2*K.E A p y=K.U A p y+K.V A p y-|K.out p y-K.ν y| := by
    unfold E
    rw [← hsplit,min_def]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  have hsum := Finset.sum_congr (s₁:=univ) rfl (fun y _=>he y)
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,hU,hV] at hsum
  rw [K.Delta_chamber A p hp hc]
  linarith

/-- Actual conditional relative entropy coarsens into the two physical
Hahn cells, then pays at least the lost mass of the two-cell lemma. -/
theorem local_hahn_payment (A:Finset X) (p:X→ℝ) (hp:Law p) (hc:K.Chamber A p) (y:Y):
    rel (K.refCell A y+K.E A p y) (K.refCell A y)+
      rel (K.refCell Aᶜ y-K.E A p y) (K.refCell Aᶜ y)
      ≤∑ x,rel (K.massA p x y) (K.massB p x y) := by
  have hpay:=two_cell_increment (K.refCell A y) (K.refCell Aᶜ y)
    (K.U A p y) (K.V A p y)
    (K.refCell_nonneg A y) (K.refCell_nonneg Aᶜ y)
    (K.U_nonneg A p hc y) (K.V_nonneg A p hc y) (K.V_le_ref A p hp y)
    (by rw [K.refCell_split]; exact K.ν_pos y)
    (by intro h; simp [U,h,K.refCell_zero A p y h])
    (by intro h; simp [V,h,K.refCell_zero Aᶜ p y h])
  dsimp only at hpay
  have hout : K.refCell A y+K.refCell Aᶜ y+K.U A p y-K.V A p y=K.out p y:=by
    unfold U V
    linarith [K.inCell_split A p y]
  have hinA : K.refCell A y+K.U A p y=K.inCell A p y:=by unfold U; ring
  have hinB : K.refCell Aᶜ y-K.V A p y=K.inCell Aᶜ p y:=by unfold V; ring
  rw [hout,K.refCell_split,hinA,hinB] at hpay
  have hcell (B:Finset X) :
      rel (K.inCell B p y) (K.refCell B y*(K.out p y/K.ν y))
        ≤∑ x∈B,rel (K.massA p x y) (K.massB p x y) := by
    have hh:=rel_logsum B (fun x=>K.massA p x y) (fun x=>K.massB p x y)
      (fun x _=>K.massA_nonneg p hp x y) (fun x _=>K.massB_nonneg p hp x y)
      (fun x _=>K.no_bad_zero p hp x y)
    have hB : ∑ x∈B,K.massB p x y=K.refCell B y*(K.out p y/K.ν y):=by
      unfold massB refCell
      rw [← Finset.mul_sum,← Finset.sum_div]
      ring
    rw [hB] at hh
    exact hh
  apply hpay.trans
  rw [← sum_add_sum_compl A]
  exact add_le_add (hcell A) (hcell Aᶜ)

/-- Actual equation (56), for a closed Hahn chamber. The strict Hahn event
in the paper is obtained by filtering p x > μ x. No Gushchin theorem is
left as an unformalized premise. -/
theorem classical_reset_benchmark (A:Finset X) (p:X→ℝ) (hp:Law p) (hc:K.Chamber A p) :
    binaryKL (∑ x∈A,K.μ x) ((∑ x∈A,K.μ x)+K.Delta p/2)≤K.Sigma p := by
  have hpay : ∑ y,(rel (K.refCell A y+K.E A p y) (K.refCell A y)+
      rel (K.refCell Aᶜ y-K.E A p y) (K.refCell Aᶜ y))
      ≤K.Sigma p := by
    rw [K.Sigma_perspective p hp,Finset.sum_comm]
    exact sum_le_sum fun y _=>K.local_hahn_payment A p hp hc y
  have he := K.E_sum A p hp hc
  have href (B:Finset X) : ∑ y,K.refCell B y=∑ x∈B,K.μ x:=by
    unfold refCell
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,K.row_sum,mul_one]
  have hrefc : ∑ x∈Aᶜ,K.μ x=1-∑ x∈A,K.μ x:=by
    linarith [sum_add_sum_compl A K.μ,K.μ_sum]
  have hleft := rel_logsum univ (fun y=>K.refCell A y+K.E A p y) (K.refCell A)
    (fun y _=>add_nonneg (K.refCell_nonneg A y) (K.E_nonneg A p hc y))
    (fun y _=>K.refCell_nonneg A y) (by
      intro y _ h
      have hz := K.refCell_zero A p y h
      have hu : K.U A p y=0:=by simp [U,h,hz]
      simp [h,E,hu,min_eq_left (K.V_nonneg A p hc y)])
  have hright := rel_logsum univ (fun y=>K.refCell Aᶜ y-K.E A p y) (K.refCell Aᶜ)
    (fun y _=>sub_nonneg.mpr ((min_le_right _ _).trans (K.V_le_ref A p hp y)))
    (fun y _=>K.refCell_nonneg Aᶜ y) (by
      intro y _ h
      have hz := K.refCell_zero Aᶜ p y h
      have hv : K.V A p y=0:=by simp [V,h,hz]
      simp [h,E,hv,min_eq_right (K.U_nonneg A p hc y)])
  simp only [Finset.sum_add_distrib,href,he] at hleft
  simp only [Finset.sum_sub_distrib,href,he,hrefc] at hright
  rw [Finset.sum_add_distrib] at hpay
  unfold binaryKL
  convert (add_le_add hleft hright).trans hpay using 1 <;> ring

theorem strict_hahn_benchmark (p:X→ℝ) (hp:Law p) :
    let A:=univ.filter fun x=>K.μ x<p x
    binaryKL (∑ x∈A,K.μ x) ((∑ x∈A,K.μ x)+K.Delta p/2)≤K.Sigma p := by
  let A:=univ.filter fun x=>K.μ x<p x
  apply K.classical_reset_benchmark A p hp
  constructor
  · intro x hx; exact (show K.μ x<p x by simpa [A] using hx).le
  · intro x hx; exact le_of_not_gt (by simpa [A] using hx)

end FixedChannel
end TraceEntropy.Classical


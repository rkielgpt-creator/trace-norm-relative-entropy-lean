module
public import TraceNormV2ExplicitProofAux
public import ClassicalCore
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.EReal.Basic
@[expose] public section

open scoped BigOperators
open Finset Set Filter
open TraceEntropy.Binary

noncomputable section
namespace TraceEntropy.Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
namespace FixedChannel
variable (K : FixedChannel X Y)

theorem out_continuous (y : Y) : Continuous (fun p:X→ℝ=>K.out p y) := by
  unfold out
  exact continuous_finsetSum _ fun x _=>(continuous_apply x).mul continuous_const

theorem Delta_continuous : Continuous K.Delta := by
  unfold Delta
  apply Continuous.sub
  · exact continuous_finsetSum _ fun x _=>((continuous_apply x).sub continuous_const).abs
  · exact continuous_finsetSum _ fun y _=>((K.out_continuous y).sub continuous_const).abs

theorem rel_continuous (c : ℝ) : Continuous (fun x:ℝ=>rel x c) := by
  have he : (fun x:ℝ=>rel x c)=fun x=>x*Real.log x-x*Real.log c := by funext x; unfold rel; ring
  rw [he]
  exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)

theorem Sigma_continuous : Continuous K.Sigma := by
  unfold Sigma
  apply Continuous.sub
  · exact continuous_finsetSum _ fun x _=>(rel_continuous (K.μ x)).comp (continuous_apply x)
  · exact continuous_finsetSum _ fun y _=>(rel_continuous (K.ν y)).comp (K.out_continuous y)

theorem law_closed : IsClosed {p:X→ℝ|Law p} := by
  have he : {p:X→ℝ | Law p} =
      (⋂ x:X,{p:X→ℝ | 0≤p x}) ∩ {p:X→ℝ|∑ x,p x=1} := by
    ext p; simp [Law]
  rw [he]
  apply IsClosed.inter
  · exact isClosed_iInter fun x=>isClosed_le continuous_const (continuous_apply x)
  · exact isClosed_eq (continuous_finsetSum _ fun x _=>continuous_apply x) continuous_const

theorem law_compact : IsCompact {p:X→ℝ|Law p} := by
  let B : Set (X→ℝ) := Set.pi Set.univ fun _ : X=>Icc (0:ℝ) 1
  have hB : IsCompact B := isCompact_univ_pi fun _=>isCompact_Icc
  apply hB.of_isClosed_subset law_closed
  intro p hp
  change Law p at hp
  intro x hx
  refine ⟨hp.1 x,?_⟩
  rw [← hp.2]
  exact Finset.single_le_sum (fun y _=>hp.1 y) (mem_univ x)

theorem Delta_nonneg (p : X→ℝ) : 0≤K.Delta p := by
  have hd (y : Y) : K.out p y-K.ν y=∑ x,(p x-K.μ x)*K.K x y := by
    unfold ν out
    simp_rw [sub_mul,Finset.sum_sub_distrib]
  have hh : ∑ y,|K.out p y-K.ν y|≤∑ y,∑ x,|p x-K.μ x| *K.K x y := by
    apply Finset.sum_le_sum
    intro y hy
    rw [hd]
    calc
      _ ≤ ∑ x,|(p x-K.μ x)*K.K x y| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp_rw [abs_mul,abs_of_nonneg (K.K_nonneg _ _)]
  rw [Finset.sum_comm] at hh
  simp_rw [← Finset.mul_sum,K.row_sum,mul_one] at hh
  exact sub_nonneg.mpr hh

/-- The closed Hahn chamber, allowing equal coordinates on either side. -/
def Chamber (A : Finset X) (p : X→ℝ) : Prop :=
    (∀ x∈A,K.μ x≤p x) ∧ ∀ x∉A,p x≤K.μ x

def massDiff (A : Finset X) (p : X→ℝ) : ℝ := ∑ x∈A,(p x-K.μ x)

theorem chamber_cover (p : X→ℝ) : ∃ A:Finset X,K.Chamber A p := by
  let A:=univ.filter fun x=>K.μ x≤p x
  refine ⟨A,?_,?_⟩
  · intro x hx; simpa [A] using hx
  · intro x hx; exact le_of_not_ge (by simpa [A] using hx)

theorem chamber_abs (A : Finset X) (p : X→ℝ) (hp : Law p) (hc : K.Chamber A p) :
    ∑ x,|p x-K.μ x|=2*K.massDiff A p := by
  have h1 : ∀ x∈A,|p x-K.μ x|=p x-K.μ x := fun x hx=>
      abs_of_nonneg (sub_nonneg.mpr (hc.1 x hx))
  have h2 : ∀ x∈Aᶜ,|p x-K.μ x|=-(p x-K.μ x) := fun x hx=>
      abs_of_nonpos (sub_nonpos.mpr (hc.2 x (by simpa using hx)))
  have hsum : (∑ x,(p x-K.μ x))=0 := by rw [Finset.sum_sub_distrib,hp.2,K.μ_sum,sub_self]
  have hsplit := Finset.sum_add_sum_compl A (fun x=>p x-K.μ x)
  rw [hsum] at hsplit
  rw [← Finset.sum_add_sum_compl A,Finset.sum_congr rfl h1,Finset.sum_congr rfl h2,
    Finset.sum_neg_distrib]
  unfold massDiff
  linarith

/-- Literal identity (51). -/
theorem Delta_chamber (A : Finset X) (p : X→ℝ) (hp : Law p) (hc : K.Chamber A p) :
    K.Delta p/2=K.massDiff A p-(∑ y,|K.out p y-K.ν y|)/2 := by
  unfold Delta
  rw [K.chamber_abs A p hp hc]
  ring

theorem chamber_mix_ref (A : Finset X) (p : X→ℝ) (hc : K.Chamber A p)
    (s : ℝ) (hs : 0≤s) : K.Chamber A (mix K.μ p (1-s) s) := by
  constructor
  · intro x hx
    have hh := mul_nonneg hs (sub_nonneg.mpr (hc.1 x hx))
    unfold mix
    nlinarith
  · intro x hx
    have hh := mul_nonneg hs (sub_nonneg.mpr (hc.2 x hx))
    unfold mix
    nlinarith

/-- The paper's chamber feasibility (52), in its original absolute-value form. -/
def ChamberFeasible (A : Finset X) (t : ℝ) (p : X→ℝ) : Prop :=
  Law p ∧ K.Chamber A p ∧
    (∑ y,|K.out p y-K.ν y|)/2-K.massDiff A p+t≤0

theorem ChamberFeasible_iff (A : Finset X) (t : ℝ) (p : X→ℝ) :
    K.ChamberFeasible A t p ↔ Law p∧K.Chamber A p∧2*t≤K.Delta p := by
  unfold ChamberFeasible
  constructor
  · rintro ⟨hp,hc,he⟩
    exact ⟨hp,hc,by linarith [K.Delta_chamber A p hp hc]⟩
  · rintro ⟨hp,hc,he⟩
    exact ⟨hp,hc,by linarith [K.Delta_chamber A p hp hc]⟩

theorem chamber_closed (A : Finset X) : IsClosed {p:X→ℝ|K.Chamber A p} := by
  have h : {p:X→ℝ|K.Chamber A p} =
      (⋂ x:X,⋂ _h:x∈A,{p:X→ℝ|K.μ x≤p x}) ∩
      (⋂ x:X,⋂ _h:x∉A,{p:X→ℝ|p x≤K.μ x}) := by ext p; simp [Chamber]
  rw [h]
  exact IsClosed.inter
    (isClosed_iInter fun x=>isClosed_iInter fun _=>isClosed_le continuous_const (continuous_apply x))
    (isClosed_iInter fun x=>isClosed_iInter fun _=>isClosed_le (continuous_apply x) continuous_const)

theorem feasible_compact (A : Finset X) (t : ℝ) :
    IsCompact {p:X→ℝ|K.ChamberFeasible A t p} := by
  have he : {p:X→ℝ|K.ChamberFeasible A t p}=
      {p:X→ℝ|Law p}∩({p:X→ℝ|K.Chamber A p}∩{p:X→ℝ|2*t≤K.Delta p}) := by
    ext p; simp [K.ChamberFeasible_iff,Set.mem_inter_iff]
  rw [he]
  exact law_compact.inter_right (IsClosed.inter (K.chamber_closed A) (isClosed_le continuous_const K.Delta_continuous))

theorem equality_compact (d : ℝ) : IsCompact {p:X→ℝ|Law p∧K.Delta p=d} := by
  have he : {p:X→ℝ | Law p∧K.Delta p=d} =
      {p:X→ℝ|Law p}∩{p:X→ℝ|K.Delta p=d} := by ext p; rfl
  rw [he]
  exact law_compact.inter_right (isClosed_eq K.Delta_continuous continuous_const)

/-- Any excess decrement can be scaled down in the same physical chamber
without increasing entropy production, including the zero boundary. -/
theorem scale_to_equality (A : Finset X) (d : ℝ) (hd : 0≤d) (p : X→ℝ)
    (hp : Law p) (hc : K.Chamber A p) (hdec : d≤K.Delta p) :
    ∃ q:X→ℝ,Law q∧K.Chamber A q∧K.Delta q=d∧K.Sigma q≤K.Sigma p := by
  by_cases he : K.Delta p=0
  · have hd0 : d=0 := by linarith
    exact ⟨p,hp,hc,by rw [he,hd0],le_rfl⟩
  · have hpdec : 0<K.Delta p := lt_of_le_of_ne (hd.trans hdec) (Ne.symm he)
    let s:=d/K.Delta p
    have hs : s∈Icc (0:ℝ) 1 :=
      ⟨div_nonneg hd hpdec.le,(div_le_one hpdec).mpr hdec⟩
    let q:=mix K.μ p (1-s) s
    refine ⟨q,mix_law K.μ p K.μ_law hp (1-s) s (sub_nonneg.mpr hs.2) hs.1 (by ring),
      K.chamber_mix_ref A p hc s hs.1,?_,?_⟩
    · dsimp [q]
      rw [K.Delta_mix_ref p s hs.1]
      dsimp [s]
      field_simp [hpdec.ne']
    · exact (K.Sigma_mix_ref p hp s hs).trans
        (mul_le_of_le_one_left (K.Sigma_nonneg p hp) hs.2)

/-- Theorem 6.1: there is a true equality minimizer, and it also minimizes
the union of all chamber inequality programs. -/
theorem exact_frontier (d : ℝ) (hd : 0≤d)
    (hfeas : ∃ p:X→ℝ,Law p∧K.Delta p=d) :
    ∃ (A:Finset X) (p:X→ℝ),
      Law p∧K.Delta p=d∧K.ChamberFeasible A (d/2) p ∧
      (∀ q:X→ℝ,Law q→K.Delta q=d→K.Sigma p≤K.Sigma q) ∧
      (∀ (B:Finset X) (q:X→ℝ),K.ChamberFeasible B (d/2) q→K.Sigma p≤K.Sigma q) := by
  let S : Set (X→ℝ):={p|Law p∧K.Delta p=d}
  have hS : S.Nonempty := hfeas
  obtain ⟨p,hp,hmin⟩ := (K.equality_compact d).exists_isMinOn hS K.Sigma_continuous.continuousOn
  have hp' : Law p∧K.Delta p=d := hp
  obtain ⟨A,hA⟩:=K.chamber_cover p
  refine ⟨A,p,hp'.1,hp'.2,(K.ChamberFeasible_iff A (d/2) p).mpr ⟨hp'.1,hA,by linarith [hp'.2]⟩,?_,?_⟩
  · intro q hq heq
    exact hmin ⟨hq,heq⟩
  · intro B q hq
    obtain ⟨hq',hc,hdec⟩ := (K.ChamberFeasible_iff B (d/2) q).mp hq
    obtain ⟨u,hu,huC,huD,huS⟩ := K.scale_to_equality B d hd q hq' hc (by linarith)
    exact (hmin ⟨hu,huD⟩).trans huS

def equalityValue (d : ℝ) : ℝ := sInf (K.Sigma '' {p:X→ℝ|Law p∧K.Delta p=d})
def FA (A : Finset X) (t : ℝ) : EReal := by
  classical
  exact if ({p:X→ℝ|K.ChamberFeasible A t p}:Set (X→ℝ)).Nonempty then
    (sInf (K.Sigma '' {p:X→ℝ|K.ChamberFeasible A t p}):ℝ)
    else ⊤

/-- Exact infimum and finite minimum identity as in equation (53), with
the value +∞ for infeasible chamber programs. -/
theorem frontier_minimum (d : ℝ) (hd : 0≤d)
    (hfeas : ∃ p:X→ℝ,Law p∧K.Delta p=d) :
    ∃ A:Finset X,(K.equalityValue d:EReal)=K.FA A (d/2) ∧
      ∀ B:Finset X,K.FA A (d/2)≤K.FA B (d/2) := by
  obtain ⟨A,p,hp,hD,hA,hmin,hall⟩:=K.exact_frontier d hd hfeas
  have hEq : K.equalityValue d=K.Sigma p := by
    unfold equalityValue
    have hglb : IsGLB (K.Sigma '' {p:X→ℝ | Law p∧K.Delta p=d}) (K.Sigma p) := by
      refine ⟨?_,?_⟩
      · rintro x ⟨q,hq,rfl⟩; exact hmin q hq.1 hq.2
      · intro c hc; exact hc (mem_image_of_mem _ ⟨hp,hD⟩)
    exact hglb.csInf_eq ⟨_,mem_image_of_mem _ ⟨hp,hD⟩⟩
  have hFA : K.FA A (d/2)=(K.Sigma p:EReal) := by
    unfold FA
    rw [if_pos (show ({q:X→ℝ|K.ChamberFeasible A (d/2) q}:Set (X→ℝ)).Nonempty from ⟨p,hA⟩)]
    congr 1
    have hglb : IsGLB (K.Sigma '' {q:X→ℝ|K.ChamberFeasible A (d/2) q}) (K.Sigma p) := by
      refine ⟨?_,?_⟩
      · rintro x ⟨q,hq,rfl⟩; exact hall A q hq
      · intro c hc; exact hc (mem_image_of_mem _ hA)
    exact hglb.csInf_eq ⟨_,mem_image_of_mem _ hA⟩
  refine ⟨A,by rw [hEq,hFA],?_⟩
  intro B
  rw [hFA]
  unfold FA
  split
  · rename_i he
    apply EReal.coe_le_coe_iff.mpr
    apply le_csInf
    · exact he.image K.Sigma
    · rintro x ⟨q,hq,rfl⟩; exact hall B q hq
  · exact le_top

end FixedChannel
end TraceEntropy.Classical


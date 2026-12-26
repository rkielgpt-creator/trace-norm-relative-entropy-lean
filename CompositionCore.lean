module
public import TraceNormV2ExplicitProofAux
public import BinaryOptimizer
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic
@[expose] public section

open scoped BigOperators
open Set Filter Real
noncomputable section
namespace TraceEntropy.Composition

variable {S : Type*}

/-- The paper's two physical losses telescope because both maps fix the same
reference and use the same underlying distance and relative entropy.
These generic definitions permit direct instantiation by actual trace
distance-to-reference and entropy-to-reference. -/
def loss (d : S→ℝ) (F : S→S) (x : S) : ℝ := d x-d (F x)
def prod (e : S→ℝ) (F : S→S) (x : S) : ℝ := e x-e (F x)
def ratio (d e : S→ℝ) (F : S→S) (x : S) : ℝ := (loss d F x)^2/(2*prod e F x)
def values (d e : S→ℝ) (F : S→S) : Set ℝ :=
  insert 0 {r:ℝ|∃ x:S,0<prod e F x∧r=ratio d e F x}
def coeff (d e : S→ℝ) (F : S→S) : ℝ := sSup (values d e F)

def Envelope (d e : S→ℝ) (F : S→S) : Prop :=
  ∀ x,0≤prod e F x ∧ (loss d F x)^2≤2*prod e F x

theorem loss_telescope (d : S→ℝ) (F G : S→S) (x : S) :
    loss d (G∘F) x=loss d F x+loss d G (F x) := by
  unfold loss; simp [Function.comp_def] <;> ring
theorem prod_telescope (e : S→ℝ) (F G : S→S) (x : S) :
    prod e (G∘F) x=prod e F x+prod e G (F x) := by
  unfold prod; simp [Function.comp_def] <;> ring

theorem envelope_bdd (d e : S→ℝ) (F : S→S) (hF : Envelope d e F) :
    BddAbove (values d e F) := by
  refine ⟨1,?_⟩
  intro r hr
  rcases hr with hr|⟨x,hx,rfl⟩
  · rw [hr]; norm_num
  · unfold ratio
    exact (div_le_one (by positivity)).mpr (hF x).2

theorem coeff_nonneg (d e : S→ℝ) (F : S→S) (hF : Envelope d e F) :
    0≤coeff d e F := le_csSup (envelope_bdd d e F hF) (mem_insert _ _)

theorem coeff_le_one (d e : S→ℝ) (F : S→S) (hF : Envelope d e F) :
    coeff d e F≤1 := by
  apply csSup_le ⟨0,mem_insert _ _⟩
  intro r hr
  rcases hr with hr|⟨x,hx,rfl⟩
  · rw [hr]; norm_num
  · unfold ratio
    exact (div_le_one (by positivity)).mpr (hF x).2

theorem loss_le_coeff (d e : S→ℝ) (F : S→S) (hF : Envelope d e F) (x : S) :
    (loss d F x)^2≤2*coeff d e F*prod e F x := by
  by_cases hz : prod e F x=0
  · rw [hz,mul_zero]
    simpa [hz] using (hF x).2
  · have hp : 0<prod e F x := lt_of_le_of_ne (hF x).1 (Ne.symm hz)
    have h := le_csSup (envelope_bdd d e F hF) (show ratio d e F x∈values d e F from Or.inr ⟨x,hp,rfl⟩)
    unfold ratio at h
    have hh := (div_le_iff₀ (by positivity)).mp h
    unfold coeff
    convert hh using 1 <;> ring

/-- Weighted Cauchy–Schwarz when a denominator may vanish. -/
theorem weighted_loss_sum (a b A B c₁ c₂ : ℝ)
    (hA:0≤A) (hB:0≤B) (hc₁:0≤c₁) (hc₂:0≤c₂)
    (ha:a^2≤2*c₁*A) (hb:b^2≤2*c₂*B) :
    (a+b)^2≤2*(c₁+c₂)*(A+B) := by
  have h1 : |a|≤Real.sqrt (2*c₁*A) := by
    apply (sq_le_sq₀ (abs_nonneg a) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt (by positivity : 0≤2*c₁*A)]
    exact ha
  have h2 : |b|≤Real.sqrt (2*c₂*B) := by
    apply (sq_le_sq₀ (abs_nonneg b) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt (by positivity : 0≤2*c₂*B)]
    exact hb
  have hsum : |a+b|≤Real.sqrt (2*c₁*A)+Real.sqrt (2*c₂*B) :=
    (abs_add_le a b).trans (add_le_add h1 h2)
  have hp := pow_le_pow_left₀ (abs_nonneg (a+b)) hsum 2
  rw [sq_abs] at hp
  have hC : (Real.sqrt (2*c₁*A)+Real.sqrt (2*c₂*B))^2≤2*(c₁+c₂)*(A+B) := by
    rw [show 2*c₁*A=c₁*(2*A) by ring,show 2*c₂*B=c₂*(2*B) by ring,
      Real.sqrt_mul hc₁,Real.sqrt_mul hc₂]
    let x:=Real.sqrt c₁
    let y:=Real.sqrt c₂
    let u:=Real.sqrt (2*A)
    let v:=Real.sqrt (2*B)
    change (x*u+y*v)^2≤2*(c₁+c₂)*(A+B)
    have hId : (x^2+y^2)*(u^2+v^2)-(x*u+y*v)^2=(x*v-y*u)^2 := by ring
    calc
      _ ≤ (x^2+y^2)*(u^2+v^2) := by
        apply sub_nonneg.mp
        rw [hId]
        exact sq_nonneg _
      _ = _ := by
        dsimp [x,y,u,v]
        rw [Real.sq_sqrt hc₁,Real.sq_sqrt hc₂,
          Real.sq_sqrt (show 0≤2*A by positivity),Real.sq_sqrt (show 0≤2*B by positivity)]
        ring
  exact hp.trans hC

/-- Composition bound, Equation (69). The universal envelope is the preceding
proved quantum-envelope result, not an assumption about a new coefficient. -/
theorem coefficient_composition (d e : S→ℝ) (F G : S→S)
    (hF : Envelope d e F) (hG : Envelope d e G) (hGF : Envelope d e (G∘F)) :
    coeff d e (G∘F)≤min 1 (coeff d e F+coeff d e G) := by
  apply le_min (coeff_le_one d e _ hGF)
  apply csSup_le ⟨0,mem_insert _ _⟩
  intro r hr
  rcases hr with hr|⟨x,hx,rfl⟩
  · rw [hr]
    exact add_nonneg (coeff_nonneg d e F hF) (coeff_nonneg d e G hG)
  · unfold ratio
    apply (div_le_iff₀ (by positivity)).2
    rw [loss_telescope,prod_telescope]
    nlinarith [weighted_loss_sum (loss d F x) (loss d G (F x)) (prod e F x) (prod e G (F x))
      (coeff d e F) (coeff d e G) (hF x).1 (hG (F x)).1
      (coeff_nonneg d e F hF) (coeff_nonneg d e G hG)
      (loss_le_coeff d e F hF x) (loss_le_coeff d e G hG (F x))]

/-- Explicit coefficient function for the unital qubit least singular value. -/
def c (s:ℝ) : ℝ := (1-s)/(1+s)

theorem c_antitone (a b : ℝ) (ha : 0≤a) (hb : a≤b) : c b≤c a := by
  unfold c
  have hb0 : 0≤b := ha.trans hb
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

theorem c_product (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    c (a*b)=(c a+c b)/(1+c a*c b) := by
  unfold c
  have hA : 0<1+a := by linarith
  have hB : 0<1+b := by linarith
  have hAB : 0<1+a*b := by positivity
  have hnum : (1-a)/(1+a)+(1-b)/(1+b)=(2*(1-a*b))/((1+a)*(1+b)) := by
    field_simp [hA.ne',hB.ne'] <;> ring
  have hden : 1+(1-a)/(1+a)*((1-b)/(1+b))=(2*(1+a*b))/((1+a)*(1+b)) := by
    field_simp [hA.ne',hB.ne'] <;> ring
  rw [hnum,hden,div_div_div_cancel_right₀ (mul_ne_zero hA.ne' hB.ne')]
  field_simp [hAB.ne'] <;> ring

theorem unital_composition_bound (a b r : ℝ) (ha : 0≤a) (hb : 0≤b) (hr : a*b≤r) :
    c r≤(c a+c b)/(1+c a*c b) := by
  rw [← c_product a b ha hb]
  exact c_antitone _ _ (mul_nonneg ha hb) hr

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def smin (T : V→ₗ[ℝ] V) : ℝ := sInf {r:ℝ|∃ v:V,‖v‖=1∧r=‖T v‖}

theorem smin_scale_lower (T : V→ₗ[ℝ] V) (hV : ∃ v:V,‖v‖=1) (v:V) :
    smin T*‖v‖≤‖T v‖ := by
  by_cases hz : v=0
  · simp [hz]
  have hnv : 0<‖v‖ := norm_pos_iff.mpr hz
  let w := (‖v‖)⁻¹ • v
  have hw : ‖w‖=1 := by unfold w; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hnv.le),inv_mul_cancel₀ hnv.ne']
  have hnn : BddBelow {r:ℝ|∃ v:V,‖v‖=1∧r=‖T v‖} := ⟨0,by rintro _ ⟨v,_,rfl⟩; exact norm_nonneg _⟩
  have hh : smin T≤‖T w‖ := csInf_le hnn ⟨w,hw,rfl⟩
  unfold w at hh
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hnv.le),inv_mul_eq_div] at hh
  exact (le_div_iff₀ hnv).mp hh

theorem smin_nonneg (T : V→ₗ[ℝ] V) (hV : ∃ v:V,‖v‖=1) : 0≤smin T := by
  have hne : ({r:ℝ|∃ v:V,‖v‖=1∧r=‖T v‖}).Nonempty := by
    obtain ⟨v,hv⟩:=hV
    exact ⟨_,⟨v,hv,rfl⟩⟩
  unfold smin
  apply le_csInf hne
  rintro _ ⟨w,_,rfl⟩
  exact norm_nonneg _

theorem smin_mul (T U : V→ₗ[ℝ] V) (hV : ∃ v:V,‖v‖=1) :
    smin T*smin U≤smin (T.comp U) := by
  have hne : ({r:ℝ|∃ v:V,‖v‖=1∧r=‖(T.comp U) v‖}).Nonempty := by
    obtain ⟨v,hv⟩:=hV
    exact ⟨_,⟨v,hv,rfl⟩⟩
  change smin T*smin U≤sInf {r:ℝ|∃ v:V,‖v‖=1∧r=‖(T.comp U) v‖}
  apply le_csInf hne
  rintro r ⟨w,hw,rfl⟩
  have hu:=smin_scale_lower U hV w
  rw [hw,mul_one] at hu
  exact (mul_le_mul_of_nonneg_left hu (smin_nonneg T hV)).trans
    (smin_scale_lower T hV (U w))

theorem unital_actual_bound (T U : V→ₗ[ℝ] V) (hV : ∃ v:V,‖v‖=1) :
    c (smin (T.comp U))≤(c (smin T)+c (smin U))/(1+c (smin T)*c (smin U)) :=
  unital_composition_bound _ _ _ (smin_nonneg T hV) (smin_nonneg U hV) (smin_mul T U hV)

end TraceEntropy.Composition


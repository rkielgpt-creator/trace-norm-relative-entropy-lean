module
public import TraceNormV2ExplicitProofAux
public import BinaryCalculus
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic
@[expose] public section

open scoped BigOperators Topology
open Set Filter Real
open TraceEntropy.Binary

noncomputable section
namespace TraceEntropy.Bloch

/-- The scalar entropy function in the paper's equation (11). -/
def φ (r : ℝ) : ℝ := ((1+r)*Real.log (1+r)+(1-r)*Real.log (1-r))/2

theorem φ_cont : Continuous φ := by
  unfold φ
  exact ((Real.continuous_mul_log.comp (by fun_prop)).add
    (Real.continuous_mul_log.comp (by fun_prop))).div_const 2

theorem φ_even (r : ℝ) : φ (-r)=φ r := by unfold φ; ring_nf
theorem φ_abs (r : ℝ) : φ |r|=φ r := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,φ_even]
theorem φ_zero : φ 0=0 := by norm_num [φ]
theorem φ_one : φ 1=Real.log 2 := by norm_num [φ]

theorem φ_deriv (r : ℝ) (hr : r∈Ioo (-1:ℝ) 1) : HasDerivAt φ (Real.artanh r) r := by
  have h1 := ar_deriv 1 1 1 r (by linarith [hr.1] : (1:ℝ)+1*r≠0)
  have h2 := ar_deriv 1 (-1) 1 r (by linarith [hr.2] : (1:ℝ)+(-1)*r≠0)
  have h := (h1.add h2).div_const 2
  have he : Real.artanh r=(Real.log (1+r)-Real.log (1-r))/2 := by
    rw [Real.artanh_eq_half_log ⟨hr.1.le,hr.2.le⟩,
      Real.log_div (by linarith [hr.1]) (by linarith [hr.2])]
    ring
  rw [he]
  convert h using 1
  · funext x; simp [φ,ar,rel]; ring
  · simp [ar1]; ring

theorem artanh_deriv (r : ℝ) (hr : r∈Ioo (-1:ℝ) 1) :
    HasDerivAt Real.artanh (1/(1-r^2)) r := by
  have h1 : 0<1+r := by linarith [hr.1]
  have h2 : 0<1-r := by linarith [hr.2]
  have ha := (Real.hasDerivAt_log h1.ne').comp r ((hasDerivAt_const r (1:ℝ)).add (hasDerivAt_id r))
  have hb := (Real.hasDerivAt_log h2.ne').comp r ((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r))
  have h := (ha.sub hb).div_const 2
  have he : Real.artanh =ᶠ[𝓝 r] (fun x:ℝ=>(Real.log (1+x)-Real.log (1-x))/2) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    rw [Real.artanh_eq_half_log ⟨hx.1.le,hx.2.le⟩,
      Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
    ring
  have hh : 1-r^2≠0 := by nlinarith [mul_pos h1 h2]
  have hd : HasDerivAt (fun x:ℝ=>(Real.log (1+x)-Real.log (1-x))/2) (1/(1-r^2)) r := by
    convert h using 1
    · funext x; simp [Function.comp_def]
    · norm_num
      field_simp [h1.ne',h2.ne',hh] <;> ring
  exact hd.congr_of_eventuallyEq he

theorem artanh_ge (r : ℝ) (hr : r∈Ico (0:ℝ) 1) : r≤Real.artanh r := by
  have hs : Icc (0:ℝ) r ⊆ Ioo (-1:ℝ) 1 := fun x hx=>
    ⟨by linarith [hx.1],lt_of_le_of_lt hx.2 hr.2⟩
  let f := fun x:ℝ=>Real.artanh x-x
  have hc : ContinuousOn f (Icc 0 r) := by
    intro x hx
    exact ((artanh_deriv x (hs hx)).sub (hasDerivAt_id x)).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hc
    · intro x hx
      exact ((artanh_deriv x (hs (interior_subset hx))).sub (hasDerivAt_id x)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h := hs (interior_subset hx)
      have hd : deriv f x=1/(1-x^2)-1 := by
        have hf:f=Real.artanh-id:=by funext y; rfl
        rw [hf]
        exact ((artanh_deriv x h).sub (hasDerivAt_id x)).deriv
      rw [hd]
      have hpos : 0<1-x^2 := by nlinarith [mul_pos (show 0<1+x by linarith [h.1]) (show 0<1-x by linarith [h.2])]
      apply sub_nonneg.mpr
      apply (le_div_iff₀ hpos).2
      nlinarith
  have hh := hmono (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1) hr.1
  dsimp [f] at hh
  simpa using hh

theorem artanh_lt_rational (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) :
    Real.artanh r<r/(1-r^2) := by
  let f := fun x:ℝ=>x/(1-x^2)-Real.artanh x
  have hs : Icc (0:ℝ) r⊆Ioo (-1:ℝ) 1 := fun x hx=>⟨by linarith [hx.1],lt_of_le_of_lt hx.2 hr.2⟩
  have hd (x : ℝ) (hx : x∈Icc 0 r) : HasDerivAt f (2*x^2/(1-x^2)^2) x := by
    have hx' := hs hx
    have hp : 0<1-x^2 := by nlinarith [mul_pos (show 0<1+x by linarith [hx'.1]) (show 0<1-x by linarith [hx'.2])]
    have h := ((hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)) hp.ne').sub (artanh_deriv x hx')
    convert h using 1
    · funext t; simp [f,id]
    · simp [id]
      field_simp [hp.ne'] <;> ring
  have hm : StrictMonoOn f (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r) (fun x hx=>(hd x hx).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x ⟨hx.1.le,hx.2.le⟩).deriv]
    have hpos : 0<1-x^2 := by nlinarith [mul_pos (show 0<1+x by linarith [hx.1]) (show 0<1-x by linarith [hx.2,hr.2])]
    have hxpos:0<x:=hx.1
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hxpos)) (sq_pos_of_pos hpos)
  have hh := hm (left_mem_Icc.mpr hr.1.le) (right_mem_Icc.mpr hr.1.le) hr.1
  dsimp [f] at hh
  simpa using hh

theorem artanh_ratio_monotone : MonotoneOn (fun r:ℝ=>Real.artanh r/r) (Ioo (0:ℝ) 1) := by
  have hd (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) :
      HasDerivAt (fun x:ℝ=>Real.artanh x/x) ((r/(1-r^2)-Real.artanh r)/r^2) r := by
    have h := (artanh_deriv r ⟨by linarith [hr.1],hr.2⟩).div (hasDerivAt_id r) hr.1.ne'
    convert h using 1
    · funext t; rfl
    · simp [id]; ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact div_nonneg (sub_nonneg.mpr (artanh_lt_rational x hx').le) (sq_nonneg x)

theorem φ_strictMono : StrictMonoOn φ (Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) φ_cont.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(φ_deriv x ⟨by linarith [hx.1],hx.2⟩).deriv]
  exact Real.artanh_pos hx

theorem φ_quadratic_increment (r t : ℝ) (hr : r∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) r) :
    (r^2-t^2)/2≤φ r-φ t := by
  let f:=fun x:ℝ=>φ x-x^2/2
  have hm : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (φ_cont.sub (continuous_id.pow 2 |>.div_const 2)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact ((φ_deriv x ⟨by linarith [hx.1],hx.2⟩).differentiableAt.sub
        ((differentiableAt_id.pow 2).div_const 2)).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h := (φ_deriv x ⟨by linarith [hx.1],hx.2⟩).sub ((hasDerivAt_id x).pow 2 |>.div_const 2)
      have hd : HasDerivAt f (Real.artanh x-x) x := by
        convert h using 1
        · funext y; simp [f,id]
        · simp [id] <;> ring
      change 0≤deriv f x
      rw [hd.deriv]
      exact sub_nonneg.mpr (artanh_ge x ⟨hx.1.le,hx.2⟩)
  have hh := hm ⟨ht.1,ht.2.trans hr.2⟩ hr ht.2
  dsimp [f] at hh
  linarith

theorem φ_tangent_squared (s r : ℝ) (hs : s∈Ioo (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) :
    Real.artanh s/(2*s)*(r^2-s^2)≤φ r-φ s := by
  let c:=Real.artanh s/(2*s)
  let f:=fun x:ℝ=>φ x-c*x^2
  have hcont : Continuous f := φ_cont.sub (continuous_const.mul (continuous_id.pow 2))
  have hd (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
      HasDerivAt f (Real.artanh x-Real.artanh s/s*x) x := by
    have h:=(φ_deriv x ⟨by linarith [hx.1],hx.2⟩).sub (((hasDerivAt_id x).pow 2).const_mul c)
    convert h using 1
    · funext y; simp [f,id]
    · simp [id]
      dsimp [c]
      field_simp [hs.1.ne'] <;> ring
  have hL : AntitoneOn f (Icc 0 s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s) hcont.continuousOn
    · intro x hx; rw [interior_Icc] at hx
      exact (hd x ⟨hx.1,hx.2.trans hs.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hd x ⟨hx.1,hx.2.trans hs.2⟩).deriv]
      have hh := artanh_ratio_monotone ⟨hx.1,hx.2.trans hs.2⟩ hs hx.2.le
      have hmul := mul_le_mul_of_nonneg_right hh hx.1.le
      rw [div_mul_cancel₀ _ hx.1.ne'] at hmul
      linarith
  have hR : MonotoneOn f (Icc s 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s 1) hcont.continuousOn
    · intro x hx; rw [interior_Icc] at hx
      exact (hd x ⟨hs.1.trans hx.1,hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hp : 0<x := hs.1.trans hx.1
      rw [(hd x ⟨hp,hx.2⟩).deriv]
      have hh := artanh_ratio_monotone hs ⟨hp,hx.2⟩ hx.1.le
      have hmul := mul_le_mul_of_nonneg_right hh hp.le
      rw [div_mul_cancel₀ _ hp.ne'] at hmul
      linarith
  have he : f s≤f r := by
    rcases le_total r s with hl|hg
    · exact hL ⟨hr.1,hl⟩ (right_mem_Icc.mpr hs.1.le) hl
    · exact hR (left_mem_Icc.mpr hs.2.le) ⟨hg,hr.2⟩ hg
  dsimp [f,c] at he
  nlinarith

theorem tanh_mem (h : ℝ) (hh : 0<h) : Real.tanh h∈Ioo (0:ℝ) 1 := by
  refine ⟨?_,Real.tanh_lt_one h⟩
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (add_pos (Real.exp_pos _) (Real.exp_pos _))

def halfDisk : Set (ℝ×ℝ) := {w | 0≤w.1 ∧ w.1^2+w.2^2≤1}
def radius (w : ℝ×ℝ) : ℝ := Real.sqrt (w.1^2+w.2^2)
def refDistance (s : ℝ) (w : ℝ×ℝ) : ℝ := Real.sqrt (w.1^2+(s-w.2)^2)
def relEntropy (h : ℝ) (w : ℝ×ℝ) : ℝ :=
  φ (radius w)-φ (Real.tanh h)-h*(w.2-Real.tanh h)

theorem radius_mem (w : ℝ×ℝ) (hw : w∈halfDisk) : radius w∈Icc (0:ℝ) 1 := by
  unfold radius
  exact ⟨Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using hw.2⟩⟩

theorem refDistance_sq (s : ℝ) (w : ℝ×ℝ) : (refDistance s w)^2=w.1^2+(s-w.2)^2 :=
  Real.sq_sqrt (by positivity)

theorem reset_bound (h : ℝ) (hh : 0<h) (w : ℝ×ℝ) (hw : w∈halfDisk) :
    h/(2*Real.tanh h)*(refDistance (Real.tanh h) w)^2≤relEntropy h w := by
  have hs:=tanh_mem h hh
  have hr := radius_mem w hw
  have hh' := φ_tangent_squared (Real.tanh h) (radius w) hs hr
  rw [Real.artanh_tanh] at hh'
  unfold relEntropy
  rw [refDistance_sq]
  have hrad : (radius w)^2=w.1^2+w.2^2 := Real.sq_sqrt (by positivity)
  rw [hrad] at hh'
  have he : h/(2*Real.tanh h)*(w.1^2+(Real.tanh h-w.2)^2)=
      h/(2*Real.tanh h)*(w.1^2+w.2^2-(Real.tanh h)^2)-h*(w.2-Real.tanh h) := by
    field_simp [hs.1.ne'] <;> ring
  linarith

def resetRatio (h : ℝ) (w : ℝ×ℝ) : ℝ := (refDistance (Real.tanh h) w)^2/(2*relEntropy h w)

def resetCoefficient (h : ℝ) : ℝ := sSup {v:ℝ|∃ w∈halfDisk,0<relEntropy h w∧v=resetRatio h w}

theorem reset_coefficient (h : ℝ) (hh : 0<h) : resetCoefficient h=Real.tanh h/h := by
  have hs:=tanh_mem h hh
  have hs0:0<Real.tanh h:=hs.1
  have hs1:Real.tanh h<1:=hs.2
  let w : ℝ×ℝ := (Real.tanh h,0)
  have hw : w∈halfDisk := by
    refine ⟨hs.1.le,?_⟩
    dsimp [w]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2.le) (show 0≤1+Real.tanh h by positivity)]
  have hrad : radius w=Real.tanh h := by simp [w,radius,Real.sqrt_sq_eq_abs,abs_of_pos hs.1]
  have he : relEntropy h w=h*Real.tanh h := by unfold relEntropy; rw [hrad]; dsimp [w]; ring
  have hp : 0<relEntropy h w := by rw [he]; positivity
  have hratio : resetRatio h w=Real.tanh h/h := by
    unfold resetRatio
    rw [refDistance_sq,he]
    dsimp [w]; field_simp [hh.ne',hs.1.ne'] <;> ring
  have hL : IsLUB {v:ℝ|∃ w∈halfDisk,0<relEntropy h w∧v=resetRatio h w} (Real.tanh h/h) := by
    refine ⟨?_,?_⟩
    · rintro v ⟨u,hu,hp',rfl⟩
      have hb := reset_bound h hh u hu
      unfold resetRatio
      apply (div_le_div_iff₀ (by positivity) hh).2
      have hm := mul_le_mul_of_nonneg_left hb (show 0≤2*Real.tanh h by positivity)
      have heq : 2*Real.tanh h*(h/(2*Real.tanh h)*(refDistance (Real.tanh h) u)^2)
            =h*(refDistance (Real.tanh h) u)^2 := by field_simp [hs.1.ne'] <;> ring
      rw [heq] at hm
      nlinarith
    · intro c hc
      exact hc ⟨w,hw,hp,hratio.symm⟩
  unfold resetCoefficient
  exact hL.csSup_eq ⟨_,⟨w,hw,hp,hratio.symm⟩⟩

end TraceEntropy.Bloch


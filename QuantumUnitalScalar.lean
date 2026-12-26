module
public import TraceNormV2ExplicitProofAux
public import BlochCore
public import Mathlib.Analysis.Calculus.LHopital
@[expose] public section

open Set Filter Real
open scoped Topology
noncomputable section
namespace TraceEntropy.Quantum
open TraceEntropy.Bloch

/-- The strict version of the paper's quadratic entropy estimate, valid
even at the pure-state endpoint r=1. -/
theorem artanh_strict_gt (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) : r<Real.artanh r := by
  let f:=fun x:ℝ=>Real.artanh x-x
  have hs : Icc (0:ℝ) r ⊆ Ioo (-1:ℝ) 1 := fun x hx=>
    ⟨by linarith [hx.1],hx.2.trans_lt hr.2⟩
  have hm : StrictMonoOn f (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r)
    · intro x hx; exact ((artanh_deriv x (hs hx)).sub (hasDerivAt_id x)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hf:f=Real.artanh-id:=by funext y; rfl
      rw [hf,((artanh_deriv x (hs ⟨hx.1.le,hx.2.le⟩)).sub (hasDerivAt_id x)).deriv]
      have hp : 0<1-x^2 := by nlinarith [mul_pos (show 0<1+x by linarith [hx.1]) (show 0<1-x by linarith [hx.2,hr.2])]
      apply sub_pos.mpr
      apply (lt_div_iff₀ hp).2
      nlinarith [sq_pos_of_pos hx.1]
  have hh := hm (left_mem_Icc.mpr hr.1.le) (right_mem_Icc.mpr hr.1.le) hr.1
  simpa [f] using hh

theorem phi_strict_increment (r t : ℝ) (hr : r∈Icc (0:ℝ) 1)
    (ht : t∈Ico (0:ℝ) r) : (r^2-t^2)/2<φ r-φ t := by
  let f:=fun x:ℝ=>φ x-x^2/2
  have hm : StrictMonoOn f (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (φ_cont.sub (continuous_id.pow 2 |>.div_const 2)).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    have hd := (φ_deriv x ⟨by linarith [hx.1],hx.2⟩).sub ((hasDerivAt_id x).pow 2 |>.div_const 2)
    have he : HasDerivAt f (Real.artanh x-x) x := by
      convert hd using 1
      · funext y; simp [f,id]
      · simp [id] <;> ring
    change 0<deriv f x
    rw [he.deriv]
    exact sub_pos.mpr (artanh_strict_gt x hx)
  have hh:=hm ⟨ht.1,ht.2.le.trans hr.2⟩ hr ht.2
  dsimp [f] at hh
  linarith

/-- Exact second-order local entropy, via derivative and L'Hôpital twice.
This avoids an assumed Taylor expansion of the entropy quotient. -/
theorem artanh_ratio_limit :
    Tendsto (fun r:ℝ=>Real.artanh r/r) (𝓝[>] 0) (𝓝 1) := by
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) (by norm_num : (0:ℝ)<1)
    (f':=fun r=>1/(1-r^2)) (g':=fun _=>1)
  · intro r hr; exact artanh_deriv r ⟨by linarith [hr.1],hr.2⟩
  · intro r hr; exact hasDerivAt_id r
  · intro r hr; norm_num
  · have h:= (artanh_deriv 0 (by norm_num : (0:ℝ)∈Ioo (-1) 1)).continuousAt.tendsto
    simpa using tendsto_nhdsWithin_of_tendsto_nhds h
  · exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  · have hc:ContinuousAt (fun r:ℝ=>1/(1-r^2)) 0 := by fun_prop (disch := norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

theorem phi_quadratic_limit :
    Tendsto (fun r:ℝ=>φ r/r^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) (by norm_num : (0:ℝ)<1)
    (f':=Real.artanh) (g':=fun r=>2*r)
  · intro r hr; exact φ_deriv r ⟨by linarith [hr.1],hr.2⟩
  · intro r hr
    convert (hasDerivAt_id r).pow 2 using 1
    · funext x; rfl
    · simp [id] <;> ring
  · intro r hr
    exact mul_ne_zero (by norm_num) hr.1.ne'
  · have hφ : Tendsto φ (𝓝 (0:ℝ)) (𝓝 (φ 0)):=φ_cont.continuousAt.tendsto
    simpa [φ_zero] using hφ.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · have hi : Tendsto (fun r:ℝ=>r) (𝓝 (0:ℝ)) (𝓝 0):=tendsto_id
    simpa using (hi.pow 2).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · have h:=artanh_ratio_limit.div_const 2
    convert h using 1
    funext r
    by_cases hr:r=0
    · simp [hr]
    · field_simp [hr] <;> ring

def unitalRatio (q r:ℝ) : ℝ := (r*(1-q))^2/(2*(φ r-φ (q*r)))
def singularFormula (s:ℝ) : ℝ := (1-s)/(1+s)

theorem singularFormula_antitone : AntitoneOn singularFormula (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  unfold singularFormula
  apply (div_le_div_iff₀ (by linarith [hb.1]) (by linarith [ha.1])).2
  nlinarith

theorem unitalRatio_strict (q r:ℝ) (hq:q∈Ico (0:ℝ) 1) (hr:r∈Ioc (0:ℝ) 1) :
    0<φ r-φ (q*r) ∧ unitalRatio q r<singularFormula q := by
  have ht : q*r∈Ico (0:ℝ) r:=⟨mul_nonneg hq.1 hr.1.le,by nlinarith [mul_pos (sub_pos.mpr hq.2) hr.1]⟩
  have hh:=phi_strict_increment r (q*r) ⟨hr.1.le,hr.2⟩ ht
  have hp:0<r^2-(q*r)^2 := by
    nlinarith [mul_pos (sub_pos.mpr ht.2) (add_pos_of_pos_of_nonneg hr.1 (mul_nonneg hq.1 hr.1.le))]
  have hProd:0<φ r-φ (q*r):=by linarith
  refine ⟨hProd,?_⟩
  unfold unitalRatio singularFormula
  apply (div_lt_div_iff₀ (by positivity) (by linarith [hq.1])).2
  have H:=mul_lt_mul_of_pos_right hh (sub_pos.mpr hq.2)
  nlinarith

theorem unitalRatio_limit (q:ℝ) (hq:q∈Ico (0:ℝ) 1) :
    Tendsto (unitalRatio q) (𝓝[>] 0) (𝓝 (singularFormula q)) := by
  have hφ:=phi_quadratic_limit
  have hqφ : Tendsto (fun r:ℝ=>φ (q*r)/r^2) (𝓝[>] 0) (𝓝 (q^2/2)) := by
    rcases eq_or_lt_of_le hq.1 with hzero|hpos
    · subst q; simp [φ_zero]
    · have harg : Tendsto (fun r:ℝ=>q*r) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.2
        refine ⟨?_,?_⟩
        · have hi:Tendsto (fun r:ℝ=>r) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
          have hc:Tendsto (fun _:ℝ=>q) (𝓝[>] (0:ℝ)) (𝓝 q):=tendsto_const_nhds
          simpa using hc.mul hi
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact mul_pos hpos hr
      have H:=(hφ.comp harg).const_mul (q^2)
      rw [show q^2/2=q^2*(1/2) by ring]
      apply H.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hrp:0<r:=hr
      change q^2*(φ (q*r)/(q*r)^2)=φ (q*r)/r^2
      field_simp [hpos.ne',hrp.ne'] <;> ring
  have hd : 1-q^2≠0 := by nlinarith [mul_pos (sub_pos.mpr hq.2) (show 0<1+q by linarith [hq.1])]
  have hne:(2:ℝ)*(1/2-q^2/2)≠0:=by convert hd using 1 <;> ring
  have hden:Tendsto (fun r:ℝ=>2*(φ r/r^2-φ (q*r)/r^2)) (𝓝[>] 0) (𝓝 (2*(1/2-q^2/2))) :=
    (hφ.sub hqφ).const_mul 2
  have H:Tendsto (fun r:ℝ=>(1-q)^2/(2*(φ r/r^2-φ (q*r)/r^2))) (𝓝[>] 0)
      (𝓝 ((1-q)^2/(2*(1/2-q^2/2)))):=tendsto_const_nhds.div hden hne
  have Hlim : (1-q)^2/(2*(1/2-q^2/2))=singularFormula q := by
    unfold singularFormula
    field_simp [hne,hd,show 1+q≠0 by linarith [hq.1]] <;> ring
  rw [← Hlim]
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with r hr
  have hProd:0<φ r-φ (q*r):=(unitalRatio_strict q r hq ⟨hr.1,hr.2.le⟩).1
  unfold unitalRatio
  field_simp [hr.1.ne',hProd.ne'] <;> ring

end TraceEntropy.Quantum

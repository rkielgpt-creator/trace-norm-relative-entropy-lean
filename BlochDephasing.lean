module
public import TraceNormV2ExplicitProofAux
public import BlochMatrix
@[expose] public section

open scoped BigOperators Topology
open Set Filter Real

noncomputable section
namespace TraceEntropy.Bloch

def outZ (h ε z : ℝ) : ℝ := (1-ε)*z+ε*Real.tanh h
def cohLoss (s : ℝ) (w : ℝ×ℝ) : ℝ :=
  refDistance s w-|s-w.2|
def popLoss (s ε z : ℝ) : ℝ := ε*|s-z|
def loss (h ε : ℝ) (w : ℝ×ℝ) : ℝ :=
  refDistance (Real.tanh h) w-(1-ε)*|Real.tanh h-w.2|
def cohDef (w : ℝ×ℝ) : ℝ := φ (radius w)-φ |w.2|
def popDef (h ε z : ℝ) : ℝ :=
  φ z-φ (outZ h ε z)+h*ε*(Real.tanh h-z)
def production (h ε : ℝ) (w : ℝ×ℝ) : ℝ :=
  φ (radius w)-φ (outZ h ε w.2)+h*ε*(Real.tanh h-w.2)
def ratio (h ε : ℝ) (w : ℝ×ℝ) : ℝ := (loss h ε w)^2/(2*production h ε w)
def LambdaCoefficient (h ε : ℝ) : ℝ :=
  sSup (insert 0 {v:ℝ|∃ w∈halfDisk,0<production h ε w∧v=ratio h ε w})

theorem loss_split (h ε : ℝ) (w : ℝ×ℝ) :
    loss h ε w=cohLoss (Real.tanh h) w+popLoss (Real.tanh h) ε w.2 := by unfold loss cohLoss popLoss; ring
theorem production_split (h ε : ℝ) (w : ℝ×ℝ) :
    production h ε w=cohDef w+popDef h ε w.2 := by unfold production cohDef popDef; rw [φ_abs]; ring

/-- The scalar production is exactly the difference of physical matrix
relative entropies, not an independent definition of quantum loss. -/
theorem actual_production (h ε u v z : ℝ) (hh : 0<h) :
    quantumRelEntropy h u v z-quantumRelEntropy h 0 0 (outZ h ε z) =
      production h ε (Real.sqrt (u^2+v^2),z) := by
  rw [quantumRelEntropy_formula h u v z hh,quantumRelEntropy_formula h 0 0 _ hh]
  unfold production radius
  simp only [Prod.fst,Prod.snd]
  rw [Real.sq_sqrt (by positivity : 0≤u^2+v^2)]
  simp [Real.sqrt_sq_eq_abs,φ_abs]
  unfold outZ
  ring

theorem actual_trace_loss (h ε u v z : ℝ) (hε : ε∈Icc (0:ℝ) 1) :
    hermitianTraceNorm (ρ u v z-τ h) ((ρ_hermitian u v z).sub (ρ_hermitian 0 0 (Real.tanh h))) -
    hermitianTraceNorm (ρ 0 0 (outZ h ε z)-τ h)
      ((ρ_hermitian 0 0 (outZ h ε z)).sub (ρ_hermitian 0 0 (Real.tanh h))) =
      loss h ε (Real.sqrt (u^2+v^2),z) := by
  unfold τ
  rw [traceNorm_difference,traceNorm_difference]
  unfold loss refDistance
  simp [Real.sq_sqrt (by positivity : 0≤u^2+v^2),Real.sqrt_sq_eq_abs]
  have he : outZ h ε z-Real.tanh h=(1-ε)*(z-Real.tanh h) := by unfold outZ; ring
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hε.2),abs_sub_comm z (Real.tanh h)]
  congr 1
  ring_nf

theorem φ_convex : ConvexOn ℝ (Icc (-1:ℝ) 1) φ := by
  apply convexOn_of_deriv2_nonneg (convex_Icc (-1) 1) φ_cont.continuousOn
  · intro x hx; rw [interior_Icc] at hx
    exact (φ_deriv x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hh := (artanh_deriv x hx).congr_of_eventuallyEq (show deriv φ =ᶠ[𝓝 x] Real.artanh from by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (φ_deriv y hy).deriv)
    exact hh.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hh := (artanh_deriv x hx).congr_of_eventuallyEq (show deriv φ =ᶠ[𝓝 x] Real.artanh from by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (φ_deriv y hy).deriv)
    change 0≤deriv (deriv φ) x
    rw [hh.deriv]
    have hp:0<1-x^2:=by nlinarith [mul_pos (show 0<1+x by linarith [hx.1]) (show 0<1-x by linarith [hx.2])]
    exact div_nonneg (by norm_num) hp.le

theorem z_mem (w : ℝ×ℝ) (hw : w∈halfDisk) : w.2∈Icc (-1:ℝ) 1 := by
  constructor <;> nlinarith [sq_nonneg w.1,hw.2]

theorem cohDef_lower (w : ℝ×ℝ) (hw : w∈halfDisk) : w.1^2/2≤cohDef w := by
  have hr := radius_mem w hw
  have hR : (radius w)^2=w.1^2+w.2^2 := Real.sq_sqrt (by positivity)
  have ha : |w.2|≤radius w := by
    nlinarith [sq_abs w.2,hr.1,abs_nonneg w.2]
  have hh:=φ_quadratic_increment (radius w) |w.2| hr ⟨abs_nonneg _,ha⟩
  rw [hR,sq_abs] at hh
  unfold cohDef
  linarith

theorem cohLoss_bounds (s : ℝ) (w : ℝ×ℝ) (hw : w∈halfDisk) :
    0≤cohLoss s w ∧ (cohLoss s w)^2≤w.1^2 := by
  have hR := refDistance_sq s w
  have hn : 0≤refDistance s w := Real.sqrt_nonneg _
  have ha : |s-w.2|≤refDistance s w := by
    nlinarith [sq_abs (s-w.2),abs_nonneg (s-w.2),sq_nonneg w.1]
  unfold cohLoss
  refine ⟨sub_nonneg.mpr ha,?_⟩
  nlinarith [sq_abs (s-w.2),mul_nonneg (abs_nonneg (s-w.2)) (sub_nonneg.mpr ha)]

theorem popDef_lower (h ε z : ℝ) (hh : 0<h) (he : ε∈Icc (0:ℝ) 1) (hz : z∈Icc (-1:ℝ) 1) :
    ε*(Real.tanh h-z)^2/2≤popDef h ε z := by
  let s:=Real.tanh h
  have hs:=tanh_mem h hh
  have hs' : s∈Icc (-1:ℝ) 1 := ⟨by linarith [hs.1],hs.2.le⟩
  have hconv := φ_convex.2 hz hs' (sub_nonneg.mpr he.2) he.1 (by ring)
  simp only [smul_eq_mul] at hconv
  have hdiag : ((0:ℝ),z)∈halfDisk := by
    refine ⟨by norm_num,?_⟩
    simp only [Prod.fst,Prod.snd,zero_pow (by decide:2≠0),zero_add]
    nlinarith [mul_nonneg (show 0≤1-z by linarith [hz.2]) (show 0≤1+z by linarith [hz.1])]
  have hr := reset_bound h hh (0,z) hdiag
  unfold relEntropy radius at hr
  simp [refDistance_sq,Real.sqrt_sq_eq_abs,φ_abs] at hr
  have hge : s≤h := by
    have q:=artanh_ge s ⟨hs.1.le,hs.2⟩
    simpa [s,Real.artanh_tanh] using q
  have hr' : (s-z)^2/2≤φ z-φ s+h*(s-z) := by
    have hg : (1:ℝ)≤h/s := (le_div_iff₀ hs.1).2 (by simpa using hge)
    have hmul := mul_le_mul_of_nonneg_right hg (show 0≤(s-z)^2/2 by positivity)
    have heq : h/s*((s-z)^2/2)=h/(2*s)*(s-z)^2 := by field_simp [hs.1.ne'] <;> ring
    rw [heq] at hmul
    dsimp [s] at *
    linarith
  have hmul := mul_le_mul_of_nonneg_left hr' he.1
  unfold popDef outZ
  dsimp [s] at *
  nlinarith

theorem all_loss_bound (h ε : ℝ) (hh : 0<h) (he : ε∈Icc (0:ℝ) 1) (w : ℝ×ℝ) (hw : w∈halfDisk) :
    0≤production h ε w ∧ (loss h ε w)^2≤2*(1+ε)*production h ε w := by
  have he0:0≤ε:=he.1
  have hc:=cohDef_lower w hw
  have hp:=popDef_lower h ε w.2 hh he (z_mem w hw)
  have hn := (cohLoss_bounds (Real.tanh h) w hw).1
  have hl := (cohLoss_bounds (Real.tanh h) w hw).2
  have hA : 0≤cohDef w := (by positivity : 0≤w.1^2/2).trans hc
  have hB : 0≤popDef h ε w.2 := (by positivity : 0≤ε*(Real.tanh h-w.2)^2/2).trans hp
  have hpl : (popLoss (Real.tanh h) ε w.2)^2≤2*ε*popDef h ε w.2 := by
    unfold popLoss
    rw [mul_pow,sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0≤2*ε by positivity)]
  have hcl : (cohLoss (Real.tanh h) w)^2≤2*cohDef w := by linarith
  have hxy : 0≤popLoss (Real.tanh h) ε w.2 := by unfold popLoss; positivity
  rw [loss_split,production_split]
  refine ⟨add_nonneg hA hB,?_⟩
  let a:=cohLoss (Real.tanh h) w
  let b:=popLoss (Real.tanh h) ε w.2
  let A:=cohDef w
  let B:=popDef h ε w.2
  have ha : a≤Real.sqrt (2*A) := by nlinarith [Real.sq_sqrt (by positivity : 0≤2*A),Real.sqrt_nonneg (2*A)]
  have hb : b≤Real.sqrt (2*ε*B) := by nlinarith [Real.sq_sqrt (by positivity : 0≤2*ε*B),Real.sqrt_nonneg (2*ε*B)]
  have heq : Real.sqrt (2*ε*B)=Real.sqrt ε*Real.sqrt (2*B) := by
    rw [show 2*ε*B=ε*(2*B) by ring,Real.sqrt_mul he.1]
  have hab : (a+b)^2≤(Real.sqrt (2*A)+Real.sqrt ε*Real.sqrt (2*B))^2 := by
    apply pow_le_pow_left₀ (add_nonneg hn hxy)
    rw [←heq]; linarith
  have hd : (Real.sqrt (2*A)+Real.sqrt ε*Real.sqrt (2*B))^2≤2*(1+ε)*(A+B) := by
    nlinarith [sq_nonneg (Real.sqrt ε*Real.sqrt (2*A)-Real.sqrt (2*B)),
      Real.sq_sqrt he.1,Real.sq_sqrt (show 0≤2*A by positivity),Real.sq_sqrt (show 0≤2*B by positivity)]
  exact hab.trans hd

theorem Lambda_bdd (h ε : ℝ) (hh : 0<h) (he : ε∈Icc (0:ℝ) 1) :
    BddAbove (insert 0 {v:ℝ|∃ w∈halfDisk,0<production h ε w∧v=ratio h ε w}) := by
  refine ⟨1+ε,?_⟩
  intro v hv
  rcases hv with he'|⟨w,hw,hp,rfl⟩
  · simpa [he'] using add_nonneg (show (0:ℝ)≤1 by norm_num) he.1
  · unfold ratio
    apply (div_le_iff₀ (by positivity)).2
    linarith [(all_loss_bound h ε hh he w hw).2]

theorem exp7_gt31 : 31<Real.exp 7 := by
  have h := Real.add_one_le_exp (7/3:ℝ)
  have hh : (10/3:ℝ)≤Real.exp (7/3) := by linarith
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10/3) hh 3
  rw [← Real.exp_nat_mul] at hc
  norm_num at hc
  linarith

theorem tanh_seven_half_gt : (15/16:ℝ)<Real.tanh (7/2) := by
  rw [Real.tanh_eq]
  apply (lt_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))).2
  have he : Real.exp (7/2:ℝ)>31*Real.exp (-(7/2:ℝ)) := by
    have h := mul_lt_mul_of_pos_right exp7_gt31 (Real.exp_pos (-(7/2:ℝ)))
    rw [← Real.exp_add,show (7:ℝ)+ -(7/2)=7/2 by ring] at h
    exact h
  linarith

/-- The actual exact pure Bloch witness in Theorem 8.1. -/
def finiteWitness : ℝ×ℝ := (Real.sqrt 31/16,15/16)

theorem finiteWitness_mem : finiteWitness∈halfDisk := by
  unfold finiteWitness halfDisk
  refine ⟨by positivity,?_⟩
  norm_num [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤31)]

theorem finite_loss_sq : (loss (7/2) (1/1000) finiteWitness)^2>65/768 := by
  let s:=Real.tanh (7/2)
  let d:=s-15/16
  let u:=Real.sqrt 31/16
  have hd : d∈Ioo (0:ℝ) (1/16) := ⟨by dsimp [d,s]; linarith [tanh_seven_half_gt],
    by dsimp [d,s]; linarith [Real.tanh_lt_one (7/2:ℝ)]⟩
  have hd0:0<d:=hd.1
  have hd1:d<1/16:=hd.2
  have hu : 0<u := by dsimp [u]; positivity
  have hu2 : u^2=31/256 := by dsimp [u]; rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤31)]; norm_num
  have hr : 0<Real.sqrt (u^2+d^2)+d := by positivity
  have hr' : 0<Real.sqrt (u^2+(1/16)^2)+1/16 := by positivity
  have hD : Real.sqrt (u^2+d^2)+d < Real.sqrt (u^2+(1/16)^2)+1/16 := by
    have hs : Real.sqrt (u^2+d^2)≤Real.sqrt (u^2+(1/16)^2) := Real.sqrt_le_sqrt (by nlinarith [hd.1,hd.2])
    linarith [hd.2]
  have hrat (x : ℝ) (hx : 0≤x) :
      Real.sqrt (u^2+x^2)-x=u^2/(Real.sqrt (u^2+x^2)+x) := by
    have hpos : 0<Real.sqrt (u^2+x^2)+x :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by positivity : 0<u^2+x^2)) hx
    apply (eq_div_iff hpos.ne').2
    nlinarith [Real.sq_sqrt (by positivity : 0≤u^2+x^2)]
  have hlt : Real.sqrt (u^2+(1/16)^2)-1/16 < Real.sqrt (u^2+d^2)-d := by
    rw [hrat _ (by norm_num),hrat _ hd.1.le]
    exact div_lt_div_of_pos_left (sq_pos_of_pos hu) hr hD
  have h2 : (41/29:ℝ)<Real.sqrt 2 := by
    have hh:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    nlinarith [Real.sqrt_nonneg 2]
  have heq : Real.sqrt (u^2+(1/16)^2)=Real.sqrt 2/4 := by
    rw [hu2]
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤31/256+(1/16)^2)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [heq] at hlt
  have hlow : (135/464:ℝ)<loss (7/2) (1/1000) finiteWitness := by
    unfold loss refDistance finiteWitness
    change 135/464<Real.sqrt (u^2+d^2)-(1-1/1000)*|d|
    rw [abs_of_pos hd.1]
    nlinarith [h2,hlt,hd.1]
  have hh : (135/464:ℝ)^2<(loss (7/2) (1/1000) finiteWitness)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hlow) (show 0<loss (7/2) (1/1000) finiteWitness+135/464 by linarith)]
  nlinarith

end TraceEntropy.Bloch


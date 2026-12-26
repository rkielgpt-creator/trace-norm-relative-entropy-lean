module
public import TraceNormV2ExplicitProofAux
public import BlochFinite
@[expose] public section

open Real Set Filter
open scoped Topology

noncomputable section
namespace TraceEntropy.Bloch

def coherenceQuotient (s : ℝ) (w : ℝ×ℝ) : ℝ :=
  if w.1=0 then 0 else (cohLoss s w)^2/(2*cohDef w)
def L (w : ℝ×ℝ) : ℝ := coherenceQuotient 1 w
def Lstar : ℝ := sSup (L '' halfDisk)

theorem cohDef_pos (w : ℝ×ℝ) (hw : w∈halfDisk) (hu : w.1≠0) :
    0<cohDef w := by
  exact (show 0<w.1^2/2 from by positivity).trans_le (cohDef_lower w hw)

theorem Q_bounds (s : ℝ) (w : ℝ×ℝ) (hw : w∈halfDisk) :
    0≤coherenceQuotient s w ∧ coherenceQuotient s w≤1 := by
  by_cases hu : w.1=0
  · simp [coherenceQuotient,hu]
  · have hp:=cohDef_pos w hw hu
    rw [coherenceQuotient,if_neg hu]
    refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
    linarith [(cohLoss_bounds s w hw).2,cohDef_lower w hw]

theorem φ_linear_lower (a r : ℝ) (ha : a∈Ioo (0:ℝ) 1)
    (hr : r∈Icc a 1) : Real.artanh a*(r-a)≤φ r-φ a := by
  let f:=fun x:ℝ=>φ x-Real.artanh a*x
  have hc : Continuous f:=φ_cont.sub (continuous_const.mul continuous_id)
  have hm : MonotoneOn f (Icc a 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a 1) hc.continuousOn
    · intro x hx; rw [interior_Icc] at hx
      exact ((φ_deriv x ⟨by linarith [ha.1,hx.1],hx.2⟩).sub
        ((hasDerivAt_id x).const_mul (Real.artanh a))).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hd:=(φ_deriv x ⟨by linarith [ha.1,hx.1],hx.2⟩).sub ((hasDerivAt_id x).const_mul (Real.artanh a))
      have hd' : HasDerivAt f (Real.artanh x - Real.artanh a * 1) x := by
        convert hd using 1
        funext y; rfl
      rw [hd'.deriv]
      simp
      exact Real.artanh_le_artanh (by linarith [ha.1]) hx.2 hx.1.le
  have hh := hm (left_mem_Icc.mpr ha.2.le) hr hr.1
  dsimp [f] at hh
  linarith

/-- Uniformly small near the remaining corner z=1, for every s. -/
theorem Q_corner_bound (s : ℝ) (w : ℝ×ℝ) (hw : w∈halfDisk)
    (hz : 0<w.2) (hzt : w.2<1) : coherenceQuotient s w≤1/Real.artanh w.2 := by
  have haz := Real.artanh_pos ⟨hz,hzt⟩
  by_cases hu : w.1=0
  · rw [coherenceQuotient,if_pos hu]; positivity
  have hcoh := cohDef_pos w hw hu
  have hr := radius_mem w hw
  have hr2 : (radius w)^2=w.1^2+w.2^2 := Real.sq_sqrt (by positivity)
  have hzr : w.2≤radius w := by nlinarith [hz,hr.1,sq_nonneg w.1]
  have hh := φ_linear_lower w.2 (radius w) ⟨hz,hzt⟩ ⟨hzr,hr.2⟩
  rw [coherenceQuotient,if_neg hu]
  apply (div_le_div_iff₀ (by positivity) haz).2
  have hm := mul_le_mul_of_nonneg_left hh (show 0≤radius w+w.2 from add_nonneg hr.1 hz.le)
  have he : Real.artanh w.2*((radius w-w.2)*(radius w+w.2))=Real.artanh w.2*w.1^2 := by
    rw [show (radius w-w.2)*(radius w+w.2)=(radius w)^2-w.2^2 by ring,hr2]; ring
  have hc : Real.artanh w.2*w.1^2≤(radius w+w.2)*cohDef w := by
    unfold cohDef; rw [abs_of_pos hz,←he]; nlinarith [hm]
  have hb := (cohLoss_bounds s w hw).2
  have hf := mul_le_mul_of_nonneg_right hb haz.le
  nlinarith [mul_le_mul_of_nonneg_right (show radius w+w.2≤2 by linarith [hr.2,hzt]) hcoh.le]

def denom (s : ℝ) (w : ℝ×ℝ) : ℝ := refDistance s w + |s-w.2|

theorem denom_pos_of_gap (s : ℝ) (w : ℝ×ℝ) (hd : 0 < |s-w.2|) : 0<denom s w :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hd

theorem Q_rationalized (s : ℝ) (w : ℝ×ℝ) (hw : w∈halfDisk)
    (hu : w.1≠0) (hd : 0<denom s w) :
    coherenceQuotient s w=(w.1^4/(2*cohDef w))/(denom s w)^2 := by
  have hp := cohDef_pos w hw hu
  have hrat : cohLoss s w=w.1^2/denom s w := by
    apply (eq_div_iff hd.ne').2
    unfold cohLoss denom
    nlinarith [refDistance_sq s w,sq_abs (s-w.2)]
  rw [coherenceQuotient,if_neg hu,hrat]
  field_simp [hp.ne',hd.ne'] <;> ring

theorem Q_away_bound (s : ℝ) (w : ℝ×ℝ) (hw : w∈halfDisk) (d : ℝ)
    (hd : 0<d) (hgap : d≤|s-w.2|) : coherenceQuotient s w≤w.1^2/d^2 := by
  by_cases hu : w.1=0
  · simp [coherenceQuotient,hu]
  have hp:=cohDef_pos w hw hu
  have hd' : 0<denom s w := denom_pos_of_gap s w (hd.trans_le hgap)
  have hc := cohDef_lower w hw
  have hnum : w.1^4/(2*cohDef w)≤w.1^2 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hc (show 0≤2*w.1^2 by positivity)]
  rw [Q_rationalized s w hw hu hd']
  have hden : d≤denom s w := by unfold denom; exact hgap.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  calc
    _ ≤ w.1^2/(denom s w)^2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hd)
      (pow_le_pow_left₀ hd.le hden 2)

/-- Reverse triangle inequality for the actual two-coordinate Euclidean norm. -/
theorem sqrt_norm_difference (u x y : ℝ) :
    |Real.sqrt (u^2+x^2)-Real.sqrt (u^2+y^2)|≤|x-y| := by
  let A:=Real.sqrt (u^2+x^2)
  let B:=Real.sqrt (u^2+y^2)
  let d:=|x-y|
  have hA : 0≤A:=Real.sqrt_nonneg _
  have hB : 0≤B:=Real.sqrt_nonneg _
  have hD : 0≤d:=abs_nonneg _
  have hA2 : A^2=u^2+x^2:=Real.sq_sqrt (by positivity)
  have hB2 : B^2=u^2+y^2:=Real.sq_sqrt (by positivity)
  have hD2 : d^2=(x-y)^2:=sq_abs _
  have hxa : |x|≤A := by nlinarith [sq_abs x,abs_nonneg x,sq_nonneg u]
  have hyb : |y|≤B := by nlinarith [sq_abs y,abs_nonneg y,sq_nonneg u]
  have hM1 := mul_le_mul_of_nonneg_right hyb hD
  have hM2 := mul_le_mul_of_nonneg_right hxa hD
  have h1 : y*(x-y)≤B*d := by
    calc
      _≤|y*(x-y)|:=le_abs_self _
      _=|y| *d:=by rw [abs_mul]
      _≤_:=hM1
  have h2 : x*(y-x)≤A*d := by
    calc
      _≤|x*(y-x)|:=le_abs_self _
      _=|x| *d:=by rw [abs_mul,abs_sub_comm y x]
      _≤_:=hM2
  have hh1 : A≤B+d := by nlinarith
  have hh2 : B≤A+d := by nlinarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem denom_lipschitz (s t : ℝ) (w : ℝ×ℝ) :
    |denom s w-denom t w|≤2*|s-t| := by
  have h1:=sqrt_norm_difference w.1 (s-w.2) (t-w.2)
  have h2:=abs_abs_sub_abs_le_abs_sub (s-w.2) (t-w.2)
  rw [show (s-w.2)-(t-w.2)=s-t by ring] at h1 h2
  unfold denom refDistance
  calc
    _ = |(Real.sqrt (w.1^2+(s-w.2)^2)-Real.sqrt (w.1^2+(t-w.2)^2))+
      (|s-w.2|-|t-w.2|)| := by congr 1; ring
    _≤_ := (abs_add_le _ _).trans (by linarith)

theorem denom_upper (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (w : ℝ×ℝ) (hw : w∈halfDisk) :
    denom s w≤5 := by
  have hz:=z_mem w hw
  have hd : |s-w.2|≤2 := abs_le.mpr ⟨by linarith [hs.1,hz.2],by linarith [hs.2,hz.1]⟩
  have hR : refDistance s w≤3 := by
    have hq : w.1^2+(s-w.2)^2≤9 := by
      nlinarith [hw.2,sq_abs (s-w.2),sq_nonneg w.2,abs_nonneg (s-w.2),mul_nonneg (sub_nonneg.mpr hd) (show 0≤2+|s-w.2| by positivity)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  unfold denom
  linarith

/-- Explicit uniform bound away from the single corner z=1. -/
theorem Q_away_lipschitz (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (w : ℝ×ℝ) (hw : w∈halfDisk) (d : ℝ) (hd : 0<d)
    (h1 : d≤|s-w.2|) (h2 : d≤|1-w.2|) :
    |coherenceQuotient s w-L w|≤20*|s-1|/d^4 := by
  by_cases hu : w.1=0
  · simp [L,coherenceQuotient,hu]
    positivity
  have hp:=cohDef_pos w hw hu
  let A:=w.1^4/(2*cohDef w)
  let D:=denom s w
  let E:=denom 1 w
  have hDL : d≤D := by unfold D denom; exact h1.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hEL : d≤E := by unfold E denom; exact h2.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hD : 0<D := hd.trans_le hDL
  have hE : 0<E := hd.trans_le hEL
  have ha : 0≤A := by unfold A; positivity
  have ha1 : A≤1 := by
    unfold A
    apply (div_le_iff₀ (by positivity)).2
    have hh := cohDef_lower w hw
    nlinarith [mul_nonneg (show 0≤1-w.1^2 by linarith [hw.2,sq_nonneg w.2]) (sq_nonneg w.1)]
  have hupD := denom_upper s hs w hw
  have hupE := denom_upper 1 (by simp) w hw
  have hDE := denom_lipschitz s 1 w
  rw [L,Q_rationalized s w hw hu hD,Q_rationalized 1 w hw hu hE]
  change |A/D^2-A/E^2|≤_
  have hdiff : A/D^2-A/E^2=A*(E-D)*(E+D)/(D^2*E^2) := by
    field_simp [hD.ne',hE.ne'] <;> ring
  rw [hdiff,abs_div,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (add_nonneg hE.le hD.le),
    abs_of_nonneg (mul_nonneg (sq_nonneg D) (sq_nonneg E)),abs_sub_comm E D]
  have hn : A*|D-E| *(E+D)≤20*|s-1| := by
    calc
      _ ≤ 1*(2*|s-1|)*(E+D) := mul_le_mul_of_nonneg_right
        (mul_le_mul ha1 hDE (abs_nonneg _) zero_le_one) (add_nonneg hE.le hD.le)
      _ ≤ _ := by nlinarith [mul_nonneg (show 0≤10-(E+D) by linarith [hupD,hupE]) (abs_nonneg (s-1))]
  have hden : d^4≤D^2*E^2 := by
    rw [show d^4=d^2*d^2 by ring]
    exact mul_le_mul (pow_le_pow_left₀ hd.le hDL 2) (pow_le_pow_left₀ hd.le hEL 2)
      (sq_nonneg d) (sq_nonneg D)
  exact (div_le_div_of_nonneg_right hn (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hd _) hden)

theorem Q_uniform_at_one (η : ℝ) (hη : 0<η) :
    ∃ δ>0,∀ s∈Icc (0:ℝ) 1,1-δ<s→∀ w∈halfDisk,|coherenceQuotient s w-L w|<η := by
  let z0:=Real.tanh (4/η)
  have hz0:=tanh_mem (4/η) (by positivity)
  let d:=(1-z0)/2
  have hd : 0<d := by dsimp [d]; linarith [hz0.2]
  let δ:=min d (η*d^4/40)
  have hδ : 0<δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro s hs hnear w hw
  by_cases hz : z0≤w.2
  · by_cases hu : w.1=0
    · simp [L,coherenceQuotient,hu,hη]
    have hwz : 0<w.2 := hz0.1.trans_le hz
    have hwlt : w.2<1 := by nlinarith [hw.2,sq_pos_of_ne_zero hu]
    have hA := Real.artanh_le_artanh (by linarith [hz0.1]) hwlt hz
    rw [show Real.artanh z0=4/η by exact Real.artanh_tanh _] at hA
    have hB : 1/Real.artanh w.2≤η/4 := by
      apply (div_le_iff₀ (Real.artanh_pos ⟨hwz,hwlt⟩)).2
      have heq := (div_le_iff₀ hη).mp hA
      nlinarith
    have hQ1 := (Q_corner_bound s w hw hwz hwlt).trans hB
    have hQ2 := (Q_corner_bound 1 w hw hwz hwlt).trans hB
    unfold L
    exact abs_lt.mpr ⟨by linarith [(Q_bounds s w hw).1,hQ1,(Q_bounds 1 w hw).1,hQ2],
      by linarith [(Q_bounds s w hw).1,hQ1,(Q_bounds 1 w hw).1,hQ2]⟩
  · have hδd : δ≤d := min_le_left _ _
    have hδe : δ≤η*d^4/40 := min_le_right _ _
    have hgap1 : d≤|s-w.2| := by
      have h : s-w.2≥d := by dsimp [d] at *; linarith
      exact h.trans (le_abs_self _)
    have hgap2 : d≤|1-w.2| := by
      have h : d≤1-w.2 := by dsimp [d]; linarith [lt_of_not_ge hz,hz0.2]
      exact h.trans (le_abs_self _)
    have hq := Q_away_lipschitz s hs w hw d hd hgap1 hgap2
    have hdist : |s-1|<δ := by rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]; linarith
    have hle : 20*|s-1|/d^4<η := by
      apply (div_lt_iff₀ (pow_pos hd _)).2
      nlinarith [hdist.trans_le hδe]
    exact hq.trans_lt hle

theorem halfDisk_compact : IsCompact halfDisk := by
  have hc : IsClosed halfDisk := by
    unfold halfDisk
    exact IsClosed.inter (isClosed_le continuous_const continuous_fst)
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  have hB : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  exact hB.of_isClosed_subset hc (fun w hw=>⟨⟨hw.1,by nlinarith [hw.2,sq_nonneg w.2]⟩,z_mem w hw⟩)

theorem L_continuous : ContinuousOn L halfDisk := by
  intro w hw
  by_cases hu : w.1=0
  · rw [Metric.continuousWithinAt_iff]
    intro η hη
    have hL : L w=0 := by simp [L,coherenceQuotient,hu]
    by_cases hz : w.2=1
    · let z0:=Real.tanh (2/η)
      have hz0:=tanh_mem (2/η) (by positivity)
      refine ⟨1-z0,sub_pos.mpr hz0.2,?_⟩
      intro v hv hdist
      rw [hL,Real.dist_eq,sub_zero]
      change |coherenceQuotient 1 v| < η
      rw [abs_of_nonneg (Q_bounds 1 v hv).1]
      by_cases hv0 : v.1=0
      · simp [L,coherenceQuotient,hv0,hη]
      · have hdist' : |v.2-1|<1-z0 := by
          calc
            _ = dist v.2 w.2 := by rw [hz,Real.dist_eq]
            _ ≤ max (dist v.1 w.1) (dist v.2 w.2) := le_max_right _ _
            _ < 1-z0 := by simpa only [Prod.dist_eq] using hdist
          /- exact (le_max_right (dist v.1 w.1) (dist v.2 w.2)).trans_lt (by simpa [Prod.dist_eq] using hdist) -/
        have hzv : z0<v.2 := by linarith [abs_lt.mp hdist']
        have hvp : 0<v.2 := hz0.1.trans hzv
        have hvlt : v.2<1 := by nlinarith [hv.2,sq_pos_of_ne_zero hv0]
        have har := Real.artanh_lt_artanh (by linarith [hz0.1]) hvlt hzv
        rw [show Real.artanh z0=2/η by exact Real.artanh_tanh _] at har
        have hQ:=Q_corner_bound 1 v hv hvp hvlt
        apply hQ.trans_lt
        apply (div_lt_iff₀ (Real.artanh_pos ⟨hvp,hvlt⟩)).2
        have hh := (div_lt_iff₀ hη).mp har
        linarith
    · have hzlt : w.2<1 := lt_of_le_of_ne (z_mem w hw).2 hz
      let d:=(1-w.2)/2
      have hd : 0<d := by dsimp [d]; positivity
      let δ:=min d (d*Real.sqrt η/2)
      have hδ : 0<δ := by dsimp [δ]; positivity
      refine ⟨δ,hδ,?_⟩
      intro v hv hdist
      have h1 : |v.1|<δ := by
        rw [← sub_zero v.1,←hu,←Real.dist_eq]
        exact (le_max_left (dist v.1 w.1) (dist v.2 w.2)).trans_lt (by simpa [Prod.dist_eq] using hdist)
      have h2 : |v.2-w.2|<δ := by
        rw [←Real.dist_eq]
        exact (le_max_right (dist v.1 w.1) (dist v.2 w.2)).trans_lt (by simpa [Prod.dist_eq] using hdist)
      have hgap : d≤|1-v.2| := by
        have hδd : δ≤d := min_le_left _ _
        have hh := (abs_lt.mp h2).2
        dsimp [d] at *
        linarith [le_abs_self (1-v.2)]
      rw [hL,Real.dist_eq,sub_zero]
      change |coherenceQuotient 1 v| < η
      rw [abs_of_nonneg (Q_bounds 1 v hv).1]
      apply (Q_away_bound 1 v hv d hd hgap).trans_lt
      apply (div_lt_iff₀ (sq_pos_of_pos hd)).2
      have hh := h1.trans_le (min_le_right _ _)
      have hh' : |v.1|^2<(d*Real.sqrt η/2)^2 := by nlinarith [abs_nonneg v.1,Real.sqrt_nonneg η,hd]
      rw [sq_abs,div_pow,mul_pow,Real.sq_sqrt hη.le] at hh'
      nlinarith
  · have hp:=cohDef_pos w hw hu
    have hcohC : Continuous cohDef := by
      unfold cohDef
      exact (φ_cont.comp (by unfold radius; fun_prop)).sub (φ_cont.comp continuous_snd.abs)
    have hlossC : Continuous (cohLoss 1) := by unfold cohLoss refDistance; fun_prop
    have hQ : ContinuousAt (fun x:ℝ×ℝ=>(cohLoss 1 x)^2/(2*cohDef x)) w :=
      (hlossC.continuousAt.pow 2).div ((hcohC.continuousAt.const_mul 2))
        (mul_ne_zero (by norm_num) hp.ne')
    have he : L =ᶠ[𝓝 w] (fun x=>(cohLoss 1 x)^2/(2*cohDef x)) := by
      have hne : ∀ᶠ x in 𝓝 w, x.1≠0 :=
        continuous_fst.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by simpa using hu))
      filter_upwards [hne] with x hx
      simp [L,coherenceQuotient,hx]
    exact (hQ.congr he.symm).continuousWithinAt

theorem Lstar_attained : ∃ w∈halfDisk,L w=Lstar∧∀ v∈halfDisk,L v≤Lstar := by
  have hn : halfDisk.Nonempty := ⟨(0,0),by simp [halfDisk]⟩
  obtain ⟨w,hw,hm⟩:=halfDisk_compact.exists_isMaxOn hn L_continuous
  have hL : IsLUB (L '' halfDisk) (L w) := by
    refine ⟨?_,?_⟩
    · rintro x ⟨v,hv,rfl⟩; exact hm hv
    · intro r hr; exact hr (mem_image_of_mem _ hw)
  have he : Lstar=L w := hL.csSup_eq (hn.image L)
  refine ⟨w,hw,he.symm,?_⟩
  intro v hv; rw [he]; exact hm hv

end TraceEntropy.Bloch


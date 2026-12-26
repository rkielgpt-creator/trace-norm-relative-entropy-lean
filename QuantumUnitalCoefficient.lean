module
public import TraceNormV2ExplicitProofAux
public import QuantumUnitalScalar
public import QuantumUnitalGeometry
public import QuantumResolvent
@[expose] public section

open Set Filter Matrix
open scoped BigOperators Topology ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum
open TraceEntropy.Bloch

variable {E:Type*} [Fintype E] [DecidableEq E]

theorem b0_scalar : b0=(1/2:ℝ) • (1:QMat (Fin 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b0,bMat,TraceEntropy.Bloch.ρ,Matrix.one_apply]

theorem b0_eigenvalue (i:Fin 2) : (bMat_herm 0).eigenvalues i=1/2 := by
  have h:=eigen_pair 0 0 0
  rcases h with h|h <;> fin_cases i <;> first | simpa [bMat] using h.1 | simpa [bMat] using h.2

theorem b0_log : matLog maximallyMixed.psd.isHermitian=(Real.log (1/2):ℂ) • 1 := by
  unfold matLog
  have hh : ∀ i,(Real.log (maximallyMixed.psd.isHermitian.eigenvalues i):ℂ)=(Real.log (1/2):ℂ) := by
    intro i
    exact congrArg (fun a:ℝ=>(Real.log a:ℂ)) (b0_eigenvalue i)
  rw [sp_congr _ _ (fun _=>(Real.log (1/2):ℂ)) hh]
  change sp maximallyMixed.psd.isHermitian (fun _=>(Real.log (1/2):ℂ))=(Real.log (1/2):ℝ) • (1:QMat (Fin 2))
  exact sp_real_const _ _ _

theorem bDistance (x y:BlochVec) (hx:inBall x) (hy:inBall y) :
    distance (bDensity x hx) (bDensity y hy)=bNorm (x-y) := by
  unfold distance traceNorm
  simpa [bDensity,bMat,bNorm,hermitianTraceNorm] using
    traceNorm_difference (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) ((bMat_herm x).sub (bMat_herm y))

theorem bDistance_maximallyMixed (x:BlochVec) (hx:inBall x):
    distance (bDensity x hx) maximallyMixed=bNorm x:=by
  have hz:inBall (0:BlochVec):=by unfold inBall; simp
  change distance (bDensity x hx) (bDensity 0 hz)=_
  exact (bDistance x 0 hx hz).trans (by rw [sub_zero])

theorem bEntropy (x:BlochVec) (hx:inBall x) :
    relativeEntropy (bDensity x hx) maximallyMixed=φ (bNorm x) := by
  have hE:entropyTrace (bMat x) (bMat_herm x)=φ (bNorm x)-Real.log 2 := by
    rw [entropyTrace_eq_sum]
    have H:=TraceEntropy.Bloch.entropyTrace_formula (x 0) (x 1) (x 2)
    unfold TraceEntropy.Bloch.entropyTrace at H
    rw [TraceEntropy.Bloch.trace_cfc] at H
    exact H
  unfold relativeEntropy
  change entropyTrace (bMat x) (bMat_herm x)-rt (bMat x*matLog maximallyMixed.psd.isHermitian)=_
  rw [b0_log,Matrix.mul_smul,mul_one]
  have ht:(bMat x).trace=1:=bMat_trace x
  simp only [rt,Matrix.trace_smul,ht,smul_eq_mul,mul_one,Complex.ofReal_re]
  have hlog:Real.log (1/2)=-Real.log 2 := by rw [one_div,Real.log_inv]
  change entropyTrace (bMat x) (bMat_herm x)-Real.log (1/2)=_
  rw [hE,hlog]
  ring

theorem bState (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (x:BlochVec) (hx:inBall x) :
    C.state (bDensity x hx)=bDensity (blochT C x) (bT_ball C hu x hx) := by
  apply density_eq_of_mat
  exact bT_formula C hu x

/-- Actual channel trace-norm loss and entropy production, paper equation (12). -/
theorem unital_exact_scalars (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (x:BlochVec) (hx:inBall x) :
    Delta C maximallyMixed (bDensity x hx)=bNorm x-bNorm (blochT C x) ∧
    Sigma C maximallyMixed (bDensity x hx)=φ (bNorm x)-φ (bNorm (blochT C x)) := by
  unfold Delta Sigma
  rw [bState C hu x hx]
  constructor
  · rw [bDistance_maximallyMixed,bDistance_maximallyMixed]
  · rw [bEntropy,bEntropy]

theorem positiveProduction_radius (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (x:BlochVec) (hx:inBall x)
    (hS:0<Sigma C maximallyMixed (bDensity x hx)) :
    0<bNorm x ∧ bNorm (blochT C x)<bNorm x := by
  have hc:=bT_contract C hu x
  have HH:φ (bNorm (blochT C x))<φ (bNorm x):=by
    rw [(unital_exact_scalars C hu x hx).2] at hS;linarith
  have hlt:bNorm (blochT C x)<bNorm x:=lt_of_le_of_ne hc (by intro he;rw [he] at HH;exact lt_irrefl _ HH)
  exact ⟨(bNorm_nonneg _).trans_lt hlt,hlt⟩

theorem bVector_normalized (x:BlochVec) (hr:0<bNorm x) :
    ∃ n∈bSphere,x=bNorm x • n := by
  refine ⟨(bNorm x)⁻¹ • x,?_,?_⟩
  · show bNorm ((bNorm x)⁻¹ • x)=1
    rw [bNorm_smul,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  · rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

theorem radial_state_formula (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (n:BlochVec)
    (hn:n∈bSphere) (r:ℝ) (hr:r∈Icc (0:ℝ) 1) :
    ∃ h:inBall (r • n),Delta C maximallyMixed (bDensity (r • n) h)=r*(1-bNorm (blochT C n)) ∧
      Sigma C maximallyMixed (bDensity (r • n) h)=φ r-φ (bNorm (blochT C n)*r) := by
  have hn':bNorm n=1:=hn
  have H:bNorm (r • n)=r:=by rw [bNorm_smul,abs_of_nonneg hr.1,hn',mul_one]
  have h:inBall (r • n):=by unfold inBall;rw [H];exact hr.2
  refine ⟨h,?_⟩
  rw [(unital_exact_scalars C hu (r • n) h).1,(unital_exact_scalars C hu (r • n) h).2,
    H,LinearMap.map_smul,bNorm_smul,abs_of_nonneg hr.1]
  constructor
  · ring
  · rw [mul_comm]

theorem unital_point_strict (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (ρ:Density (Fin 2))
    (hS:0<Sigma C maximallyMixed ρ) :
    (Delta C maximallyMixed ρ)^2/(2*Sigma C maximallyMixed ρ)<singularFormula (leastSingular C) := by
  obtain ⟨x,hx,rfl⟩:=bDensity_exhaustive ρ
  obtain ⟨hr,hq⟩:=positiveProduction_radius C hu x hx hS
  obtain ⟨n,hn,he⟩:=bVector_normalized x hr
  let r:=bNorm x
  let q:=bNorm (blochT C n)
  have Hq:bNorm (blochT C x)=r*q:=by
    calc
      _=bNorm (blochT C (r • n)):=congrArg (fun y=>bNorm (blochT C y)) he
      _=r*q:=by rw [LinearMap.map_smul,bNorm_smul,abs_of_nonneg hr.le]
  have hq1:q<1:=by
    change bNorm (blochT C x)<r at hq
    rw [Hq] at hq
    by_contra hnot
    have hle:1≤q:=le_of_not_gt hnot
    linarith [mul_le_mul_of_nonneg_left hle hr.le]
  have hq0:0≤q:=bNorm_nonneg _
  have hs_le:leastSingular C≤q:=by
    obtain ⟨_,_,_,hs⟩:=leastSingular_attained C
    exact hs n hn
  have H: (Delta C maximallyMixed (bDensity x hx))^2/(2*Sigma C maximallyMixed (bDensity x hx))=unitalRatio q r := by
    rw [(unital_exact_scalars C hu x hx).1,(unital_exact_scalars C hu x hx).2,Hq]
    unfold unitalRatio
    change (r-r*q)^2/(2*(φ r-φ (r*q)))=_
    rw [show r-r*q=r*(1-q) by ring,mul_comm r q]
  rw [H]
  exact (unitalRatio_strict q r ⟨hq0,hq1⟩ ⟨hr,hx⟩).2.trans_le
    (singularFormula_antitone (leastSingular_mem C hu) ⟨hq0,hq1.le⟩ hs_le)

theorem unital_set_bdd (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) :
    BddAbove (coefficientSet C maximallyMixed) := by
  refine ⟨singularFormula (leastSingular C),?_⟩
  rintro v (rfl|⟨ρ,hρ,rfl⟩)
  · unfold singularFormula
    have hs:=leastSingular_mem C hu
    exact div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
  · exact (unital_point_strict C hu ρ hρ).le

/-- Exact finite-state coefficient and nonattainment for every positive
entropy-production state. The proof works for every finite Kraus unital
qubit channel, including the isometric case where the admissible set is empty. -/
theorem unital_coefficient (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) :
    coefficient C maximallyMixed=singularFormula (leastSingular C) := by
  have hB:=unital_set_bdd C hu
  have hN:(coefficientSet C maximallyMixed).Nonempty:=⟨0,Or.inl rfl⟩
  have hupper:coefficient C maximallyMixed≤singularFormula (leastSingular C):=by
    apply csSup_le hN
    rintro v (rfl|⟨ρ,hρ,rfl⟩)
    · unfold singularFormula
      have hs:=leastSingular_mem C hu
      exact div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
    · exact (unital_point_strict C hu ρ hρ).le
  apply le_antisymm hupper
  rcases eq_or_lt_of_le (leastSingular_mem C hu).2 with hs1|hs1
  · rw [hs1]
    have H:0≤coefficient C maximallyMixed:=le_csSup hB (Or.inl rfl)
    simpa [singularFormula] using H
  obtain ⟨n,hn,he,_⟩:=leastSingular_attained C
  have hs:leastSingular C∈Ico (0:ℝ) 1:=⟨(leastSingular_mem C hu).1,hs1⟩
  have hlim:=unitalRatio_limit (leastSingular C) hs
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with r hr
  obtain ⟨h,hD,hProd⟩:=radial_state_formula C hu n hn r ⟨hr.1.le,hr.2.le⟩
  rw [he] at hD hProd
  have hpos:0<Sigma C maximallyMixed (bDensity (r • n) h):=by rw [hProd]; exact (unitalRatio_strict _ _ hs ⟨hr.1,hr.2.le⟩).1
  apply le_csSup hB
  right
  refine ⟨bDensity (r • n) h,hpos,?_⟩
  rw [hD,hProd]
  rfl

/-- Strict nonattainment and actual least-direction convergence. -/
theorem unital_nonattainment_and_approach (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed)
    (hs:leastSingular C<1) :
    (∀ ρ:Density (Fin 2),0<Sigma C maximallyMixed ρ →
       (Delta C maximallyMixed ρ)^2/(2*Sigma C maximallyMixed ρ)<coefficient C maximallyMixed) ∧
    ∃ n∈bSphere,bNorm (blochT C n)=leastSingular C ∧
      Tendsto (unitalRatio (bNorm (blochT C n))) (𝓝[>] 0) (𝓝 (coefficient C maximallyMixed)) := by
  rw [unital_coefficient C hu]
  refine ⟨fun ρ h=>unital_point_strict C hu ρ h,?_⟩
  obtain ⟨n,hn,he,_⟩:=leastSingular_attained C
  refine ⟨n,hn,he,?_⟩
  rw [he]
  exact unitalRatio_limit _ ⟨(leastSingular_mem C hu).1,hs⟩

/-- The actual density along a Bloch radial direction for admissible radius.
Totalization outside [0,1] is used only to state the one-sided limit. -/
def radialDensity (n:BlochVec) (hn:n∈bSphere) (r:ℝ):Density (Fin 2):=by
  classical
  exact if hr:r∈Icc (0:ℝ) 1 then bDensity (r • n) (by
    unfold inBall
    rw [bNorm_smul,abs_of_nonneg hr.1,show bNorm n=1 from hn,mul_one]
    exact hr.2) else maximallyMixed

theorem radialDensity_eq (n:BlochVec) (hn:n∈bSphere) (r:ℝ) (hr:r∈Icc (0:ℝ) 1)
    (hx:inBall (r • n)):radialDensity n hn r=bDensity (r • n) hx:=by
  unfold radialDensity
  rw [dif_pos hr]

/-- Literal actual-state approach assertion of the published Theorem 3.2:
a least singular direction, true trace-norm convergence to I/2, and the
actual entropy-production quotient tending to the global coefficient. -/
theorem unital_actual_approach (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed)
    (hs:leastSingular C<1):
    ∃ n:BlochVec,∃ hn:n∈bSphere,bNorm (blochT C n)=leastSingular C ∧
      Tendsto (fun r=>distance (radialDensity n hn r) maximallyMixed) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r=>(Delta C maximallyMixed (radialDensity n hn r))^2/
        (2*Sigma C maximallyMixed (radialDensity n hn r))) (𝓝[>] 0) (𝓝 (coefficient C maximallyMixed)):=by
  obtain ⟨n,hn,he,_⟩:=leastSingular_attained C
  refine ⟨n,hn,he,?_,?_⟩
  · have hi:Tendsto (fun r:ℝ=>r) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    apply hi.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with r hr
    have hx:inBall (r • n):=by
      unfold inBall
      rw [bNorm_smul,abs_of_nonneg hr.1.le,show bNorm n=1 from hn,mul_one]
      exact hr.2.le
    rw [radialDensity_eq n hn r ⟨hr.1.le,hr.2.le⟩ hx,
      bDistance_maximallyMixed,bNorm_smul,abs_of_pos hr.1,show bNorm n=1 from hn,mul_one]
  · rw [unital_coefficient C hu]
    have hlim:=unitalRatio_limit (leastSingular C) ⟨(leastSingular_mem C hu).1,hs⟩
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with r hr
    obtain ⟨hx,hD,hProd⟩:=radial_state_formula C hu n hn r ⟨hr.1.le,hr.2.le⟩
    rw [radialDensity_eq n hn r ⟨hr.1.le,hr.2.le⟩ hx,hD,hProd,he] <;> rfl

end TraceEntropy.Quantum


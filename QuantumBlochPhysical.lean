module
public import TraceNormV2ExplicitProofAux
public import QuantumPauli
public import QuantumBinarySharp
public import BlochLimit
@[expose] public section

open Matrix Set Finset Filter
open scoped BigOperators ComplexConjugate ComplexOrder Topology
noncomputable section
namespace TraceEntropy.Quantum
open TraceEntropy.Bloch

def referenceVec (h:ℝ):BlochVec:=![0,0,Real.tanh h]
theorem referenceVecInBall (h:ℝ):inBall (referenceVec h) := by
  change Real.sqrt (0^2+0^2+(Real.tanh h)^2)≤1
  rw [zero_pow TraceEntropy.ExplicitProofAux.natNeZeroTwo.out,zero_add,zero_add,Real.sqrt_sq_eq_abs,abs_le]
  exact ⟨(Real.neg_one_lt_tanh h).le,(Real.tanh_lt_one h).le⟩
def referenceDensity (h:ℝ):Density (Fin 2):=bDensity (referenceVec h) (referenceVecInBall h)

theorem referenceDensity_mat (h:ℝ):(referenceDensity h).mat=TraceEntropy.Bloch.τ h:=rfl

theorem reference_diag (h:ℝ):(referenceDensity h).mat=diagR (tauWeight h):=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [referenceDensity_mat,TraceEntropy.Bloch.τ,TraceEntropy.Bloch.ρ,diagR,tauWeight,Matrix.diagonal_apply]

theorem referenceDensity_faithful (h:ℝ):(referenceDensity h).Faithful:=by
  unfold Density.Faithful
  rw [reference_diag]
  apply Matrix.PosDef.diagonal
  intro i
  apply RCLike.ofReal_pos.mpr
  change 0<tauWeight h i
  by_cases hi:i=0
  · rw [tauWeight,if_pos hi]
    linarith [Real.neg_one_lt_tanh h]
  · rw [tauWeight,if_neg hi]
    linarith [Real.tanh_lt_one h]

theorem referenceLog (h:ℝ):matLog (referenceDensity h).psd.isHermitian=TraceEntropy.Bloch.logτ h:=by
  unfold matLog
  rw [sp_real_eq_cfc,reference_diag,diagR_cfc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagR,tauWeight,TraceEntropy.Bloch.logτ,Matrix.diagonal_apply]

def lambdaChannel (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1):Channel (Fin 2) (Fin 2×Fin 2):=
  ⟨fun e=>kraus h ε e.1 e.2,by rw [Fintype.sum_prod_type];exact kraus_complete h ε he⟩

theorem lambdaChannel_apply (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1) (A:QMat (Fin 2)):
    (lambdaChannel h ε he).apply A=TraceEntropy.Bloch.Λ h ε A:=by
  unfold lambdaChannel Channel.apply
  rw [Fintype.sum_prod_type]
  exact kraus_actual h ε he A

/-- The actual diagonal phase rotations implementing the symmetry of the
nonunital measure-and-prepare channel in the published Section 8. -/
def phaseValue (θ:ℝ) (i:Fin 2):ℂ:=if i=0 then 1 else Strip.zexp θ
def phaseUnitary (θ:ℝ):QMat (Fin 2):=diagonal (phaseValue θ)

theorem phaseValue_mul_star (θ:ℝ) (i:Fin 2):phaseValue θ i*star (phaseValue θ i)=1:=by
  by_cases hi:i=0
  · simp [phaseValue,hi]
  · simp only [phaseValue,if_neg hi,Strip.zexp_star]
    rw [←Strip.zexp_add,add_neg_cancel,Strip.zexp_zero]

theorem phaseUnitary_gram (θ:ℝ):(phaseUnitary θ)ᴴ*phaseUnitary θ=1:=by
  unfold phaseUnitary
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Pi.star_apply]
    rw [mul_comm,phaseValue_mul_star]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,hij]

theorem phase_conj_diagonal_entry (θ:ℝ) (A:QMat (Fin 2)) (i:Fin 2):
    (phaseUnitary θ*A*(phaseUnitary θ)ᴴ) i i=A i i:=by
  unfold phaseUnitary
  rw [Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  change phaseValue θ i*A i i*star (phaseValue θ i)=A i i
  calc
    _=A i i*(phaseValue θ i*star (phaseValue θ i)):=by ring
    _=_:=by rw [phaseValue_mul_star,mul_one]

theorem phase_conj_diagonal (θ:ℝ) (d:Fin 2→ℂ):
    phaseUnitary θ*diagonal d*(phaseUnitary θ)ᴴ=diagonal d:=by
  unfold phaseUnitary
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Pi.star_apply]
    calc
      _=d i*(phaseValue θ i*star (phaseValue θ i)):=by ring
      _=_:=by rw [phaseValue_mul_star,mul_one]
  · simp [Matrix.diagonal_apply,hij]

/-- Actual phase covariance on all matrices, which justifies the paper's
reduction of arbitrary Bloch input phases to a real nonnegative coherence. -/
theorem lambdaChannel_phase_covariant (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1) (θ:ℝ) (A:QMat (Fin 2)):
    (lambdaChannel h ε he).apply (phaseUnitary θ*A*(phaseUnitary θ)ᴴ)=
      phaseUnitary θ*((lambdaChannel h ε he).apply A)*(phaseUnitary θ)ᴴ:=by
  have hd:diagonal (fun i=>(phaseUnitary θ*A*(phaseUnitary θ)ᴴ) i i)=diagonal (fun i=>A i i):=by
    congr 1
    funext i; exact phase_conj_diagonal_entry θ A i
  have ht:(phaseUnitary θ*A*(phaseUnitary θ)ᴴ).trace=A.trace:=by
    unfold Matrix.trace
    simp only [Matrix.diag_apply,phase_conj_diagonal_entry]
  have href:TraceEntropy.Bloch.τ h=diagR (tauWeight h):=(referenceDensity_mat h).symm.trans (reference_diag h)
  rw [lambdaChannel_apply,lambdaChannel_apply]
  unfold TraceEntropy.Bloch.Λ
  rw [hd,ht,href]
  unfold diagR
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,phase_conj_diagonal]

theorem lambdaChannel_fixed (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1):
    Fixes (lambdaChannel h ε he) (referenceDensity h):=by
  unfold Fixes
  rw [lambdaChannel_apply,referenceDensity_mat,Lambda_fixed]

theorem lambdaChannel_faithful (h ε:ℝ) (hh:0<h) (he:ε∈Ioo (0:ℝ) 1) (ρ:Density (Fin 2)):
    ((lambdaChannel h ε ⟨he.1.le,he.2.le⟩).state ρ).Faithful:=by
  have heI : ε∈Icc (0:ℝ) 1 := ⟨he.1.le,he.2.le⟩
  obtain ⟨x,hx,rfl⟩:=bDensity_exhaustive ρ
  change ((lambdaChannel h ε heI).apply (bMat x)).PosDef
  rw [lambdaChannel_apply h ε heI]
  exact Lambda_primitive_faithfulness h ε (x 0) (x 1) (x 2) hh he
    (by have hb:=(bMat_psd_iff x).2 hx;exact (ρ_possemidef_iff _ _ _).1 hb)

/-- Literal primitivity: the physical channel is strictly positive in one
step, on every nonzero positive semidefinite matrix, not only a scalar
Bloch surrogate or a reference density. -/
theorem lambdaChannel_stronglyPositive (h ε:ℝ) (hh:0<h) (he:ε∈Ioo (0:ℝ) 1)
    (A:QMat (Fin 2)) (hA:A.PosSemidef) (hzero:A≠0):
    ((lambdaChannel h ε ⟨he.1.le,he.2.le⟩).apply A).PosDef:=by
  have heI : ε∈Icc (0:ℝ) 1 := ⟨he.1.le,he.2.le⟩
  change ((lambdaChannel h ε heI).apply A).PosDef
  have htr0:0≤A.trace:=hA.trace_nonneg
  have htrne:A.trace≠0:=fun h0=>hzero ((hA.trace_eq_zero_iff).mp h0)
  have htr:0<A.trace:=lt_of_le_of_ne htr0 (Ne.symm htrne)
  have hre:0<A.trace.re:=(RCLike.pos_iff.mp htr).1
  have him:A.trace.im=0:=(RCLike.pos_iff.mp htr).2
  have htrace:A.trace=(A.trace.re:ℂ):=Complex.ext (by simp) (by simp [him])
  have h1:0≤1-ε:=sub_nonneg.mpr he.2.le
  have h2:0<ε*A.trace.re:=mul_pos he.1 hre
  have hd:(diagonal (fun i=>A i i)).PosSemidef:=Matrix.PosSemidef.diagonal (fun i=>hA.diag_nonneg)
  have href:(TraceEntropy.Bloch.τ h).PosDef:=by
    rw [←referenceDensity_mat]
    exact referenceDensity_faithful h
  rw [lambdaChannel_apply h ε heI]
  unfold TraceEntropy.Bloch.Λ
  rw [htrace,←Complex.ofReal_mul]
  change ((1-ε) • diagonal (fun i=>A i i)+(ε*A.trace.re) • TraceEntropy.Bloch.τ h).PosDef
  exact Matrix.PosDef.posSemidef_add (hd.smul h1) (href.smul h2)

theorem lambdaChannel_unique_fixed (h ε:ℝ) (hh:0<h) (he:ε∈Ioo (0:ℝ) 1) (ρ:Density (Fin 2))
    (hf:Fixes (lambdaChannel h ε ⟨he.1.le,he.2.le⟩) ρ):ρ=referenceDensity h:=by
  have heI : ε∈Icc (0:ℝ) 1 := ⟨he.1.le,he.2.le⟩
  change (lambdaChannel h ε heI).apply ρ.mat = ρ.mat at hf
  rw [lambdaChannel_apply h ε heI] at hf
  have hm:ρ.mat=TraceEntropy.Bloch.τ h:=Lambda_unique_fixed h ε he.1 ρ.mat ρ.psd.isHermitian ρ.trace_one hf
  have heq:ρ.mat=(referenceDensity h).mat:=hm.trans (referenceDensity_mat h).symm
  exact density_eq_of_mat heq

theorem relativeEntropy_bloch_reference (h:ℝ) (x:BlochVec) (hx:inBall x):
    relativeEntropy (bDensity x hx) (referenceDensity h)=quantumRelEntropy h (x 0) (x 1) (x 2):=by
  unfold relativeEntropy quantumRelEntropy
  change entropyTrace (bMat x) (bMat_herm x)-rt (bMat x*matLog (referenceDensity h).psd.isHermitian)=_
  rw [referenceLog,entropyTrace_eq_sum]
  unfold TraceEntropy.Bloch.entropyTrace
  rw [TraceEntropy.Bloch.trace_cfc]
  rfl

def halfDiskVec (x:BlochVec):ℝ×ℝ:=(Real.sqrt ((x 0)^2+(x 1)^2),x 2)

theorem halfDiskVec_mem (x:BlochVec) (hx:inBall x):halfDiskVec x∈halfDisk:=by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  unfold halfDiskVec
  simp only [Prod.fst,Prod.snd]
  rw [Real.sq_sqrt (by positivity)]
  have hh:bNorm x^2≤1^2:=(sq_le_sq₀ (bNorm_nonneg x) (by norm_num)).mpr hx
  rw [bNorm_sq] at hh
  norm_num at hh
  exact hh

def outVec (h ε:ℝ) (x:BlochVec):BlochVec:=![0,0,outZ h ε (x 2)]

theorem lambdaChannel_bMat (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1) (x:BlochVec):
    (lambdaChannel h ε he).apply (bMat x)=bMat (outVec h ε x):=by
  rw [lambdaChannel_apply]
  exact Lambda_Bloch h ε _ _ _

theorem lambdaChannel_state (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1) (x:BlochVec) (hx:inBall x):
    ∃ hy:inBall (outVec h ε x),(lambdaChannel h ε he).state (bDensity x hx)=bDensity (outVec h ε x) hy:=by
  have hy:inBall (outVec h ε x):=by
    apply (bMat_psd_iff _).1
    rw [←lambdaChannel_bMat h ε he]
    exact (lambdaChannel h ε he).apply_psd _ ((bMat_psd_iff x).2 hx)
  exact ⟨hy,density_eq_of_mat (lambdaChannel_bMat h ε he x)⟩

/-- Exact objective reduction on every actual density, including pure state
boundary. Both directions of the coordinate reduction are proved below. -/
theorem lambda_actual_objectives (h ε:ℝ) (hh:0<h) (he:ε∈Icc (0:ℝ) 1) (x:BlochVec) (hx:inBall x):
    Delta (lambdaChannel h ε he) (referenceDensity h) (bDensity x hx)=loss h ε (halfDiskVec x) ∧
    Sigma (lambdaChannel h ε he) (referenceDensity h) (bDensity x hx)=production h ε (halfDiskVec x):=by
  obtain ⟨hy,hyEq⟩:=lambdaChannel_state h ε he x hx
  unfold Delta Sigma
  rw [hyEq]
  constructor
  · unfold distance traceNorm
    exact actual_trace_loss h ε (x 0) (x 1) (x 2) he
  · rw [relativeEntropy_bloch_reference,relativeEntropy_bloch_reference]
    exact actual_production h ε (x 0) (x 1) (x 2) hh

theorem halfDiskVec_surj (w:ℝ×ℝ) (hw:w∈halfDisk):
    ∃ x:BlochVec,inBall x∧halfDiskVec x=w:=by
  refine ⟨![w.1,0,w.2],?_,?_⟩
  · change Real.sqrt (w.1^2+0^2+w.2^2)≤1
    simp only [zero_pow (by norm_num : 2≠0),add_zero]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using hw.2⟩
  · unfold halfDiskVec
    simp [Real.sqrt_sq_eq_abs,abs_of_nonneg hw.1]

/-- The scalar optimum used by the paper's Section 8 estimates is exactly
the global actual quantum-channel coefficient, not only a witness lower
bound or a restricted radial supremum. -/
theorem lambda_coefficient_literal (h ε:ℝ) (hh:0<h) (he:ε∈Icc (0:ℝ) 1):
    coefficient (lambdaChannel h ε he) (referenceDensity h)=TraceEntropy.Bloch.LambdaCoefficient h ε:=by
  unfold coefficient TraceEntropy.Bloch.LambdaCoefficient
  congr 1
  ext v
  constructor
  · rintro (rfl|⟨ρ,hρ,rfl⟩)
    · exact Or.inl rfl
    obtain ⟨x,hx,rfl⟩:=bDensity_exhaustive ρ
    have h:=lambda_actual_objectives h ε hh he x hx
    rw [h.2] at hρ
    rw [h.1,h.2]
    exact Or.inr ⟨halfDiskVec x,halfDiskVec_mem x hx,hρ,rfl⟩
  · rintro (rfl|⟨w,hw,hP,rfl⟩)
    · exact Or.inl rfl
    obtain ⟨x,hx,heq⟩:=halfDiskVec_surj w hw
    have h:=lambda_actual_objectives h ε hh he x hx
    refine Or.inr ⟨bDensity x hx,?_,?_⟩
    · rw [h.2,heq];exact hP
    · rw [h.1,h.2,heq];rfl

def resetChannel (h:ℝ):Channel (Fin 2) (Fin 2×Fin 2):=
  lambdaChannel h 1 (by norm_num)

theorem reset_actual_state (h:ℝ) (ρ:Density (Fin 2)):(resetChannel h).state ρ=referenceDensity h:=by
  have he:(resetChannel h).apply ρ.mat=(referenceDensity h).mat:=by
    unfold resetChannel
    rw [lambdaChannel_apply,referenceDensity_mat]
    simp [TraceEntropy.Bloch.Λ,ρ.trace_one]
  exact density_eq_of_mat he

theorem reset_loss_production (h:ℝ) (hh:0<h) (w:ℝ×ℝ):
    loss h 1 w=refDistance (Real.tanh h) w ∧ production h 1 w=relEntropy h w:=by
  unfold loss production relEntropy outZ
  simp <;> ring

theorem reset_coefficient_literal (h:ℝ) (hh:0<h):
    coefficient (resetChannel h) (referenceDensity h)=Real.tanh h/h:=by
  rw [resetChannel,lambda_coefficient_literal h 1 hh (by norm_num)]
  have H:=reset_coefficient h hh
  have he:TraceEntropy.Bloch.LambdaCoefficient h 1=sSup (insert 0 {v:ℝ|∃ w∈halfDisk,0<relEntropy h w∧v=resetRatio h w}):=by
    unfold TraceEntropy.Bloch.LambdaCoefficient
    congr 1
    ext v
    simp_rw [ratio,(reset_loss_production h hh _).2,(reset_loss_production h hh _).1,resetRatio]
  rw [he]
  let S: Set ℝ:={v:ℝ|∃ w∈halfDisk,0<relEntropy h w∧v=resetRatio h w}
  have hs:0<Real.tanh h/h:=div_pos (tanh_mem h hh).1 hh
  have hupper:∀ v∈S,v≤Real.tanh h/h:=by
    rintro v ⟨w,hw,hP,rfl⟩
    have hb:=reset_bound h hh w hw
    unfold resetRatio
    apply (div_le_iff₀ (by positivity)).2
    have hh1:0<Real.tanh h:=(tanh_mem h hh).1
    calc
      _=(2*Real.tanh h/h)*(h/(2*Real.tanh h)*(refDistance (Real.tanh h) w)^2):=by
        field_simp [hh.ne',hh1.ne'] <;> ring
      _≤(2*Real.tanh h/h)*relEntropy h w:=mul_le_mul_of_nonneg_left hb (by positivity)
      _=Real.tanh h/h*(2*relEntropy h w):=by ring
  have hB:BddAbove S:=⟨Real.tanh h/h,hupper⟩
  have hS:S.Nonempty:=by
    let w:ℝ×ℝ:=(Real.tanh h,0)
    have hS0:=tanh_mem h hh
    have hw:w∈halfDisk:=by
      unfold w halfDisk
      simp only [Set.mem_setOf_eq,Prod.fst,Prod.snd,zero_pow (by norm_num : 2≠0),add_zero]
      exact ⟨hS0.1.le,by nlinarith [mul_nonneg hS0.1.le (sub_nonneg.mpr hS0.2.le)]⟩
    have hp:0<relEntropy h w:=by
      have hspos : 0<Real.tanh h := hS0.1
      have H:=reset_bound h hh w hw
      have hdist:(refDistance (Real.tanh h) w)^2=2*(Real.tanh h)^2:=by
        rw [refDistance_sq];unfold w;simp;ring
      rw [hdist] at H
      exact (by positivity : 0<h/(2*Real.tanh h)*(2*(Real.tanh h)^2)).trans_le H
    exact ⟨resetRatio h w,w,hw,hp,rfl⟩
  have hSup:sSup S=Real.tanh h/h:=H
  apply le_antisymm
  · apply csSup_le ⟨0,mem_insert _ _⟩
    rintro v (rfl|hv)
    · exact hs.le
    · rw [←hSup]
      exact le_csSup hB hv
  · rw [←hSup]
    apply csSup_le hS
    intro v hv
    have hB0:BddAbove (insert 0 S):=by
      refine ⟨Real.tanh h/h,?_⟩
      rintro r (rfl|hr)
      · exact hs.le
      · exact hupper r hr
    exact le_csSup hB0 (Or.inr hv)

/-- Physical finite counterexample (59) using actual Kraus channels. -/
theorem finite_primitive_physical :
    coefficient (lambdaChannel (7/2) (1/1000) (by norm_num)) (referenceDensity (7/2))>8125/27042 ∧
    (8125/27042:ℝ)>2/7 ∧ 2/7>coefficient (resetChannel (7/2)) (referenceDensity (7/2)):=by
  rw [lambda_coefficient_literal _ _ (by norm_num),reset_coefficient_literal _ (by norm_num)]
  have H:=finite_primitive_separation
  rw [reset_coefficient _ (by norm_num)] at H
  exact H

def physicalLambda (h ε:ℝ):Channel (Fin 2) (Fin 2×Fin 2):=
  if he:ε∈Icc (0:ℝ) 1 then lambdaChannel h ε he else lambdaChannel h 0 (by norm_num)

/-- Physical almost-dephasing limit (64); totalization away from the
eventual valid channel interval has no effect on the limit. -/
theorem physical_almost_dephasing_limit (ε:ℝ→ℝ)
    (he:∀ᶠ h in atTop,ε h∈Ioo (0:ℝ) 1) (hε:Tendsto (fun h=>h*ε h) atTop (𝓝 0)):
    Tendsto (fun h=>coefficient (physicalLambda h (ε h)) (referenceDensity h)) atTop (𝓝 Lstar) ∧
    Tendsto (fun h=>1/h*(coefficient (physicalLambda h (ε h)) (referenceDensity h)/
      coefficient (resetChannel h) (referenceDensity h))) atTop (𝓝 Lstar):=by
  have H:=almost_dephasing_limit ε he hε
  have heq: (fun h=>coefficient (physicalLambda h (ε h)) (referenceDensity h))=ᶠ[atTop]
    (fun h=>LambdaCoefficient h (ε h)):=by
    filter_upwards [eventually_gt_atTop (0:ℝ),he] with h hh hv
    have hvI : ε h∈Icc (0:ℝ) 1 := ⟨hv.1.le,hv.2.le⟩
    unfold physicalLambda
    rw [dif_pos hvI]
    exact lambda_coefficient_literal h (ε h) hh hvI
  have heq2:(fun h=>1/h*(coefficient (physicalLambda h (ε h)) (referenceDensity h)/
      coefficient (resetChannel h) (referenceDensity h)))=ᶠ[atTop]
    (fun h=>1/h*(LambdaCoefficient h (ε h)/resetCoefficient h)):=by
    filter_upwards [eventually_gt_atTop (0:ℝ),heq] with h hh heq'
    rw [heq',reset_coefficient_literal h hh,reset_coefficient h hh]
  exact ⟨H.1.congr' heq.symm,H.2.congr' heq2.symm⟩

end TraceEntropy.Quantum

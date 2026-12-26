module
public import TraceNormV2ExplicitProofAux
public import QuantumRecoveryTheorem
public import QuantumResolvent
public import UniversalBinaryEnvelope
@[expose] public section

open Matrix Finset Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate Topology Matrix.Norms.L2Operator ComplexOrder
open TraceEntropy.Binary TraceEntropy.Binary.Experiment TraceEntropy.Universal
noncomputable section
namespace TraceEntropy.Quantum

variable {I E:Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

/-- Actual two-valued positive observable in the positive spectral
subspace of a Hermitian matrix difference. -/
def testObservable (A:QMat I) (h:A.IsHermitian) (u v:ℝ) : QMat I :=
  sp h (fun a=>((if 0<a then Real.exp u else Real.exp v):ℝ))

theorem sp_real_smul {A:QMat I} (h:A.IsHermitian) (c:ℝ) (f:ℝ→ℝ) :
    sp h (fun a=>((c*f a:ℝ):ℂ))=c • sp h (fun a=>(f a:ℂ)) := by
  calc
    _=sp h (fun _=>(c:ℂ))*sp h (fun a=>(f a:ℂ)):=by
      rw [sp_mul]
      apply sp_congr
      intro i
      exact Complex.ofReal_mul c (f (h.eigenvalues i))
    _=_:=by rw [sp_real_const,Matrix.smul_mul,one_mul]

theorem spectral_two_values (A:QMat I) (h:A.IsHermitian) (u v:ℝ) :
    sp h (fun a=>(((if 0<a then u else v):ℝ):ℂ)) =
      u • helstrom A h+v • (1-helstrom A h) := by
  unfold helstrom
  rw [←sp_one h,←sp_sub]
  have h0 : sp h (fun a=>if 0<a then 1 else 0)=sp h (fun a=>(((if 0<a then 1 else 0):ℝ):ℂ)) := by
    apply sp_congr; intro i; split <;> norm_num
  have h1 : sp h (fun a=>1-(if 0<a then 1 else 0))=sp h (fun a=>((1-(if 0<a then 1 else 0):ℝ):ℂ)) := by
    apply sp_congr; intro i; split <;> norm_num
  rw [h0,h1,←sp_real_smul,←sp_real_smul,←sp_add]
  apply sp_congr
  intro i; split <;> simp

theorem testObservable_eq (A:QMat I) (h:A.IsHermitian) (u v:ℝ) :
    testObservable A h u v=Real.exp u • helstrom A h + Real.exp v • (1-helstrom A h) :=
  spectral_two_values A h _ _

theorem testObservable_pos (A:QMat I) (h:A.IsHermitian) (u v:ℝ) :
    (testObservable A h u v).PosDef := by
  unfold testObservable sp
  let U:QMat I:=h.eigenvectorUnitary
  have hU:U*Uᴴ=1:=by simpa only [Unitary.coe_star,Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hi : Function.Injective Uᴴ.mulVec := by
    intro x y he
    have hh:=congrArg (fun z=>U*ᵥz) he
    simpa [Matrix.mulVec_mulVec,hU] using hh
  have hd : (diagonal (fun i=>(((if 0<h.eigenvalues i then Real.exp u else Real.exp v):ℝ):ℂ))).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    apply RCLike.ofReal_pos.mpr
    change 0<(if 0<h.eigenvalues i then Real.exp u else Real.exp v)
    by_cases hp:0<h.eigenvalues i
    · simpa [hp] using Real.exp_pos u
    · simpa [hp] using Real.exp_pos v
  simpa [U,Function.comp_def,Matrix.conjTranspose_conjTranspose] using hd.conjTranspose_mul_mul_same hi

theorem testObservable_log (A:QMat I) (h:A.IsHermitian) (u v:ℝ) :
    matLog (testObservable_pos A h u v).isHermitian=u • helstrom A h+v • (1-helstrom A h) := by
  let f:ℝ→ℝ := fun a=>if 0<a then Real.exp u else Real.exp v
  have he : testObservable A h u v = cfc f A := sp_real_eq_cfc h f
  have hf : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn _
  have hg : ContinuousOn Real.log (f '' spectrum ℝ A) := (A.finite_real_spectrum.image f).continuousOn _
  have hc : cfc (Real.log ∘ f) A = cfc Real.log (cfc f A) := by
    exact cfc_comp Real.log f A (ha:=show IsSelfAdjoint A from h) (hf:=hf) (hg:=hg)
  unfold matLog
  rw [sp_real_eq_cfc,he,←hc]
  rw [←sp_real_eq_cfc h]
  trans sp h (fun a=>(((if 0<a then u else v):ℝ):ℂ))
  · apply sp_congr; intro i; simp [f,Function.comp_def]; split <;> simp [Real.log_exp]
  · exact spectral_two_values A h u v

/-- Probability of a positive effect on an actual density matrix. -/
def expect (P:QMat I) (ρ:Density I) : ℝ := rt (P*ρ.mat)

theorem expect_mem (P:QMat I) (hp:IsEffect P) (ρ:Density I) : expect P ρ∈Icc (0:ℝ) 1 := by
  have h:=effect_expect_bounds P ρ.mat hp ρ.psd
  exact ⟨h.1,by simpa [expect] using h.2⟩

theorem testObservable_expect (A:QMat I) (h:A.IsHermitian) (u v:ℝ) (ρ:Density I) :
    rt (testObservable A h u v*ρ.mat)=Real.exp u*expect (helstrom A h) ρ+Real.exp v*(1-expect (helstrom A h) ρ) := by
  rw [testObservable_eq,Matrix.add_mul,rt_add,Matrix.smul_mul,Matrix.smul_mul,rt_smul,rt_smul,
    Matrix.sub_mul,one_mul,rt_sub,ρ.rt_one] <;> rfl

theorem testObservable_log_expect (A:QMat I) (h:A.IsHermitian) (u v:ℝ) (ρ:Density I) :
    rt (ρ.mat*matLog (testObservable_pos A h u v).isHermitian)=u*expect (helstrom A h) ρ+v*(1-expect (helstrom A h) ρ) := by
  rw [rt_mul_comm,testObservable_log,Matrix.add_mul,rt_add,Matrix.smul_mul,Matrix.smul_mul,rt_smul,rt_smul,
    Matrix.sub_mul,one_mul,rt_sub,ρ.rt_one] <;> rfl

/-- Scalar binary variational argument including zero probabilities.
A reference zero with nonzero observed mass is forced impossible by the
finite variational bound, rather than silently totalizing infinity. -/
theorem binary_variational_endpoint (S p q:ℝ) (hp:p∈Icc (0:ℝ) 1) (hq:q∈Icc (0:ℝ) 1)
    (h:∀ u v:ℝ,p*u+(1-p)*v-S≤q*Real.exp u+(1-q)*Real.exp v-1) :
    (q=0→p=0)∧(q=1→p=1)∧0≤S∧binaryKL q p≤S := by
  have hS:0≤S:=by have h0:=h 0 0; simp at h0; linarith
  have hq0 : q=0→p=0 := by
    intro he
    by_contra hn
    have hpos:0<p:=lt_of_le_of_ne hp.1 (Ne.symm hn)
    have hh:=h ((S+1)/p) 0
    rw [he] at hh
    simp at hh
    rw [show p*((S+1)/p)=S+1 by field_simp [hpos.ne']] at hh
    linarith
  have hq1:q=1→p=1 := by
    intro he
    by_contra hn
    have hpos:0<1-p:=sub_pos.mpr (lt_of_le_of_ne hp.2 hn)
    have hh:=h 0 ((S+1)/(1-p))
    rw [he] at hh
    simp at hh
    rw [show (1-p)*((S+1)/(1-p))=S+1 by field_simp [hpos.ne']] at hh
    linarith
  refine ⟨hq0,hq1,hS,?_⟩
  by_cases h0:q=0
  · rw [h0,hq0 h0]; simpa [binaryKL,rel] using hS
  by_cases h1:q=1
  · rw [h1,hq1 h1]; simpa [binaryKL,rel] using hS
  have hqpos:0<q:=lt_of_le_of_ne hq.1 (Ne.symm h0)
  have hqneg:0<1-q:=sub_pos.mpr (lt_of_le_of_ne hq.2 h1)
  have scalarLimit (x a:ℝ) (hx:0≤x) (ha:0<a) :
      Tendsto (fun e:ℝ=>x*Real.log ((x+e)/a)) (𝓝[>] 0) (𝓝 (rel x a)) := by
    by_cases hz:x=0
    · simp [hz,rel]
    have hxpos:=lt_of_le_of_ne hx (Ne.symm hz)
    have hcont:ContinuousAt (fun e:ℝ=>x*Real.log ((x+e)/a)) 0 := by
      apply ContinuousAt.const_mul
      have hne:((fun e:ℝ=>(x+e)/a) 0)≠0:=by
        simpa using div_ne_zero hxpos.ne' ha.ne'
      have hin:ContinuousAt (fun e:ℝ=>(x+e)/a) 0:=by fun_prop (disch:=exact ha.ne')
      exact ContinuousAt.comp' (f:=fun e:ℝ=>(x+e)/a) (x:=0) (Real.continuousAt_log hne) hin
    have hl:Tendsto (fun e:ℝ=>x*Real.log ((x+e)/a)) (𝓝[>] 0) (𝓝 (x*Real.log ((x+0)/a))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [rel,Real.log_div hxpos.ne' ha.ne'] using hl
  have hL := (scalarLimit p q hp.1 hqpos).add (scalarLimit (1-p) (1-q) (sub_nonneg.mpr hp.2) hqneg)
  have hR : Tendsto (fun e:ℝ=>S+2*e) (𝓝[>] 0) (𝓝 S) := by
    have hcont:ContinuousAt (fun e:ℝ=>S+2*e) 0:=by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0<e at he
  have hp0:0<(p+e)/q:=div_pos (by linarith [hp.1]) hqpos
  have hp1:0<(1-p+e)/(1-q):=div_pos (by linarith [hp.2]) hqneg
  have hh:=h (Real.log ((p+e)/q)) (Real.log ((1-p+e)/(1-q)))
  rw [Real.exp_log hp0,Real.exp_log hp1] at hh
  rw [mul_div_cancel₀ _ hqpos.ne',mul_div_cancel₀ _ hqneg.ne'] at hh
  linarith

/-- The actual recovered matrix of the source paper. -/
def recoveredState (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) : Density I :=
  (recoveryTP C τ hfix hτ).state (C.state ρ)

theorem recoveredState_mat (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) :
    (recoveredState C τ ρ hfix hτ).mat=recoveredMap C τ (C.apply ρ.mat) := rfl

/-- Source equation (5), its actual Helstrom measurement, and even
endpoint mass cases. -/
theorem recoveredBinary (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) :
    let ω:=recoveredState C τ ρ hfix hτ
    let A:=ρ.mat-ω.mat
    let hA:=ρ.psd.isHermitian.sub ω.psd.isHermitian
    let P:=helstrom A hA
    let p:=expect P ρ
    let q:=expect P ω
    p∈Icc (0:ℝ) 1∧q∈Icc (0:ℝ) 1∧p-q=distance ρ ω/2∧
      (q=0→p=0)∧(q=1→p=1)∧0≤Sigma C τ ρ∧binaryKL q p≤Sigma C τ ρ := by
  dsimp only
  let ω:=recoveredState C τ ρ hfix hτ
  let A:=ρ.mat-ω.mat
  let hA:=ρ.psd.isHermitian.sub ω.psd.isHermitian
  let P:=helstrom A hA
  let p:=expect P ρ
  let q:=expect P ω
  have hP:=helstrom_effect A hA
  have hp:=expect_mem P hP ρ
  have hq:=expect_mem P hP ω
  have htrace : rt A=0 := by simp [A]
  have hd : p-q=distance ρ ω/2 := by
    unfold p q expect
    rw [←rt_sub,←Matrix.mul_sub]
    exact helstrom_exact A hA htrace
  have hv : ∀ u v:ℝ,p*u+(1-p)*v-Sigma C τ ρ≤q*Real.exp u+(1-q)*Real.exp v-1 := by
    intro u v
    have hm:=testObservable_pos A hA u v
    have hh:=recovery_variational C τ ρ hfix hτ (testObservable A hA u v) hm
    rw [testObservable_log_expect,←recoveredState_mat C τ ρ hfix hτ,testObservable_expect] at hh
    convert hh using 1 <;> dsimp [p,q,P,ω] <;> ring
  exact ⟨hp,hq,hd,binary_variational_endpoint _ p q hp hq hv⟩

/-- Triangle inequality and explicit recovery contractivity give the
trace-loss to recovered distance comparison used in the paper. -/
theorem Delta_le_recovery (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) :
    Delta C τ ρ≤distance ρ (recoveredState C τ ρ hfix hτ) := by
  let F:=recoveryTP C τ hfix hτ
  have h1:=distance_triangle ρ τ (recoveredState C τ ρ hfix hτ)
  have h2:=distance_contract F (C.state ρ) τ
  rw [recovery_fixes C τ hfix hτ] at h2
  change distance (recoveredState C τ ρ hfix hτ) τ≤distance (C.state ρ) τ at h2
  unfold Delta
  linarith

theorem recovered_distance_lt_two (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) :
    distance ρ (recoveredState C τ ρ hfix hτ)<2 := by
  let ω:=recoveredState C τ ρ hfix hτ
  let A:=ρ.mat-ω.mat
  let hA:=ρ.psd.isHermitian.sub ω.psd.isHermitian
  let P:=helstrom A hA
  let p:=expect P ρ
  let q:=expect P ω
  obtain ⟨hp,hq,hd,hq0,hq1,hS,hbin⟩:=recoveredBinary C τ ρ hfix hτ
  change p∈Icc (0:ℝ) 1 at hp
  change q∈Icc (0:ℝ) 1 at hq
  change p-q=distance ρ ω/2 at hd
  change q=0→p=0 at hq0
  change distance ρ ω<2
  by_contra! h
  have hzero : q=0 := by linarith [hp.2,hq.1,hd,h]
  have hzero' := hq0 hzero
  linarith [hd,hzero',h]

/-- Theorem 2.1, first assertion: exact sharp universal envelope, with no
assumed recovery theorem and actual finite quantum channel/state. -/
theorem universal_envelope (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) :
    Sigma C τ ρ≥TraceEntropy.Universal.L (Delta C τ ρ) := by
  let ω:=recoveredState C τ ρ hfix hτ
  let A:=ρ.mat-ω.mat
  let hA:=ρ.psd.isHermitian.sub ω.psd.isHermitian
  let P:=helstrom A hA
  let p:=expect P ρ
  let q:=expect P ω
  let d:=distance ρ ω
  obtain ⟨hp,hq,hd,hq0,hq1,hS,hbin⟩:=recoveredBinary C τ ρ hfix hτ
  change p∈Icc (0:ℝ) 1 at hp
  change q∈Icc (0:ℝ) 1 at hq
  change p-q=d/2 at hd
  change q=0→p=0 at hq0
  change q=1→p=1 at hq1
  change binaryKL q p≤Sigma C τ ρ at hbin
  have hdt:d<2:=recovered_distance_lt_two C τ ρ hfix hτ
  have hD:=Delta_nonneg C τ ρ hfix
  have hDd:=Delta_le_recovery C τ ρ hfix hτ
  change Delta C τ ρ≤d at hDd
  have hD2:Delta C τ ρ<2:=hDd.trans_lt hdt
  have hpde : p=q+d/2 := by linarith
  by_cases hz:d=0
  · have hΔ:Delta C τ ρ=0:=le_antisymm (by simpa [hz] using hDd) hD
    rw [hΔ,L_zero]; exact hS
  have hdp:0<d:=lt_of_le_of_ne (distance_nonneg _ _) (Ne.symm hz)
  have hqp:0<q:=by
    by_contra! h
    have he:q=0:=le_antisymm h hq.1
    have he' := hq0 he
    linarith
  have hqdom:q∈binaryDomain (d/2):=⟨hqp,by linarith [hp.2]⟩
  obtain ⟨b,hb,hmin⟩:=binary_attainment (d/2) (by positivity) (by linarith)
  have hBdd:BddBelow (binaryValues (d/2)):=⟨_,by rintro _ ⟨c,hc,rfl⟩; exact hmin c hc⟩
  calc
    TraceEntropy.Universal.L (Delta C τ ρ)≤TraceEntropy.Universal.L d:=L_mono _ d hD hDd hdt
    _≤binaryDecrement q (d/2):=csInf_le hBdd ⟨q,hqdom,rfl⟩
    _=binaryKL q p:=by rw [binaryDecrement,←hpde]
    _≤Sigma C τ ρ:=hbin

/-- Proposition 2.2: the recovered-mass hierarchy of all three binary
bounds, including endpoint masses by the zero-loss case. -/
theorem recovered_mass_hierarchy (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) :
    let ω:=recoveredState C τ ρ hfix hτ
    let A:=ρ.mat-ω.mat
    let hA:=ρ.psd.isHermitian.sub ω.psd.isHermitian
    let q:=expect (helstrom A hA) ω
    let d:=distance ρ ω
    Sigma C τ ρ≥binaryDecrement q (d/2)∧
    binaryDecrement q (d/2)≥binaryDecrement q (Delta C τ ρ/2)∧
    binaryDecrement q (Delta C τ ρ/2)≥TraceEntropy.Universal.L (Delta C τ ρ) := by
  dsimp only
  let ω:=recoveredState C τ ρ hfix hτ
  let A:=ρ.mat-ω.mat
  let hA:=ρ.psd.isHermitian.sub ω.psd.isHermitian
  let P:=helstrom A hA
  let p:=expect P ρ
  let q:=expect P ω
  let d:=distance ρ ω
  obtain ⟨hp,hq,hd,hq0,hq1,hS,hbin⟩:=recoveredBinary C τ ρ hfix hτ
  change p∈Icc (0:ℝ) 1 at hp
  change q∈Icc (0:ℝ) 1 at hq
  change p-q=d/2 at hd
  change q=0→p=0 at hq0
  change binaryKL q p≤Sigma C τ ρ at hbin
  have hpde:p=q+d/2:=by linarith
  have hD:=Delta_nonneg C τ ρ hfix
  have hDd:Delta C τ ρ≤d:=Delta_le_recovery C τ ρ hfix hτ
  have hdt:d<2:=recovered_distance_lt_two C τ ρ hfix hτ
  refine ⟨?_,?_,?_⟩
  · change binaryKL q (q+d/2)≤Sigma C τ ρ
    rw [←hpde]; exact hbin
  · change binaryDecrement q (Delta C τ ρ/2)≤binaryDecrement q (d/2)
    by_cases hz:d=0
    · have he:Delta C τ ρ=0:=by linarith
      simp [hz,he]
    have hdp:0<d:=lt_of_le_of_ne (distance_nonneg _ _) (Ne.symm hz)
    have hqp:0<q:=by
      by_contra! h
      have he:q=0:=le_antisymm h hq.1
      linarith [hq0 he]
    have hq1:q<1:=by linarith [hp.2]
    exact binary_mono q hqp hq1 ⟨by positivity,by linarith [hp.2]⟩ ⟨by positivity,by linarith [hp.2]⟩ (by linarith)
  · change TraceEntropy.Universal.L (Delta C τ ρ)≤binaryDecrement q (Delta C τ ρ/2)
    by_cases hΔ:Delta C τ ρ=0
    · rw [hΔ,L_zero]; simp [binaryDecrement,binaryKL,rel]
    have hDp:0<Delta C τ ρ:=lt_of_le_of_ne hD (Ne.symm hΔ)
    have hqp:0<q:=by
      by_contra! h
      have he:q=0:=le_antisymm h hq.1
      linarith [hq0 he]
    have hdom:q∈binaryDomain (Delta C τ ρ/2):=⟨hqp,by linarith [hp.2]⟩
    obtain ⟨b,hb,hmin⟩:=binary_attainment (Delta C τ ρ/2) (by positivity) (by linarith)
    have hBdd:BddBelow (binaryValues (Delta C τ ρ/2)):=⟨_,by rintro _ ⟨c,hc,rfl⟩;exact hmin c hc⟩
    exact csInf_le hBdd ⟨q,hdom,rfl⟩

/-- Pinsker corollary, including the zero-production case. -/
theorem universal_coefficient_bound (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) :
    (Delta C τ ρ)^2≤2*Sigma C τ ρ := by
  have hD:=Delta_nonneg C τ ρ hfix
  have ht:Delta C τ ρ<2:=(Delta_le_recovery C τ ρ hfix hτ).trans_lt (recovered_distance_lt_two C τ ρ hfix hτ)
  linarith [universal_envelope C τ ρ hfix hτ,L_pinsker _ hD ht]

end TraceEntropy.Quantum

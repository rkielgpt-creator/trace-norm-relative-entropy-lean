module
public import TraceNormV2ExplicitProofAux
public import QuantumBlochPhysical
public import QuantumBKMLiteral
@[expose] public section

open Matrix Set Finset Filter MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
namespace TraceEntropy.Quantum
open TraceEntropy.Bloch

theorem reciprocal_mixed_integrable (a b:ℝ) (ha:0<a) (hb:0<b) (hab:a≠b):
    IntegrableOn (fun t:ℝ=>(a+t)⁻¹*(b+t)⁻¹) (Ioi 0):=by
  have hI:IntegrableOn (fun t:ℝ=>(a-b)⁻¹*(logKernel a t-logKernel b t)) (Ioi 0):=
    ((logKernel_integrable a ha).sub (logKernel_integrable b hb)).const_mul ((a-b)⁻¹)
  refine hI.congr_fun (fun t ht=>?_) measurableSet_Ioi
  unfold logKernel
  have hp:0<a+t:=by linarith [show 0<t from ht]
  have hq:0<b+t:=by linarith [show 0<t from ht]
  have h1:0<1+t:=by linarith [show 0<t from ht]
  field_simp [sub_ne_zero.mpr hab,hp.ne',hq.ne',h1.ne'] <;> ring

theorem reciprocal_mixed_integral (a b:ℝ) (ha:0<a) (hb:0<b) (hab:a≠b):
    ∫ t:ℝ in Ioi 0,(a+t)⁻¹*(b+t)⁻¹=(Real.log a-Real.log b)/(a-b):=by
  calc
    _=∫ t:ℝ in Ioi 0,(a-b)⁻¹*(logKernel a t-logKernel b t):=by
      apply integral_congr_ae
      change ∀ᵐ t:ℝ ∂volume.restrict (Ioi 0), (a+t)⁻¹*(b+t)⁻¹=(a-b)⁻¹*(logKernel a t-logKernel b t)
      rw [ae_restrict_iff' measurableSet_Ioi]
      apply ae_of_all
      intro t ht
      unfold logKernel
      have hp:0<a+t:=by linarith [show 0<t from ht]
      have hq:0<b+t:=by linarith [show 0<t from ht]
      have h1:0<1+t:=by linarith [show 0<t from ht]
      field_simp [sub_ne_zero.mpr hab,hp.ne',hq.ne',h1.ne'] <;> ring
    _=(Real.log a-Real.log b)/(a-b):=by
      rw [integral_const_mul,integral_sub (logKernel_integrable a ha) (logKernel_integrable b hb),
        logKernel_integral a ha,logKernel_integral b hb]
      ring

theorem reference_resolvent_diag (h t:ℝ):
    resolvent (referenceDensity h).mat (referenceDensity h).psd.isHermitian t=
      diagR (fun i=>(tauWeight h i+t)⁻¹):=by
  unfold resolvent
  rw [sp_real_eq_cfc,reference_diag,diagR_cfc]

/-- Literal evaluation of the matrix-valued BKM resolvent integral at the
nonunital reference, not identification by an assumed Hessian formula. -/
theorem physical_bloch_bkm (h:ℝ) (hh:0<h) (x:BlochVec):
    bkm (referenceDensity h).mat (bLin x) (referenceDensity h).psd.isHermitian=
      Qbkm h (x 0) (x 1) (x 2):=by
  let s:=Real.tanh h
  let a:ℝ:=(1+s)/2
  let b:ℝ:=(1-s)/2
  have hs:=tanh_mem h hh
  have ha:0<a:=by dsimp [a,s];linarith [hs.1]
  have hb:0<b:=by dsimp [b,s];linarith [hs.2]
  have hab:a≠b:=by dsimp [a,b,s];linarith [hs.1]
  have hsp t:
    bkmIntegrand (referenceDensity h).mat (bLin x) (referenceDensity h).psd.isHermitian t=
      (x 2)^2/4*((a+t)⁻¹^2+(b+t)⁻¹^2)+((x 0)^2+(x 1)^2)/2*((a+t)⁻¹*(b+t)⁻¹):=by
    unfold bkmIntegrand
    rw [reference_resolvent_diag]
    unfold diagR rt Matrix.trace
    simp only [Matrix.diag_apply,Fin.sum_univ_succ,Fin.val_zero,Fin.succ_zero_eq_one,Fin.sum_univ_one,Matrix.mul_diagonal]
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.succ_zero_eq_one,Fin.sum_univ_one,Matrix.mul_diagonal]
    unfold bLin b0 bMat tauWeight
    simp [TraceEntropy.Bloch.ρ,Complex.mul_re,Complex.mul_im,a,b,s,←Complex.ofReal_inv] <;> simp only [←inv_pow] <;> ring
  unfold bkm
  simp_rw [hsp]
  have hIa:IntegrableOn (fun t:ℝ=>(a+t)⁻¹^2) (Ioi 0):=by
    refine (reciprocal_power_integrable a ha 2 le_rfl).congr_fun (fun t _=>?_) measurableSet_Ioi
    change 1/(t+_ )^2 = _
    rw [add_comm,one_div,inv_pow]
  have hIb:IntegrableOn (fun t:ℝ=>(b+t)⁻¹^2) (Ioi 0):=by
    refine (reciprocal_power_integrable b hb 2 le_rfl).congr_fun (fun t _=>?_) measurableSet_Ioi
    change 1/(t+_ )^2 = _
    rw [add_comm,one_div,inv_pow]
  have hIab:=reciprocal_mixed_integrable a b ha hb hab
  have hsplit :
      (∫ t:ℝ in Ioi 0,(x 2)^2/4*((a+t)⁻¹^2+(b+t)⁻¹^2)+((x 0)^2+(x 1)^2)/2*((a+t)⁻¹*(b+t)⁻¹))=
      (x 2)^2/4*((∫ t:ℝ in Ioi 0,(a+t)⁻¹^2)+(∫ t:ℝ in Ioi 0,(b+t)⁻¹^2))+
        ((x 0)^2+(x 1)^2)/2*(∫ t:ℝ in Ioi 0,(a+t)⁻¹*(b+t)⁻¹):=by
    calc
      _=(∫ t:ℝ in Ioi 0,(x 2)^2/4*((a+t)⁻¹^2+(b+t)⁻¹^2))+
        (∫ t:ℝ in Ioi 0,((x 0)^2+(x 1)^2)/2*((a+t)⁻¹*(b+t)⁻¹)):=
        integral_add ((hIa.add hIb).const_mul _) (hIab.const_mul _)
      _=_:=by rw [integral_const_mul,integral_add hIa hIb,integral_const_mul]
  rw [hsplit]
  have Ja:(∫ t:ℝ in Ioi 0,(a+t)⁻¹^2)=1/a:=by simpa [inv_pow,one_div,add_comm] using reciprocal_square_integral a ha
  have Jb:(∫ t:ℝ in Ioi 0,(b+t)⁻¹^2)=1/b:=by simpa [inv_pow,one_div,add_comm] using reciprocal_square_integral b hb
  rw [Ja,Jb,reciprocal_mixed_integral a b ha hb hab]
  have hlog:Real.log a-Real.log b=2*h:=by
    have ht:=Real.artanh_tanh h
    rw [Real.artanh_eq_half_log ⟨by linarith [hs.1],hs.2.le⟩] at ht
    have he:a/b=(1+s)/(1-s):=by unfold a b;field_simp [show 1-s≠0 by dsimp [s];linarith [hs.2]] <;> ring
    rw [←Real.log_div ha.ne' hb.ne',he]
    dsimp [s] at *
    linarith
  rw [hlog]
  unfold Qbkm a b s
  have hnon:1-Real.tanh h^2≠0:=by nlinarith [mul_pos (sub_pos.mpr hs.2) (show 0<1+Real.tanh h by linarith [hs.1])]
  field_simp [hh.ne',hs.1.ne',ha.ne',hb.ne',hnon,show 1+Real.tanh h≠0 by linarith [hs.1],show 1-Real.tanh h≠0 by linarith [hs.2]] <;> ring

theorem traceless_bLin_surj (X:QMat (Fin 2)) (hX:X.IsHermitian) (htr:rt X=0):
    ∃ x:BlochVec,X=bLin x:=by
  have hXtr:X.trace=0:=by
    have hIm:(X.trace).im=0:=by
      have hs:star X.trace=X.trace:=by rw [←Matrix.trace_conjTranspose,hX.eq]
      exact Complex.conj_eq_iff_im.mp hs
    exact Complex.ext htr hIm
  have hH:(X+b0).IsHermitian:=hX.add (bMat_herm 0)
  have ht:(X+b0).trace=1:=by rw [Matrix.trace_add,hXtr,show b0.trace=1 from bMat_trace 0,zero_add]
  let x:=bExtract (X+b0)
  have he:bMat x=X+b0:=bMat_from_extract _ hH ht
  refine ⟨x,?_⟩
  unfold bLin
  rw [he]
  abel

def lambdaLinearVec (ε:ℝ) (x:BlochVec):BlochVec:=![0,0,(1-ε)*x 2]

theorem lambda_lin_bLin (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1) (x:BlochVec):
    (lambdaChannel h ε he).lin (bLin x)=bLin (lambdaLinearVec ε x):=by
  unfold bLin
  change (lambdaChannel h ε he).apply (bMat x-b0)=_
  rw [(lambdaChannel h ε he).apply_sub,lambdaChannel_bMat h ε he,show b0=bMat 0 from rfl,
    lambdaChannel_bMat h ε he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [outVec,lambdaLinearVec,bMat,b0,TraceEntropy.Bloch.ρ,outZ] <;> ring

theorem physical_lambda_tangent_scalars (h ε:ℝ) (hh:0<h) (he:ε∈Icc (0:ℝ) 1) (x:BlochVec):
    tangentN (lambdaChannel h ε he) (bLin x) (bLin_herm x)=tangentLoss ε (x 0) (x 1) (x 2) ∧
    tangentE (lambdaChannel h ε he) (referenceDensity h) (bLin x) (bLin_herm x)=
      tangentEnergy h ε (x 0) (x 1) (x 2):=by
  have hN:traceNorm ((lambdaChannel h ε he).lin (bLin x))
      ((lambdaChannel h ε he).positiveTP.map_hermitian (bLin x) (bLin_herm x))=
        traceNorm (bLin (lambdaLinearVec ε x)) (bLin_herm (lambdaLinearVec ε x)) :=
    traceNorm_congr _ _ (lambda_lin_bLin h ε he x)
  unfold tangentN tangentE
  rw [hN,bLin_traceNorm,bLin_traceNorm,lambda_lin_bLin,physical_bloch_bkm h hh,physical_bloch_bkm h hh]
  constructor
  · unfold tangentLoss bNorm lambdaLinearVec
    simp [Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr he.2)]
  · exact tangentEnergy_actual h ε _ _ _

/-- Actual channel tangent coefficient in the nonunital example. The
general BKM integral equals the explicit scalar quadratic form above. -/
theorem physical_lambda_tangent (h ε:ℝ) (hh:0<h) (he:ε∈Ioo (0:ℝ) 1):
    tangentCoefficient (lambdaChannel h ε ⟨he.1.le,he.2.le⟩) (referenceDensity h)=Real.tanh h/h:=by
  let C:=lambdaChannel h ε ⟨he.1.le,he.2.le⟩
  let τ:=referenceDensity h
  let S:Set ℝ:={r:ℝ|∃ u v z:ℝ,0<tangentEnergy h ε u v z∧r=(tangentLoss ε u v z)^2/tangentEnergy h ε u v z}
  have heq:tangentSet C τ=insert 0 S:=by
    ext v
    constructor
    · rintro (rfl|⟨X,hX,htr,hE,rfl⟩)
      · exact Or.inl rfl
      obtain ⟨x,rfl⟩:=traceless_bLin_surj X hX htr
      have h:=physical_lambda_tangent_scalars h ε hh ⟨he.1.le,he.2.le⟩ x
      rw [h.2] at hE
      rw [h.1,h.2]
      exact Or.inr ⟨x 0,x 1,x 2,hE,rfl⟩
    · rintro (rfl|⟨u,v,z,hE,rfl⟩)
      · exact Or.inl rfl
      let x:BlochVec:=![u,v,z]
      have h:=physical_lambda_tangent_scalars h ε hh ⟨he.1.le,he.2.le⟩ x
      refine Or.inr ⟨bLin x,bLin_herm x,bLin_tr x,?_,?_⟩
      · rw [h.2];exact hE
      · rw [h.1,h.2];rfl
  have H:sSup S=Real.tanh h/h:=tangent_exact h ε hh he
  have hp:0<Real.tanh h/h:=div_pos (tanh_mem h hh).1 hh
  have hspos : 0<Real.tanh h := (tanh_mem h hh).1
  have hS:S.Nonempty:=⟨_,1,0,0,by unfold tangentEnergy; simp <;> positivity,rfl⟩
  have hfix:=lambdaChannel_fixed h ε ⟨he.1.le,he.2.le⟩
  have hτ:=referenceDensity_faithful h
  have hB:BddAbove (tangentSet C τ):=by
    refine ⟨coefficient C τ,?_⟩
    rintro v (rfl|⟨X,hX,htr,hE,rfl⟩)
    · exact (coefficient_nonneg_le_one C τ hfix hτ).1
    · exact (div_le_iff₀ hE).2 (tangent_point_bound C τ hfix hτ X hX htr)
  unfold tangentCoefficient
  change sSup (tangentSet C τ)=_
  rw [heq]
  have hB':BddAbove S:=hB.mono (by rw [heq];exact subset_insert _ _)
  apply le_antisymm
  · apply csSup_le ⟨0,mem_insert _ _⟩
    rintro v (rfl|hv)
    · exact hp.le
    · rw [←H];exact le_csSup hB' hv
  · rw [←H]
    apply csSup_le hS
    intro v hv
    rw [heq] at hB
    exact le_csSup hB (Or.inr hv)

theorem finite_primitive_full_theorem :
    coefficient (lambdaChannel (7/2) (1/1000) (by norm_num)) (referenceDensity (7/2))>8125/27042 ∧
    8125/27042>(2/7:ℝ) ∧
    2/7>coefficient (resetChannel (7/2)) (referenceDensity (7/2)) ∧
    ∀ h ε:ℝ,(hh:0<h)→(he:ε∈Ioo (0:ℝ) 1)→
      tangentCoefficient (lambdaChannel h ε ⟨he.1.le,he.2.le⟩) (referenceDensity h)=
      coefficient (resetChannel h) (referenceDensity h) ∧
      coefficient (resetChannel h) (referenceDensity h)=Real.tanh h/h := by
  obtain ⟨h1,h2,h3⟩:=finite_primitive_physical
  refine ⟨h1,h2,h3,?_⟩
  intro h ε hh he
  rw [physical_lambda_tangent h ε hh he,reset_coefficient_literal h hh]
  exact ⟨rfl,rfl⟩

end TraceEntropy.Quantum

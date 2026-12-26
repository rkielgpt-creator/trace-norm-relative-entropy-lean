module
public import TraceNormV2ExplicitProofAux
public import QuantumResolvent
public import QuantumChannel
@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Topology ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Trace against a fixed matrix is a real linear functional of a real
spectral function. This turns all log-kernel improper integrals into
finite scalar integrals, with no matrix spectral-measure assumption. -/
theorem rt_mul_spectral (A X:QMat I) (ha:A.IsHermitian) (f:ℝ→ℝ) :
    rt (X*sp ha (fun a=>(f a:ℂ)))=
      ∑ i,(((ha.eigenvectorUnitary:QMat I)ᴴ*X*(ha.eigenvectorUnitary:QMat I)) i i).re * f (ha.eigenvalues i) := by
  -- explicit diagonal entries of U* X U
  unfold sp
  let U:QMat I:=ha.eigenvectorUnitary
  let D:QMat I:=diagonal ((fun a=>(f a:ℂ)) ∘ ha.eigenvalues)
  have H:rt (X*(U*D*Uᴴ))=rt ((Uᴴ*X*U)*D):=by
    calc
      _=rt ((X*U*D)*Uᴴ):=by rw [←mul_assoc,←mul_assoc]
      _=rt (Uᴴ*(X*U*D)):=rt_mul_comm _ _
      _=_:=by rw [←mul_assoc,←mul_assoc]
  change rt (X*(U*D*Uᴴ))=_
  rw [H]
  unfold rt Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_diagonal,D,Function.comp_apply,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] <;> rfl

theorem spectral_kernel_integrable (A X:QMat I) (ha:A.IsHermitian) (f:ℝ→ℝ→ℝ)
    (hint:∀ i,IntegrableOn (f (ha.eigenvalues i)) (Ioi 0)) :
    IntegrableOn (fun s:ℝ=>rt (X*sp ha (fun a=>(f a s:ℂ)))) (Ioi 0) := by
  simp_rw [rt_mul_spectral]
  apply integrable_finsetSum
  intro i hi
  exact (hint i).const_mul _

theorem spectral_kernel_integral (A X:QMat I) (ha:A.IsHermitian) (f:ℝ→ℝ→ℝ) (g:ℝ→ℝ)
    (hint:∀ i,IntegrableOn (f (ha.eigenvalues i)) (Ioi 0))
    (he:∀ i,(∫ s in Ioi 0,f (ha.eigenvalues i) s)=g (ha.eigenvalues i)) :
    ∫ s:ℝ in Ioi 0,rt (X*sp ha (fun a=>(f a s:ℂ)))=rt (X*sp ha (fun a=>(g a:ℂ))) := by
  simp_rw [rt_mul_spectral]
  rw [integral_finsetSum _ (fun i hi=>(hint i).const_mul _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul,he]

theorem entropyKernel_trace_integral (A:QMat I) (ha:A.IsHermitian) (hp:A.PosDef) :
    ∫ s:ℝ in Ioi 0,rt (sp ha (fun a=>(entropyKernel a s:ℂ)))=entropyTrace A ha := by
  simpa only [one_mul,entropyTrace] using spectral_kernel_integral A 1 ha entropyKernel (fun a=>a*Real.log a)
    (fun i=>entropyKernel_integrable _ (hp.eigenvalues_pos i))
    (fun i=>entropyKernel_integral _ (hp.eigenvalues_pos i))

theorem entropyKernel_trace_integrable (A:QMat I) (ha:A.IsHermitian) (hp:A.PosDef) :
    IntegrableOn (fun s:ℝ=>rt (sp ha (fun a=>(entropyKernel a s:ℂ)))) (Ioi 0) := by
  simpa only [one_mul] using spectral_kernel_integrable A 1 ha entropyKernel
    (fun i=>entropyKernel_integrable _ (hp.eigenvalues_pos i))

theorem entropyDerivativeKernel_trace_integral (A H:QMat I) (ha:A.IsHermitian) (hp:A.PosDef) :
    ∫ s:ℝ in Ioi 0,rt (H*sp ha (fun a=>(entropyDerivativeKernel a s:ℂ)))=rt (H*matLog ha)+rt H := by
  rw [spectral_kernel_integral A H ha entropyDerivativeKernel (fun a=>Real.log a+1)
    (fun i=>entropyDerivativeKernel_integrable _ (hp.eigenvalues_pos i))
    (fun i=>entropyDerivativeKernel_integral _ (hp.eigenvalues_pos i))]
  simp only [Complex.ofReal_add,Complex.ofReal_one,sp_add,sp_one,mul_add,mul_one,rt_add,matLog]

theorem entropyDerivativeKernel_trace_integrable (A H:QMat I) (ha:A.IsHermitian) (hp:A.PosDef) :
    IntegrableOn (fun s:ℝ=>rt (H*sp ha (fun a=>(entropyDerivativeKernel a s:ℂ)))) (Ioi 0) :=
  spectral_kernel_integrable A H ha entropyDerivativeKernel fun i=>entropyDerivativeKernel_integrable _ (hp.eigenvalues_pos i)

theorem sp_real_scale (A:QMat I) (ha:A.IsHermitian) (c:ℝ) (f:ℝ→ℝ) :
    sp ha (fun a=>((c*f a:ℝ):ℂ))=c • sp ha (fun a=>(f a:ℂ)) := by
  calc
    _=sp ha (fun _=>(c:ℂ))*sp ha (fun a=>(f a:ℂ)):=by
      rw [sp_mul]
      apply sp_congr
      intro i
      exact Complex.ofReal_mul c (f (ha.eigenvalues i))
    _=_:=by rw [sp_real_const,Matrix.smul_mul,one_mul]

theorem entropyKernel_matrix (A:QMat I) (ha:A.IsHermitian) (hp:A.PosDef) (s:ℝ) (hs:0<s) :
    sp ha (fun a=>(entropyKernel a s:ℂ))=
      (1+s)⁻¹ • A - 1 + s • resolvent A ha s := by
  calc
    _=sp ha (fun a=>(((1+s)⁻¹*a-1+s*(a+s)⁻¹:ℝ):ℂ)):=by
      apply sp_congr
      intro i
      have h1:0<1+s:=by linarith
      have h2:0<ha.eigenvalues i+s:=by linarith [hp.eigenvalues_pos i]
      unfold entropyKernel logKernel
      congr 1
      field_simp [h1.ne',h2.ne'] <;> ring
    _=sp ha (fun a=>((1+s)⁻¹*a:ℝ)) - sp ha (fun _=>1) + sp ha (fun a=>((s*(a+s)⁻¹:ℝ):ℂ)):=by
      rw [←sp_sub,←sp_add]
      apply sp_congr
      intro i
      push_cast <;> ring
    _=_:=by rw [sp_real_scale,sp_id,sp_one,sp_real_scale] <;> rfl

theorem entropyDerivativeKernel_matrix (A:QMat I) (ha:A.IsHermitian) (hp:A.PosDef) (s:ℝ) (hs:0<s) :
    sp ha (fun a=>(entropyDerivativeKernel a s:ℂ))=
      (1+s)⁻¹ • 1 - s • (resolvent A ha s*resolvent A ha s) := by
  calc
    _=sp ha (fun a=>(((1+s)⁻¹-s*((a+s)⁻¹*(a+s)⁻¹):ℝ):ℂ)):=by
      apply sp_congr
      intro i
      rw [entropyDerivativeKernel_identity _ s (hp.eigenvalues_pos i) hs]
      congr 1
      simp [div_eq_mul_inv,pow_two,_root_.mul_inv_rev,mul_assoc]
    _=sp ha (fun _=>((1+s)⁻¹:ℝ))-sp ha (fun a=>((s*((a+s)⁻¹*(a+s)⁻¹):ℝ):ℂ)):=by
      rw [←sp_sub]
      apply sp_congr
      intro i
      push_cast <;> ring
    _=_:=by
      rw [sp_real_const,sp_real_scale]
      unfold resolvent
      rw [sp_mul]
      have he:sp ha (fun a=>(((a+s)⁻¹*(a+s)⁻¹:ℝ):ℂ))=
          sp ha (fun a=>(((a+s)⁻¹:ℝ):ℂ)*(((a+s)⁻¹:ℝ):ℂ)):=by
        apply sp_congr
        intro i
        push_cast <;> rfl
      rw [he]

/-- The exact trace Bregman integrand of x log x for actual faithful A,B.
The cancellation is algebraic and is performed before integration. -/
def bregmanIntegrand (A B:QMat I) (ha:A.IsHermitian) (hb:B.IsHermitian) (s:ℝ) : ℝ :=
  rt (sp hb (fun a=>(entropyKernel a s:ℂ))) - rt (sp ha (fun a=>(entropyKernel a s:ℂ))) -
    rt ((B-A)*sp ha (fun a=>(entropyDerivativeKernel a s:ℂ)))

theorem bregman_integrand_integrable (A B:QMat I) (ha:A.PosDef) (hb:B.PosDef) :
    IntegrableOn (bregmanIntegrand A B ha.isHermitian hb.isHermitian) (Ioi 0) := by
  exact ((entropyKernel_trace_integrable B _ hb).sub (entropyKernel_trace_integrable A _ ha)).sub
    (entropyDerivativeKernel_trace_integrable A (B-A) _ ha)

theorem bregman_integral (A B:QMat I) (ha:A.PosDef) (hb:B.PosDef) :
    ∫ s in Ioi 0,bregmanIntegrand A B ha.isHermitian hb.isHermitian s =
      entropyTrace B hb.isHermitian-entropyTrace A ha.isHermitian-rt ((B-A)*matLog ha.isHermitian)-rt (B-A) := by
  unfold bregmanIntegrand
  calc
    _ = (∫ s:ℝ in Ioi 0,rt (sp hb.isHermitian (fun a=>(entropyKernel a s:ℂ)))-
        rt (sp ha.isHermitian (fun a=>(entropyKernel a s:ℂ)))) -
        (∫ s:ℝ in Ioi 0,rt ((B-A)*sp ha.isHermitian (fun a=>(entropyDerivativeKernel a s:ℂ)))) :=
      integral_sub ((entropyKernel_trace_integrable B _ hb).sub (entropyKernel_trace_integrable A _ ha))
        (entropyDerivativeKernel_trace_integrable A (B-A) _ ha)
    _ = _ := by
      rw [integral_sub (entropyKernel_trace_integrable B _ hb) (entropyKernel_trace_integrable A _ ha),
        entropyKernel_trace_integral B _ hb,entropyKernel_trace_integral A _ ha,
        entropyDerivativeKernel_trace_integral A (B-A) _ ha]
      ring

theorem bregman_point (A B:QMat I) (ha:A.PosDef) (hb:B.PosDef) (s:ℝ) (hs:0<s) :
    bregmanIntegrand A B ha.isHermitian hb.isHermitian s=
      s*rt (resolvent A ha.isHermitian s*(B-A)*resolvent B hb.isHermitian s*(B-A)*resolvent A ha.isHermitian s) := by
  unfold bregmanIntegrand
  rw [entropyKernel_matrix B _ hb s hs,entropyKernel_matrix A _ ha s hs,
    entropyDerivativeKernel_matrix A _ ha s hs]
  let R:=resolvent A ha.isHermitian s
  let S:=resolvent B hb.isHermitian s
  have H:rt ((B-A)*(R*R))=rt (R*(B-A)*R):=by
    rw [←mul_assoc,rt_mul_comm ((B-A)*R) R,←mul_assoc]
  have he:rt (S-R+R*(B-A)*R)=rt (R*(B-A)*S*(B-A)*R):=congrArg rt
    (resolvent_second_order A B _ _ ha hb s hs.le)
  change rt ((1+s)⁻¹ • B-1+s • S)-rt ((1+s)⁻¹ • A-1+s • R)-
    rt ((B-A)*((1+s)⁻¹ • 1-s • (R*R)))=_
  have he' := congrArg (fun z:ℝ=>s*z) he
  simp only [rt_add,rt_sub,rt_smul,mul_sub,Matrix.mul_smul,mul_one] at H he' ⊢
  rw [H]
  linear_combination he'

/-- Exact finite-matrix Umegaki relative-entropy representation underlying
the BKM Hessian; it does not assume entropy differentiability. -/
theorem relativeEntropy_resolvent (ρ τ:Density I) (hρ:ρ.Faithful) (hτ:τ.Faithful) :
    relativeEntropy ρ τ=∫ s:ℝ in Ioi 0,s*rt (resolvent τ.mat τ.psd.isHermitian s*(ρ.mat-τ.mat)*
      resolvent ρ.mat ρ.psd.isHermitian s*(ρ.mat-τ.mat)*resolvent τ.mat τ.psd.isHermitian s) := by
  rw [←integral_congr_ae (f:=bregmanIntegrand τ.mat ρ.mat hτ.isHermitian hρ.isHermitian)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (fun s hs=>bregman_point τ.mat ρ.mat hτ hρ s hs)))]
  rw [bregman_integral τ.mat ρ.mat hτ hρ]
  unfold relativeEntropy
  rw [entropyTrace_eq_log τ.mat τ.psd.isHermitian,Matrix.sub_mul,rt_sub,rt_sub,ρ.rt_one,τ.rt_one]
  ring

end TraceEntropy.Quantum

module
public import TraceNormV2ExplicitProofAux
public import QuantumTangentCoefficient
public import QuantumUnitalCoefficient
@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator Topology ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {E:Type*} [Fintype E] [DecidableEq E]

theorem maximallyMixed_resolvent (s:ℝ) :
    resolvent maximallyMixed.mat maximallyMixed.psd.isHermitian s=(1/2+s)⁻¹ • (1:QMat (Fin 2)) := by
  unfold resolvent
  rw [sp_congr _ _ (fun _=>(((1/2+s)⁻¹:ℝ):ℂ))]
  · exact sp_real_const _ _ _
  · intro i; rw [show maximallyMixed.psd.isHermitian.eigenvalues i=1/2 from b0_eigenvalue i]

theorem bkm_maximallyMixed (X:QMat (Fin 2)) :
    bkm maximallyMixed.mat X maximallyMixed.psd.isHermitian=2*rt (X*X) := by
  unfold bkm bkmIntegrand
  simp_rw [maximallyMixed_resolvent,Matrix.mul_smul,Matrix.smul_mul,mul_one,rt_smul]
  have H:(fun s:ℝ=>(1/2+s)⁻¹*((1/2+s)⁻¹*rt (X*X)))=
      (fun s:ℝ=>rt (X*X)*(1/(s+1/2)^2)):=by funext s; rw [add_comm s (1/2)];simp only [one_div,←inv_pow];ring
  rw [H,integral_const_mul,reciprocal_square_integral (1/2) (by norm_num)]
  ring

theorem bLin_herm (x:BlochVec) : (bLin x).IsHermitian:=(bMat_herm x).sub (bMat_herm 0)
theorem bLin_tr (x:BlochVec) : rt (bLin x)=0:=by
  unfold bLin b0 rt;rw [Matrix.trace_sub,bMat_trace,bMat_trace];simp

theorem bLin_sq (x:BlochVec) : rt (bLin x*bLin x)=bNorm x^2/2 := by
  rw [bNorm_sq]
  unfold bLin b0 bMat rt Matrix.trace
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.succ_zero_eq_one,Fin.sum_univ_one]
  simp [TraceEntropy.Bloch.ρ,Matrix.mul_apply,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
  ring

theorem bLin_traceNorm (x:BlochVec) : traceNorm (bLin x) (bLin_herm x)=bNorm x := by
  unfold bLin traceNorm
  simpa [b0,bMat,bNorm,TraceEntropy.Bloch.hermitianTraceNorm] using
    TraceEntropy.Bloch.traceNorm_difference (x 0) (x 1) (x 2) 0 0 0 (bLin_herm x)

theorem bLin_map (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (x:BlochVec) :
    C.lin (bLin x)=bLin (blochT C x) := by
  unfold bLin
  change C.apply (bMat x-b0)=bMat (blochT C x)-b0
  rw [C.apply_sub,bT_formula C hu x,show C.apply b0=b0 from hu]

theorem unital_tangent_scalars (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (x:BlochVec) :
    tangentN C (bLin x) (bLin_herm x)=bNorm x-bNorm (blochT C x) ∧
    tangentE C maximallyMixed (bLin x) (bLin_herm x)=bNorm x^2-bNorm (blochT C x)^2 := by
  have he:traceNorm (C.lin (bLin x)) (C.positiveTP.map_hermitian (bLin x) (bLin_herm x))=
      traceNorm (bLin (blochT C x)) (bLin_herm (blochT C x)) := traceNorm_congr _ _ (bLin_map C hu x)
  unfold tangentN tangentE
  rw [he,bLin_traceNorm,bLin_traceNorm,bLin_map C hu x,bkm_maximallyMixed,bkm_maximallyMixed,bLin_sq,bLin_sq]
  constructor <;> ring

/-- The tangent supremum is attained by any least-singular direction when
s_min<1, even though the actual nonlinear coefficient is not attained at
any nonzero-radius state with positive entropy production. -/
theorem exact_unital_tangent_coefficient (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) :
    tangentCoefficient C maximallyMixed=singularFormula (leastSingular C) := by
  have hh:=tangent_coefficient_hierarchy C maximallyMixed hu maximallyMixed_faithful
  rw [unital_coefficient C hu] at hh
  refine le_antisymm hh.2.1 ?_
  have hs:=leastSingular_mem C hu
  rcases eq_or_lt_of_le hs.2 with hEq|hLt
  · simpa [singularFormula,hEq] using hh.1
  obtain ⟨n,hn,hns,_⟩:=leastSingular_attained C
  have hn':bNorm n=1:=hn
  have hE:0<tangentE C maximallyMixed (bLin n) (bLin_herm n):=by
    rw [(unital_tangent_scalars C hu n).2,hn',hns]
    nlinarith [mul_pos (sub_pos.mpr hLt) (show 0<1+leastSingular C by linarith [hs.1])]
  have hQ: (tangentN C (bLin n) (bLin_herm n))^2/
      tangentE C maximallyMixed (bLin n) (bLin_herm n)=singularFormula (leastSingular C):=by
    rw [(unital_tangent_scalars C hu n).1,(unital_tangent_scalars C hu n).2,hn',hns]
    unfold singularFormula
    have hp:0<1-(leastSingular C)^2:=by nlinarith [mul_pos (sub_pos.mpr hLt) (show 0<1+leastSingular C by linarith [hs.1])]
    field_simp [hp.ne',show 1+leastSingular C≠0 by linarith [hs.1]]
    ring
  have hmem:singularFormula (leastSingular C)∈tangentSet C maximallyMixed:=
    Or.inr ⟨bLin n,bLin_herm n,bLin_tr n,hE,hQ.symm⟩
  have hB:BddAbove (tangentSet C maximallyMixed):=by
    refine ⟨coefficient C maximallyMixed,?_⟩
    rintro a (rfl|⟨X,hX,htr,hE,rfl⟩)
    · exact (coefficient_nonneg_le_one C maximallyMixed hu maximallyMixed_faithful).1
    · exact (div_le_iff₀ hE).2 (tangent_point_bound C maximallyMixed hu maximallyMixed_faithful X hX htr)
  exact le_csSup hB hmem

/-- Exact manuscript Theorem 3.2, including both coefficients and the
strict finite-radius nonattainment and actual least-direction limit. -/
theorem exact_unital_qubit_theorem (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) :
    coefficient C maximallyMixed=singularFormula (leastSingular C) ∧
    tangentCoefficient C maximallyMixed=singularFormula (leastSingular C) ∧
    (leastSingular C<1→
      (∀ ρ:Density (Fin 2),0<Sigma C maximallyMixed ρ→
        (Delta C maximallyMixed ρ)^2/(2*Sigma C maximallyMixed ρ)<coefficient C maximallyMixed) ∧
      ∃ n∈bSphere,bNorm (blochT C n)=leastSingular C ∧
        Tendsto (unitalRatio (bNorm (blochT C n))) (𝓝[>] 0) (𝓝 (coefficient C maximallyMixed))) :=
  ⟨unital_coefficient C hu,exact_unital_tangent_coefficient C hu,unital_nonattainment_and_approach C hu⟩

end TraceEntropy.Quantum

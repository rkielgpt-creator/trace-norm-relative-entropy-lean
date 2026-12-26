module
public import TraceNormV2ExplicitProofAux
public import QuantumTangent
@[expose] public section

open Set Filter Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum

variable {I E:Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

theorem coefficient_nonneg_le_one (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) :
    0≤coefficient C τ ∧ coefficient C τ≤1 := by
  have hB:BddAbove (coefficientSet C τ):=by
    refine ⟨1,?_⟩
    rintro v (rfl|⟨ρ,hρ,rfl⟩)
    · norm_num
    · apply (div_le_iff₀ (by positivity)).2
      simpa using universal_coefficient_bound C τ ρ hfix hτ
  have hN:(coefficientSet C τ).Nonempty:=⟨0,Or.inl rfl⟩
  refine ⟨le_csSup hB (Or.inl rfl),?_⟩
  apply csSup_le hN
  rintro v (rfl|⟨ρ,hρ,rfl⟩)
  · norm_num
  · apply (div_le_iff₀ (by positivity)).2
    simpa using universal_coefficient_bound C τ ρ hfix hτ

theorem coefficient_controls (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) :
    (Delta C τ ρ)^2≤2*coefficient C τ*Sigma C τ ρ := by
  have h:=universal_coefficient_bound C τ ρ hfix hτ
  have hn:0≤Sigma C τ ρ:=by nlinarith [sq_nonneg (Delta C τ ρ)]
  rcases eq_or_lt_of_le hn with h0|hp
  · rw [←h0] at h ⊢
    simpa using h
  have hB:BddAbove (coefficientSet C τ):=by
    refine ⟨1,?_⟩
    rintro v (rfl|⟨ρ,hρ,rfl⟩)
    · norm_num
    · apply (div_le_iff₀ (by positivity)).2
      simpa using universal_coefficient_bound C τ ρ hfix hτ
  have hE:(Delta C τ ρ)^2/(2*Sigma C τ ρ)∈coefficientSet C τ:=Or.inr ⟨ρ,hp,rfl⟩
  have hle:= (div_le_iff₀ (show 0<2*Sigma C τ ρ by positivity)).1 (le_csSup hB hE)
  change (Delta C τ ρ)^2≤coefficient C τ*(2*Sigma C τ ρ) at hle
  convert hle using 1 <;> ring

def normalSigma (C:Channel I E) (τ:Density I) (X:QMat I) (hX:X.IsHermitian) (htr:rt X=0) (t:ℝ) : ℝ :=
  2*Sigma C τ (perturbation τ X hX htr t)/t^2

theorem normalSigma_limit (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful)
    (X:QMat I) (hX:X.IsHermitian) (htr:rt X=0) :
    Tendsto (normalSigma C τ X hX htr) (𝓝[>] 0) (𝓝 (tangentE C τ X hX)) := by
  obtain ⟨δ,K,hδ,hK,h⟩:=tangent_expansion C τ hfix hτ X hX htr
  apply tendsto_iff_dist_tendsto_zero.2
  have hlim:Tendsto (fun t:ℝ=>2*K*t) (𝓝[>] 0) (𝓝 0):=by
    have hi:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.const_mul (2*K)
  apply squeeze_zero' (g:=fun t:ℝ=>2*K*t) (Filter.Eventually.of_forall (fun _=>dist_nonneg)) _ hlim
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have htδ:|t|<δ:=by rw [abs_of_pos ht.1]; exact ht.2
  rcases h t htδ with ⟨hD,hS⟩
  unfold normalSigma
  rw [Real.dist_eq]
  have hp:0<t^2:=sq_pos_of_pos ht.1
  have he:2*Sigma C τ (perturbation τ X hX htr t)/t^2-tangentE C τ X hX=
      (2*(Sigma C τ (perturbation τ X hX htr t)-t^2/2*tangentE C τ X hX))/t^2:=by field_simp [hp.ne',ht.1.ne'] <;> ring
  rw [he,abs_div,abs_of_pos hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ hp).2
  rw [abs_of_pos ht.1] at hS
  nlinarith

theorem tangent_E_ge_N_sq (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful)
    (X:QMat I) (hX:X.IsHermitian) (htr:rt X=0) :
    (tangentN C X hX)^2≤tangentE C τ X hX := by
  obtain ⟨δ,K,hδ,hK,h⟩:=tangent_expansion C τ hfix hτ X hX htr
  apply ge_of_tendsto (normalSigma_limit C τ hfix hτ X hX htr)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hD:Delta C τ (perturbation τ X hX htr t)=t*tangentN C X hX :=by simpa [abs_of_pos ht.1] using (h t (by rw [abs_of_pos ht.1];exact ht.2)).1
  have hB:=universal_coefficient_bound C τ (perturbation τ X hX htr t) hfix hτ
  rw [hD] at hB
  unfold normalSigma
  apply (le_div_iff₀ (sq_pos_of_pos ht.1)).2
  nlinarith

theorem tangent_zero_E_zero_N (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful)
    (X:QMat I) (hX:X.IsHermitian) (htr:rt X=0) (he:tangentE C τ X hX=0) :
    tangentN C X hX=0 := by
  have h:=tangent_E_ge_N_sq C τ hfix hτ X hX htr
  rw [he] at h
  nlinarith [sq_nonneg (tangentN C X hX)]

theorem tangent_point_bound (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful)
    (X:QMat I) (hX:X.IsHermitian) (htr:rt X=0) :
    (tangentN C X hX)^2≤coefficient C τ*tangentE C τ X hX := by
  obtain ⟨δ,K,hδ,hK,h⟩:=tangent_expansion C τ hfix hτ X hX htr
  have hlim: Tendsto (fun t=>coefficient C τ*normalSigma C τ X hX htr t) (𝓝[>] 0)
    (𝓝 (coefficient C τ*tangentE C τ X hX)) :=(normalSigma_limit C τ hfix hτ X hX htr).const_mul _
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hD:Delta C τ (perturbation τ X hX htr t)=t*tangentN C X hX:=by simpa [abs_of_pos ht.1] using (h t (by rw [abs_of_pos ht.1];exact ht.2)).1
  have hB:=coefficient_controls C τ (perturbation τ X hX htr t) hfix hτ
  rw [hD] at hB
  unfold normalSigma
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos ht.1)).2
  convert hB using 1 <;> ring

def tangentSet (C:Channel I E) (τ:Density I) : Set ℝ :=
  {v | v=0 ∨ ∃ (X:QMat I) (hX:X.IsHermitian),rt X=0 ∧ 0<tangentE C τ X hX ∧
    v=(tangentN C X hX)^2/tangentE C τ X hX}

def tangentCoefficient (C:Channel I E) (τ:Density I) : ℝ := sSup (tangentSet C τ)

/-- Full coefficient hierarchy (10), including the empty-admissible-set
convention and separate zero-energy assertion above. -/
theorem tangent_coefficient_hierarchy (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) :
    0≤tangentCoefficient C τ ∧ tangentCoefficient C τ≤coefficient C τ ∧ coefficient C τ≤1 := by
  have hc:=coefficient_nonneg_le_one C τ hfix hτ
  have hu:∀ v∈tangentSet C τ,v≤coefficient C τ:=by
    rintro v (rfl|⟨X,hX,htr,hE,rfl⟩)
    · exact hc.1
    · exact (div_le_iff₀ hE).2 (tangent_point_bound C τ hfix hτ X hX htr)
  have hB:BddAbove (tangentSet C τ):=⟨coefficient C τ,hu⟩
  have hN:(tangentSet C τ).Nonempty:=⟨0,Or.inl rfl⟩
  exact ⟨le_csSup hB (Or.inl rfl),csSup_le hN hu,hc.2⟩

end TraceEntropy.Quantum

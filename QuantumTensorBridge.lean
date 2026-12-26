module
public import TraceNormV2ExplicitProofAux
public import QuantumTensorMatrix
@[expose] public section

open Matrix Set Finset Filter
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Topology
noncomputable section
namespace TraceEntropy.Quantum

open TraceEntropy.Composition

variable {E:Type} [Fintype E] [DecidableEq E]

@[reducible] def TensorEnv (E:Type):ℕ→Type := Nat.rec Unit (fun _ T=>E×T)
instance tensorEnvFintype : (n:ℕ)→Fintype (TensorEnv E n) := Nat.rec (motive:=fun n=>Fintype (TensorEnv E n)) (inferInstanceAs (Fintype Unit)) (fun n ih=>letI:=ih;inferInstanceAs (Fintype (E×TensorEnv E n)))
instance tensorEnvDecidableEq : (n:ℕ)→DecidableEq (TensorEnv E n) := Nat.rec (motive:=fun n=>DecidableEq (TensorEnv E n)) (inferInstanceAs (DecidableEq Unit)) (fun n ih=>letI:=ih;inferInstanceAs (DecidableEq (E×TensorEnv E n)))
theorem wireNonemptyZero : Nonempty (Wire 0) := ⟨()⟩
theorem wireNonemptySucc (n:ℕ) (h:Nonempty (Wire n)) : Nonempty (Wire (n+1)) := Nonempty.map (fun w:Wire n=>((0:Fin 2),w)) h
instance wireNonemptyQ : (n:ℕ)→Nonempty (Wire n) := Nat.rec (motive:=fun n=>Nonempty (Wire n)) wireNonemptyZero wireNonemptySucc

def identityUnitChannel : Channel Unit Unit :=
  ⟨fun _=>1,by simp⟩

def naryTensorChannel : (n:ℕ)→(Fin n→Channel (Fin 2) E)→Channel (Wire n) (TensorEnv E n)
  | 0,_=>identityUnitChannel
  | n+1,C=>tensorChannel (C 0) (naryTensorChannel n (fun i=>C i.succ))

theorem naryTensor_apply (n:ℕ) (C:Fin n→Channel (Fin 2) E) (f:Fin n→QMat (Fin 2)):
    (naryTensorChannel n C).lin (tensor n f)=tensor n (fun i=>(C i).lin (f i)):=by
  induction n with
  | zero=>
    change identityUnitChannel.apply (1:QMat Unit)=1
    simp [identityUnitChannel,Channel.apply]
  | succ n ih=>
    change (tensorChannel (C 0) (naryTensorChannel n (fun i=>C i.succ))).apply
      (f 0 ⊗ₖ tensor n (fun i=>f i.succ))=(C 0).apply (f 0) ⊗ₖ tensor n (fun i=>(C i.succ).apply (f i.succ))
    rw [tensorChannel_apply,show (naryTensorChannel n (fun i=>C i.succ)).apply (tensor n (fun i=>f i.succ))=
      tensor n (fun i=>(C i.succ).apply (f i.succ)) from ih _ _]

theorem naryTensor_unital (n:ℕ) (C:Fin n→Channel (Fin 2) E) (hu:∀ i,Fixes (C i) maximallyMixed):
    (naryTensorChannel n C).apply 1=1:=by
  induction n with
  | zero=>
    change identityUnitChannel.apply (1:QMat Unit)=1
    simp [identityUnitChannel,Channel.apply]
  | succ n ih=>
    exact tensorChannel_unital _ _ (unital_one_of_qubit_fixed (C 0) (hu 0)) (ih _ (fun i=>hu i.succ))

theorem least_bloch_directions (C:Channel (Fin 2) E):
    ∃ n∈bSphere,∃ m∈bSphere,blochT C n=leastSingular C • m:=by
  obtain ⟨n,hn,hmin,_⟩:=leastSingular_attained C
  by_cases hz:leastSingular C=0
  · have hzero:bNorm (blochT C n)=0:=hmin.trans hz
    refine ⟨n,hn,![1,0,0],by norm_num [bSphere,bNorm],?_⟩
    rw [(bNorm_eq_zero (blochT C n)).1 hzero,hz,zero_smul]
  · have hp:0<bNorm (blochT C n):=lt_of_le_of_ne (bNorm_nonneg _) (by rw [hmin];exact Ne.symm hz)
    obtain ⟨m,hm,he⟩:=bVector_normalized (blochT C n) hp
    exact ⟨n,hn,m,hm,by rwa [hmin] at he⟩

/-- The physical tensor coefficient lower bound of equation (71), with
least directions obtained from each actual Kraus map and the actual
tensor-product channel, not supplied as independent hypotheses. -/
theorem physical_tensor_tangent (n:ℕ) (hn:0<n) (C:Fin n→Channel (Fin 2) E)
    (hu:∀ i,Fixes (C i) maximallyMixed):
    singularFormula (∏ i,leastSingular (C i))≤
      tangentCoefficient (naryTensorChannel n C) (uniformDensity (Wire n)):=by
  let T:=naryTensorChannel n C
  let τ:=uniformDensity (Wire n)
  have hfix:Fixes T τ:=uniform_channel_fixed T (naryTensor_unital n C hu)
  have hτ:τ.Faithful:=uniformDensity_faithful
  let s:Fin n→ℝ:=fun i=>leastSingular (C i)
  have hs:∀ i,s i∈Icc (0:ℝ) 1:=fun i=>leastSingular_mem (C i) (hu i)
  have hp1:∏ i,s i≤1:=Finset.prod_le_one₀ (fun i _=>(hs i).1) (fun i _=>(hs i).2)
  by_cases hp:∏ i,s i=1
  · change singularFormula (∏ i,s i)≤tangentCoefficient T τ
    rw [hp]
    simpa [singularFormula] using (tangent_coefficient_hierarchy T τ hfix hτ).1
  have hp':∏ i,s i<1:=lt_of_le_of_ne hp1 hp
  choose a ha b hb hmap using fun i=>least_bloch_directions (C i)
  have ha2 (i:Fin n):(a i 0)^2+(a i 1)^2+(a i 2)^2=1:=by
    have h:=bNorm_sq (a i);rw [show bNorm (a i)=1 from ha i] at h;linarith
  have hb2 (i:Fin n):(b i 0)^2+(b i 1)^2+(b i 2)^2=1:=by
    have h:=bNorm_sq (b i);rw [show bNorm (b i)=1 from hb i] at h;linarith
  have hL (i:Fin n):
    (C i).lin (pauliHalf (a i 0) (a i 1) (a i 2))=
      (s i:ℂ) • pauliHalf (b i 0) (b i 1) (b i 2):=by
    change (C i).lin (bLin (a i))=(s i:ℂ) • bLin (b i)
    rw [bLin_map (C i) (hu i),hmap i,bLin_smul]
    rfl
  obtain ⟨X,hX,hTX,ht,hden,he⟩:=tensor_pauli_witness n hn (fun i=>a i 0) (fun i=>a i 1) (fun i=>a i 2)
    (fun i=>b i 0) (fun i=>b i 1) (fun i=>b i 2) s ha2 hb2 hs
    (fun i=>(C i).lin) T.lin (naryTensor_apply n C) hL hp'
  have htr:rt X=0:=by simp [rt,ht]
  have hE:0<tangentE T τ X hX:=by
    unfold tangentE τ
    rw [uniform_bkm_eq_maxmixQ X hX,uniform_bkm_eq_maxmixQ (T.lin X) hTX]
    exact hden
  have hQ:(tangentN T X hX)^2/tangentE T τ X hX=singularFormula (∏ i,s i):=by
    unfold tangentN tangentE τ
    rw [uniform_bkm_eq_maxmixQ X hX,uniform_bkm_eq_maxmixQ (T.lin X) hTX]
    exact he
  have hB:BddAbove (tangentSet T τ):=by
    refine ⟨coefficient T τ,?_⟩
    rintro v (rfl|⟨Y,hY,hYtr,hYE,rfl⟩)
    · exact (coefficient_nonneg_le_one T τ hfix hτ).1
    · exact (div_le_iff₀ hYE).2 (tangent_point_bound T τ hfix hτ Y hY hYtr)
  exact le_csSup hB (Or.inr ⟨X,hX,htr,hE,hQ.symm⟩)

/-- The hyperbolic formula is literal when every least singular value is
strictly positive. The product formula above covers zero values without
totalizing the infinite artanh limit. -/
theorem physical_tensor_hyperbolic (n:ℕ) (hn:0<n) (C:Fin n→Channel (Fin 2) E)
    (hu:∀ i,Fixes (C i) maximallyMixed) (hs:∀ i,0<leastSingular (C i)):
    Real.tanh (∑ i,Real.artanh (coefficient (C i) maximallyMixed))≤
      tangentCoefficient (naryTensorChannel n C) (uniformDensity (Wire n)):=by
  simp_rw [unital_coefficient _ (hu _)]
  have H:=hyperbolic_product n (fun i=>leastSingular (C i)) (fun i=>⟨hs i,(leastSingular_mem (C i) (hu i)).2⟩)
  change Real.tanh (∑ i,Real.artanh (c (leastSingular (C i))))≤tangentCoefficient (naryTensorChannel n C) (uniformDensity (Wire n))
  rw [←H]
  exact physical_tensor_tangent n hn C hu

theorem physical_repeated_tensor_limit (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed)
    (hs:leastSingular C<1):
    Tendsto (fun n:ℕ=>tangentCoefficient (naryTensorChannel n (fun _=>C)) (uniformDensity (Wire n))) atTop (𝓝 1):=by
  have hlim:=repeated_nonisometric_limit (leastSingular C) ⟨(leastSingular_mem C hu).1,hs⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simpa [TraceEntropy.Composition.c,singularFormula] using physical_tensor_tangent n hn (fun _=>C) (fun _=>hu)
  · apply Filter.Eventually.of_forall
    intro n
    let T:=naryTensorChannel n (fun _=>C)
    let τ:=uniformDensity (Wire n)
    have hfix:Fixes T τ:=uniform_channel_fixed T (naryTensor_unital n (fun _=>C) (fun _=>hu))
    exact (tangent_coefficient_hierarchy T τ hfix uniformDensity_faithful).2.1.trans
      (tangent_coefficient_hierarchy T τ hfix uniformDensity_faithful).2.2

/-- Literal dimension-independent obstruction at the end of Section 9:
under repeated nonisometric unital factors neither tangent nor global
coefficient admits a uniform strict upper bound below one. -/
theorem physical_no_dimension_free_strict_bound (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed)
    (hs:leastSingular C<1) (c:ℝ) (hc:c<1):
    ∃ n:ℕ,0<n∧
      c<tangentCoefficient (naryTensorChannel n (fun _=>C)) (uniformDensity (Wire n))∧
      c<coefficient (naryTensorChannel n (fun _=>C)) (uniformDensity (Wire n)):=by
  have hlim:=physical_repeated_tensor_limit C hu hs
  have hev:=((tendsto_order.1 hlim).1 c hc).and (eventually_gt_atTop (0:ℕ))
  obtain ⟨n,hc',hn⟩:=hev.exists
  let T:=naryTensorChannel n (fun _=>C)
  let τ:=uniformDensity (Wire n)
  have hfix:Fixes T τ:=uniform_channel_fixed T (naryTensor_unital n (fun _=>C) (fun _=>hu))
  exact ⟨n,hn,hc',hc'.trans_le (tangent_coefficient_hierarchy T τ hfix uniformDensity_faithful).2.1⟩

end TraceEntropy.Quantum

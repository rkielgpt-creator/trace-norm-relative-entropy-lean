module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.Compact
@[expose] public section
namespace TraceEntropy.ExplicitProofAux instance (priority := 2000) natAtLeastTwoTwo : Nat.AtLeastTwo (1+1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0) instance (priority := 2000) natNeZeroTwo : @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := @Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) instance (priority := 2000) natNeZeroThree : @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := @Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) end TraceEntropy.ExplicitProofAux
noncomputable section
section QuantumCanonical
open Matrix Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder Topology Kronecker
namespace TraceEntropy.Binary
def rel (z c:ℝ):ℝ:=z*(Real.log z-Real.log c)
namespace Experiment
def binaryKL (a x:ℝ):ℝ:=rel x a+rel (1-x) (1-a)
end Experiment end TraceEntropy.Binary
namespace TraceEntropy.Universal
open TraceEntropy.Binary TraceEntropy.Binary.Experiment
open Finset
def binaryDecrement (a t:ℝ):ℝ:=binaryKL a (a+t)
def binaryDomain (t:ℝ):Set ℝ:=Ioc 0 (1-t)
def binaryValues (t:ℝ):Set ℝ:=(fun a=>binaryDecrement a t) '' binaryDomain t
def L (V:ℝ):ℝ:=sInf (binaryValues (V/2))
theorem L_attained (V:ℝ) (hV:0<V) (hV':V<2):∃ a∈binaryDomain (V/2),L V=binaryDecrement a (V/2):=by sorry
theorem L_zero : L 0=0:=by sorry
theorem L_pinsker (V:ℝ) (hV:0≤V) (hV':V<2):V^2/2≤L V:=by sorry
theorem L_mono (V W:ℝ) (hV:0≤V) (hVW:V≤W) (hW:W<2):L V≤L W:=by sorry
variable {X:Type*} [Fintype X] [DecidableEq X]
def law (p:X→ℝ):Prop:=(∀ i,0≤p i)∧∑ i,p i=1
def absDistance (p q:X→ℝ):ℝ:=∑ i,|p i-q i|
def kl (p q:X→ℝ):ℝ:=∑ i,rel (p i) (q i)
def positiveEvent (p q:X→ℝ):Finset X:=univ.filter fun i=>q i<p i
theorem event_distance (p q:X→ℝ) (hp:law p) (hq:law q):absDistance p q=2*(∑ i∈positiveEvent p q,(p i-q i)):=by sorry
theorem finite_kl_envelope (p q:X→ℝ) (hp:law p) (hq:law q) (hz:∀ i,q i=0→p i=0) (hV:absDistance p q<2):L (absDistance p q)≤kl p q:=by sorry
end TraceEntropy.Universal
namespace TraceEntropy.Bloch
abbrev QubitMatrix:=Matrix (Fin 2) (Fin 2) ℂ
def φ (r:ℝ):ℝ:=((1+r)*Real.log (1+r)+(1-r)*Real.log (1-r))/2
def ρ (u v z:ℝ):QubitMatrix:= !![((1+z:ℝ):ℂ)/2,((u:ℂ)-(v:ℂ)*Complex.I)/2; ((u:ℂ)+(v:ℂ)*Complex.I)/2,((1-z:ℝ):ℂ)/2]
def tauWeight (h:ℝ) (i:Fin 2):ℝ:=if i=0 then (1+Real.tanh h)/2 else (1-Real.tanh h)/2
def transition (h ε:ℝ) (i j:Fin 2):ℝ:=(1-ε)*(if i=j then 1 else 0)+ε*tauWeight h i
def kraus (h ε:ℝ) (i j:Fin 2):QubitMatrix:= Matrix.of fun a b=>if a=i ∧ b=j then (Real.sqrt (transition h ε i j):ℂ) else 0
theorem kraus_complete (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1): (∑ i:Fin 2,∑ j:Fin 2,(kraus h ε i j)ᴴ*kraus h ε i j)=(1:QubitMatrix):=by sorry
def halfDisk:Set (ℝ×ℝ):={w | 0≤w.1∧w.1^2+w.2^2≤1}
def radius (w:ℝ×ℝ):ℝ:=Real.sqrt (w.1^2+w.2^2)
def refDistance (s:ℝ) (w:ℝ×ℝ):ℝ:=Real.sqrt (w.1^2+(s-w.2)^2)
def cohLoss (s:ℝ) (w:ℝ×ℝ):ℝ:=refDistance s w-|s-w.2|
def cohDef (w:ℝ×ℝ):ℝ:=φ (radius w)-φ |w.2|
def coherenceQuotient (s:ℝ) (w:ℝ×ℝ):ℝ:=if w.1=0 then 0 else (cohLoss s w)^2/(2*cohDef w)
def L (w:ℝ×ℝ):ℝ:=coherenceQuotient 1 w
def Lstar : ℝ:=sSup (L '' halfDisk)
def τ (h : ℝ) : QubitMatrix := ρ 0 0 (Real.tanh h)
def Λ (h ε : ℝ) (A : QubitMatrix) : QubitMatrix := ((1-ε:ℝ):ℂ) • Matrix.diagonal (fun i=>A i i) + ((ε:ℂ)*A.trace) • τ h
def outZ (h ε z : ℝ) : ℝ := (1-ε)*z+ε*Real.tanh h
def loss (h ε : ℝ) (w : ℝ×ℝ) : ℝ := refDistance (Real.tanh h) w-(1-ε)*|Real.tanh h-w.2|
def production (h ε : ℝ) (w : ℝ×ℝ) : ℝ := φ (radius w)-φ (outZ h ε w.2)+h*ε*(Real.tanh h-w.2)
def ratio (h ε : ℝ) (w : ℝ×ℝ) : ℝ := (loss h ε w)^2/(2*production h ε w)
def LambdaCoefficient (h ε : ℝ) : ℝ := sSup (insert 0 {v:ℝ|∃ w∈halfDisk,0<production h ε w∧v=ratio h ε w})
def Qbkm (h u v z : ℝ) : ℝ := h/Real.tanh h*(u^2+v^2)+z^2/(1-(Real.tanh h)^2)
def tangentEnergy (h ε u v z : ℝ) : ℝ := h/Real.tanh h*(u^2+v^2)+ε*(2-ε)*z^2/(1-(Real.tanh h)^2)
def tangentLoss (ε u v z : ℝ) : ℝ := Real.sqrt (u^2+v^2+z^2)-(1-ε)*|z|
end TraceEntropy.Bloch
namespace TraceEntropy.Composition
def Wire : ℕ→Type | 0=>Unit | n+1=>Fin 2×Wire n
instance wireFintype : (n:ℕ)→Fintype (Wire n)
  | 0=>inferInstanceAs (Fintype Unit)
  | n+1=>by
    letI:=wireFintype n
    exact inferInstanceAs (Fintype (Fin 2×Wire n))
instance wireDecidableEq : (n:ℕ)→DecidableEq (Wire n)
  | 0=>inferInstanceAs (DecidableEq Unit)
  | n+1=>by
    letI:=wireDecidableEq n
    exact inferInstanceAs (DecidableEq (Fin 2×Wire n))
end TraceEntropy.Composition
namespace TraceEntropy.Quantum.Strip
def zexp (a:ℝ):ℂ:=Complex.exp ((a:ℂ)*Complex.I)
def unitMeasure : Measure ℝ := volume.restrict (Ioo 0 1)
def limitingParam (v:ℝ):ℝ:=-(Real.log ((1-v)/v))/Real.pi
end TraceEntropy.Quantum.Strip
namespace TraceEntropy.Quantum section QSpec
abbrev QMat (I:Type*):=Matrix I I ℂ
variable {I:Type*} [Fintype I] [DecidableEq I]
def rt (A:QMat I):ℝ:=A.trace.re
structure Density (I:Type*) [Fintype I] where
  mat:QMat I
  psd:mat.PosSemidef
  trace_one:mat.trace=1
def Density.Faithful (ρ:Density I):Prop:=ρ.mat.PosDef theorem Density.matHermitianCertificate (ρ:Density I):ρ.mat.IsHermitian:=ρ.psd.isHermitian
variable {A:QMat I} (h:A.IsHermitian)
def sp (f:ℝ→ℂ):QMat I:=
  let U:QMat I:=h.eigenvectorUnitary
  U*diagonal (f ∘ h.eigenvalues)*Uᴴ
def matLog := sp h (fun a=>(Real.log a:ℂ))
def entropyTrace (A:QMat I) (ha:A.IsHermitian):ℝ:=rt (sp ha fun a=>((a*Real.log a:ℝ):ℂ))
def relativeEntropy (ρ τ:Density I):ℝ:= entropyTrace ρ.mat ρ.matHermitianCertificate-rt (ρ.mat*matLog τ.matHermitianCertificate)
def traceNorm (A:QMat I) (ha:A.IsHermitian):ℝ:=∑ i,|ha.eigenvalues i|
def helstrom (A:QMat I) (ha:A.IsHermitian):=sp ha (fun a=>if 0<a then 1 else 0)
def power (z:ℂ):QMat I:=sp h (fun a=>Complex.exp (z*(Real.log a:ℂ))) end QSpec section QChannel variable {I:Type*} [Fintype I] [DecidableEq I] variable {E:Type*} [Fintype E] [DecidableEq E]
structure Channel (I E:Type*) [Fintype I] [DecidableEq I] [Fintype E] where
  K:E→QMat I
  krausTP:∑ e,(K e)ᴴ*K e=1
namespace Channel
variable (C:Channel I E)
def apply (A:QMat I):QMat I:=∑ e,C.K e*A*(C.K e)ᴴ
def adjoint (A:QMat I):QMat I:=∑ e,(C.K e)ᴴ*A*C.K e
theorem apply_add (A B:QMat I):C.apply (A+B)=C.apply A+C.apply B:=by sorry
theorem apply_smul (c:ℂ) (A:QMat I):C.apply (c • A)=c • C.apply A:=by sorry
theorem apply_psd (A:QMat I) (hA:A.PosSemidef):(C.apply A).PosSemidef:=by sorry
theorem apply_trace (A:QMat I):(C.apply A).trace=A.trace:=by sorry
def lin : QMat I→ₗ[ℂ] QMat I where
  toFun:=C.apply
  map_add':=C.apply_add
  map_smul':=C.apply_smul
def state (ρ:Density I):Density I:=⟨C.apply ρ.mat,C.apply_psd _ ρ.psd,by rw [C.apply_trace,ρ.trace_one]⟩
end Channel
structure PositiveTP (I:Type*) [Fintype I] [DecidableEq I] where
  lin:QMat I→ₗ[ℂ] QMat I
  positive:∀ A,A.PosSemidef→(lin A).PosSemidef
  trace_preserving:∀ A,(lin A).trace=A.trace
def Channel.positiveTP (C:Channel I E):PositiveTP I:=⟨C.lin,C.apply_psd,C.apply_trace⟩
namespace PositiveTP
variable (F:PositiveTP I)
theorem map_hermitian (A:QMat I) (ha:A.IsHermitian):(F.lin A).IsHermitian:=by sorry
def state (ρ:Density I):Density I:= ⟨F.lin ρ.mat,F.positive _ ρ.psd,by rw [F.trace_preserving,ρ.trace_one]⟩
end PositiveTP
def distance (ρ σ:Density I):ℝ:=traceNorm (ρ.mat-σ.mat) (ρ.matHermitianCertificate.sub σ.matHermitianCertificate)
def Delta (C:Channel I E) (τ ρ:Density I):ℝ:=distance ρ τ-distance (C.state ρ) τ
def Sigma (C:Channel I E) (τ ρ:Density I):ℝ:=relativeEntropy ρ τ-relativeEntropy (C.state ρ) τ
def Fixes (C:Channel I E) (τ:Density I):Prop:=C.apply τ.mat=τ.mat
theorem Delta_nonneg (C:Channel I E) (τ ρ:Density I) (h:Fixes C τ) : 0≤Delta C τ ρ:=by sorry
def coefficientSet (C:Channel I E) (τ:Density I):Set ℝ:= {v | v=0 ∨ ∃ ρ:Density I,0<Sigma C τ ρ ∧ v=(Delta C τ ρ)^2/(2*Sigma C τ ρ)}
def coefficient (C:Channel I E) (τ:Density I):ℝ:=sSup (coefficientSet C τ) end QChannel section QRecovery variable {I E:Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
def petzLeft (τ:Density I) (t:ℝ):=power τ.matHermitianCertificate ((1-(t:ℂ)*Complex.I)/2)
def petzInverse (τ:Density I) (t:ℝ):=power τ.matHermitianCertificate (-((1-(t:ℂ)*Complex.I)/2))
def rotated (C:Channel I E) (τ:Density I) (t:ℝ) (A:QMat I):QMat I:= petzLeft τ t*C.adjoint (petzInverse τ t*A*(petzInverse τ t)ᴴ)*(petzLeft τ t)ᴴ
def recoveredMap (C:Channel I E) (τ:Density I) (A:QMat I):QMat I:= fun i j=>∫ v,rotated C τ (Strip.limitingParam v) A i j ∂Strip.unitMeasure
theorem recovered_add (C:Channel I E) (τ:Density I) (A B:QMat I): recoveredMap C τ (A+B)=recoveredMap C τ A+recoveredMap C τ B:=by sorry
theorem recovered_smul (C:Channel I E) (τ:Density I) (c:ℂ) (A:QMat I): recoveredMap C τ (c • A)=c • recoveredMap C τ A:=by sorry
theorem recovered_psd (C:Channel I E) (τ:Density I) (A:QMat I) (ha:A.PosSemidef): (recoveredMap C τ A).PosSemidef:=by sorry
theorem recovered_trace (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) (A:QMat I): (recoveredMap C τ A).trace=A.trace:=by sorry
theorem recovered_fixed (C:Channel I E) (τ:Density I) (hτ:τ.Faithful) : recoveredMap C τ τ.mat=τ.mat:=by sorry
def recoveryTP (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful):PositiveTP I where
  lin:={toFun:=recoveredMap C τ,map_add':=recovered_add C τ,map_smul':=recovered_smul C τ}
  positive:=recovered_psd C τ
  trace_preserving:=recovered_trace C τ hfix hτ
def recoveredState (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful):Density I:= (recoveryTP C τ hfix hτ).state (C.state ρ)
theorem Delta_le_recovery (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) : Delta C τ ρ≤distance ρ (recoveredState C τ ρ hfix hτ):=by sorry
def expect (P:QMat I) (ρ:Density I):ℝ:=rt (P*ρ.mat)
open TraceEntropy.Universal
theorem recovery_variational (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) (M:QMat I) (hm:M.PosDef): rt (ρ.mat*matLog hm.isHermitian)-Sigma C τ ρ ≤ rt (M*recoveredMap C τ (C.apply ρ.mat))-1 :=by sorry
theorem universal_envelope (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful): Sigma C τ ρ≥TraceEntropy.Universal.L (Delta C τ ρ):=by sorry
theorem binary_law_envelope_sharp (V:ℝ) (hV:V∈Ico (0:ℝ) 2): ∃ p q:Fin 2→ℝ,TraceEntropy.Universal.law p∧TraceEntropy.Universal.law q∧ (∀ i,0<q i)∧TraceEntropy.Universal.absDistance p q=V∧TraceEntropy.Universal.kl p q=TraceEntropy.Universal.L V:=by sorry
def allFiniteKLValues (V:ℝ):Set ℝ := {v | ∃ n:ℕ,∃ p q:Fin n→ℝ, TraceEntropy.Universal.law p∧TraceEntropy.Universal.law q∧(∀i,q i=0→p i=0)∧ TraceEntropy.Universal.absDistance p q=V∧v=TraceEntropy.Universal.kl p q}
theorem exact_finite_kl_inf (V:ℝ) (hV:V∈Ico (0:ℝ) 2): sInf (allFiniteKLValues V)=TraceEntropy.Universal.L V := by sorry
theorem universal_envelope_sharp (V:ℝ) (hV:V∈Ico (0:ℝ) 2): ∃ (C:Channel (Fin 2) (Fin 2×Fin 2)) (τ ρ:Density (Fin 2)), τ.Faithful∧Fixes C τ∧Delta C τ ρ=V∧Sigma C τ ρ=TraceEntropy.Universal.L V:=by sorry
theorem recovered_mass_hierarchy (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful):
    let ω:=recoveredState C τ ρ hfix hτ
    let A:=ρ.mat-ω.mat
    let hA:=ρ.psd.isHermitian.sub ω.psd.isHermitian
    let q:=expect (helstrom A hA) ω
    let d:=distance ρ ω
    Sigma C τ ρ≥binaryDecrement q (d/2)∧
    binaryDecrement q (d/2)≥binaryDecrement q (Delta C τ ρ/2)∧
    binaryDecrement q (Delta C τ ρ/2)≥TraceEntropy.Universal.L (Delta C τ ρ):=by sorry
theorem universal_coefficient_bound (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful): (Delta C τ ρ)^2≤2*Sigma C τ ρ:=by sorry end QRecovery section QResolvent variable {I:Type*} [Fintype I] [DecidableEq I]
def resolvent (A:QMat I) (ha:A.IsHermitian) (s:ℝ):QMat I:=sp ha (fun a=>((a+s)⁻¹:ℝ))
def scalarShift (A:QMat I) (s:ℝ):QMat I:=A+s • 1
theorem resolvent_left (A:QMat I) (ha:A.IsHermitian) (hp:A.PosDef) (s:ℝ) (hs:0≤s): scalarShift A s*resolvent A ha s=1:=by sorry
theorem resolvent_right (A:QMat I) (ha:A.IsHermitian) (hp:A.PosDef) (s:ℝ) (hs:0≤s): resolvent A ha s*scalarShift A s=1:=by sorry
def bkmIntegrand (A X:QMat I) (ha:A.IsHermitian) (s:ℝ):ℝ:=rt (X*resolvent A ha s*X*resolvent A ha s)
def bkm (A X:QMat I) (ha:A.IsHermitian):ℝ:=∫ s in Ioi 0,bkmIntegrand A X ha s
open scoped Matrix.Norms.L2Operator in
def bkmOperator (A X:QMat I) (ha:A.IsHermitian):QMat I:= ∫ s:ℝ in Ioi 0,resolvent A ha s*X*resolvent A ha s
theorem bkm_literal_integral (A X:QMat I) (ha:A.PosDef): bkm A X ha.isHermitian=rt (X*bkmOperator A X ha.isHermitian):=by sorry end QResolvent section QTangent variable {I E:Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
def perturbation (τ:Density I) (X:QMat I) (hX:X.IsHermitian) (htr:rt X=0) (t:ℝ):Density I:=by
  classical
  exact if hp:(τ.mat+t • X).PosDef then ⟨τ.mat+t • X,hp.posSemidef,by
    have hx:X.trace=0:=by
      have him:(X.trace).im=0:=by
        have H:star X.trace=X.trace:=by rw [←Matrix.trace_conjTranspose,hX.eq]
        exact Complex.conj_eq_iff_im.mp H
      exact Complex.ext htr him
    rw [Matrix.trace_add,Matrix.trace_smul,τ.trace_one,hx,smul_zero,add_zero]⟩ else τ
def tangentN (C:Channel I E) (X:QMat I) (hX:X.IsHermitian):ℝ:= traceNorm X hX-traceNorm (C.lin X) (C.positiveTP.map_hermitian X hX)
def tangentE (C:Channel I E) (τ:Density I) (X:QMat I) (hX:X.IsHermitian):ℝ:= bkm τ.mat X τ.matHermitianCertificate-bkm τ.mat (C.lin X) τ.matHermitianCertificate
theorem tangent_expansion (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) (X:QMat I) (hX:X.IsHermitian) (htr:rt X=0):
    ∃ δ K:ℝ,0<δ ∧ 0≤K ∧ ∀ t:ℝ,|t|<δ →
      let ρ:=perturbation τ X hX htr t
      Delta C τ ρ=|t| * tangentN C X hX ∧
      |Sigma C τ ρ-t^2/2*tangentE C τ X hX|≤K* |t| ^ 3:=by sorry
def tangentSet (C:Channel I E) (τ:Density I):Set ℝ:= {v | v=0 ∨ ∃ (X:QMat I) (hX:X.IsHermitian),rt X=0 ∧ 0<tangentE C τ X hX ∧ v=(tangentN C X hX)^2/tangentE C τ X hX}
def tangentCoefficient (C:Channel I E) (τ:Density I):ℝ:=sSup (tangentSet C τ)
theorem coefficient_controls (C:Channel I E) (τ ρ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) : (Delta C τ ρ)^2≤2*coefficient C τ*Sigma C τ ρ:=by sorry
theorem tangent_coefficient_hierarchy (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful): 0≤tangentCoefficient C τ ∧ tangentCoefficient C τ≤coefficient C τ ∧ coefficient C τ≤1:=by sorry
theorem tangent_zero_E_zero_N (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful) (X:QMat I) (hX:X.IsHermitian) (htr:rt X=0) (he:tangentE C τ X hX=0): tangentN C X hX=0:=by sorry
end QTangent open TraceEntropy.Bloch
abbrev BlochVec:=Fin 3→ℝ
def bNorm (x:BlochVec):ℝ:=Real.sqrt ((x 0)^2+(x 1)^2+(x 2)^2)
def inBall (x:BlochVec):Prop:=bNorm x≤1
def bSphere:Set BlochVec:={x | bNorm x=1}
theorem bNorm_smul (a:ℝ) (x:BlochVec):bNorm (a • x)=|a| * bNorm x:=by sorry
def bMat (x:BlochVec):QMat (Fin 2):=TraceEntropy.Bloch.ρ (x 0) (x 1) (x 2)
def b0:QMat (Fin 2):=bMat 0
def bLin (x:BlochVec):QMat (Fin 2):=bMat x-b0
theorem bLin_herm (x:BlochVec) : (bLin x).IsHermitian:=by sorry
def bExtract (A:QMat (Fin 2)):BlochVec:=![2*(A 0 1).re,-2*(A 0 1).im,(A 0 0).re-(A 1 1).re]
theorem bMat_trace (x:BlochVec):(bMat x).trace=1:=by sorry
theorem bMat_psd_iff (x:BlochVec):(bMat x).PosSemidef↔inBall x:=by sorry
def bDensity (x:BlochVec) (h:inBall x):Density (Fin 2):=⟨bMat x,(bMat_psd_iff x).2 h,bMat_trace x⟩
theorem zeroInBallCertificate : inBall (0 : BlochVec) := let e : @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) := @zero_pow Real Real.instMonoidWithZero (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (Nat.succ_ne_zero (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))); let h1 : @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) := @congrArg₂ Real Real Real (fun (a b : Real) => @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) a b) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@congrArg₂ Real Real Real (fun (a b : Real) => @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) a b) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) e e) e; let h2 : @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) := @Eq.trans Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real (@AddZero.toAdd Real (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real Real.instAddMonoid)))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@AddZero.toZero Real (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real Real.instAddMonoid))))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@congrArg Real Real (@HAdd.hAdd Real Real Real (@instHAdd Real (@AddZero.toAdd Real (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real Real.instAddMonoid)))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@AddZero.toZero Real (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real Real.instAddMonoid))))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (fun (a : Real) => @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) a (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@zero_add Real (@AddMonoid.toAddZeroClass Real Real.instAddMonoid) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) (@zero_add Real (@AddMonoid.toAddZeroClass Real Real.instAddMonoid) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))); let h3 : @Eq Real (Real.sqrt (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) := @Eq.trans Real (Real.sqrt (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@congrArg Real Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) Real.sqrt (@Eq.trans Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) h1 h2)) Real.sqrt_zero; have this : @LE.le Real Real.instLE (Real.sqrt (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) := @Eq.mpr (@LE.le Real Real.instLE (Real.sqrt (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@congrArg Real Prop (Real.sqrt (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (fun (a : Real) => @LE.le Real Real.instLE a (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) h3) (have this : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) := @zero_le_one Real Real.instZero Real.instOne Real.instLE Real.instZeroLEOneClass; this); this
def maximallyMixed:Density (Fin 2):=bDensity 0 zeroInBallCertificate
theorem bExtract_add (A B:QMat (Fin 2)):bExtract (A+B)=bExtract A+bExtract B:=by sorry
theorem bExtract_smul (a:ℝ) (A:QMat (Fin 2)):bExtract (a • A)=a • bExtract A:=by sorry
theorem bLin_add (x y:BlochVec):bLin (x+y)=bLin x+bLin y:=by sorry
theorem bLin_smul (a:ℝ) (x:BlochVec):bLin (a • x)=a • bLin x:=by sorry section QUnital variable {E:Type*} [Fintype E] [DecidableEq E]
def blochT (C:Channel (Fin 2) E):BlochVec→ₗ[ℝ] BlochVec where
  toFun x:=bExtract (C.apply (bLin x))
  map_add' x y:=by rw [bLin_add,C.apply_add,bExtract_add]
  map_smul' a x:=by
    change bExtract (C.apply (bLin (a • x)))=a • bExtract (C.apply (bLin x))
    rw [bLin_smul]
    change bExtract (C.apply ((a:ℂ) • bLin x))=_
    rw [C.apply_smul]
    exact bExtract_smul a _
def leastSingular (C:Channel (Fin 2) E):ℝ:=sInf ((fun x=>bNorm (blochT C x)) '' bSphere)
theorem unital_exact_scalars (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (x:BlochVec) (hx:inBall x): Delta C maximallyMixed (bDensity x hx)=bNorm x-bNorm (blochT C x) ∧ Sigma C maximallyMixed (bDensity x hx)=φ (bNorm x)-φ (bNorm (blochT C x)):=by sorry
def unitalRatio (q r:ℝ):ℝ:=(r*(1-q))^2/(2*(φ r-φ (q*r)))
def singularFormula (s:ℝ):ℝ:=(1-s)/(1+s)
theorem unital_tangent_scalars (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (x:BlochVec) : tangentN C (bLin x) (bLin_herm x)=bNorm x-bNorm (blochT C x) ∧ tangentE C maximallyMixed (bLin x) (bLin_herm x)=bNorm x^2-bNorm (blochT C x)^2:=by sorry
theorem exact_unital_qubit_theorem (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed): coefficient C maximallyMixed=singularFormula (leastSingular C) ∧ tangentCoefficient C maximallyMixed=singularFormula (leastSingular C) ∧ (leastSingular C<1→ (∀ ρ:Density (Fin 2),0<Sigma C maximallyMixed ρ→ (Delta C maximallyMixed ρ)^2/(2*Sigma C maximallyMixed ρ)<coefficient C maximallyMixed) ∧ ∃ n∈bSphere,bNorm (blochT C n)=leastSingular C ∧ Tendsto (unitalRatio (bNorm (blochT C n))) (𝓝[>] 0) (𝓝 (coefficient C maximallyMixed))):=by sorry
def radialDensity (n:BlochVec) (hn:n∈bSphere) (r:ℝ):Density (Fin 2):=by
  classical
  exact if hr:r∈Icc (0:ℝ) 1 then bDensity (r • n) (by
    unfold inBall
    rw [bNorm_smul,abs_of_nonneg hr.1,show bNorm n=1 from hn,mul_one]
    exact hr.2) else maximallyMixed
theorem unital_actual_approach (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (hs:leastSingular C<1): ∃ n:BlochVec,∃ hn:n∈bSphere,bNorm (blochT C n)=leastSingular C ∧ Tendsto (fun r=>distance (radialDensity n hn r) maximallyMixed) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun r=>(Delta C maximallyMixed (radialDensity n hn r))^2/ (2*Sigma C maximallyMixed (radialDensity n hn r))) (𝓝[>] 0) (𝓝 (coefficient C maximallyMixed)):=by sorry end QUnital
def pauliMin (ell:BlochVec):ℝ:=min |ell 0| (min |ell 1| |ell 2|)
def pauliOperator (i:Fin 4):QMat (Fin 2):= ![1, !![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]] i
def actualPauliK (p:Fin 4→ℝ) (i:Fin 4):QMat (Fin 2):=((Real.sqrt (p i)):ℂ) • pauliOperator i
theorem pauliK_tp (p:Fin 4→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1): ∑ i,(actualPauliK p i)ᴴ*actualPauliK p i=(1:QMat (Fin 2)):=by sorry
def actualPauliChannel (p:Fin 4→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1):Channel (Fin 2) (Fin 4):= ⟨actualPauliK p,pauliK_tp p hp hs⟩
def pauliMultipliers (p:Fin 4→ℝ):BlochVec:=![p 0+p 1-p 2-p 3,p 0-p 1+p 2-p 3,p 0-p 1-p 2+p 3]
theorem actualPauli_coefficient (p:Fin 4→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1): coefficient (actualPauliChannel p hp hs) maximallyMixed=singularFormula (pauliMin (pauliMultipliers p)) ∧ tangentCoefficient (actualPauliChannel p hp hs) maximallyMixed=singularFormula (pauliMin (pauliMultipliers p)):=by sorry
section QAncilla variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def ancillaBlock (A:QMat (I×J)) (j k:J):QMat I:=fun a b=>A (a,j) (b,k)
def ancillaExtension (F:QMat I→QMat I) (A:QMat (I×J)):QMat (I×J):=fun a b=>F (ancillaBlock A a.2 b.2) a.1 b.1 end QAncilla section QRecoveryCP variable {I E J:Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
theorem recovered_is_cptp (C:Channel I E) (τ:Density I) (hfix:Fixes C τ) (hτ:τ.Faithful): (∀ A:QMat I,(recoveredMap C τ A).trace=A.trace) ∧ (∀ (J:Type) [Fintype J] [DecidableEq J] (A:QMat (I×J)),A.PosSemidef→ (ancillaExtension (recoveredMap C τ) A).PosSemidef) :=by sorry
end QRecoveryCP section ArbitraryFiniteCPTP
variable {I:Type} [Fintype I] [DecidableEq I]
def CompletePositive (L:QMat I→ₗ[ℂ] QMat I):Prop:= ∀ (J:Type) [Fintype J] [DecidableEq J] (A:QMat (I×J)),A.PosSemidef→(ancillaExtension L A).PosSemidef
def TracePreserving (L:QMat I→ₗ[ℂ] QMat I):Prop:=∀ A,(L A).trace=A.trace
theorem finite_choi_kraus_equivalence (L:QMat I→ₗ[ℂ]QMat I): CompletePositive L∧TracePreserving L↔∃ C:Channel I (I×I),C.lin=L:=by sorry
def cptpState (L:QMat I→ₗ[ℂ] QMat I) (hCP:CompletePositive L) (hTP:TracePreserving L) (ρ:Density I):Density I:=
  ⟨L ρ.mat,by
    obtain ⟨C,hC⟩:=(finite_choi_kraus_equivalence L).mp ⟨hCP,hTP⟩
    rw [←hC]
    exact C.apply_psd _ ρ.psd,by rw [hTP,ρ.trace_one]⟩
theorem all_finite_cptp_literal_envelope (L:QMat I→ₗ[ℂ] QMat I) (hCP:CompletePositive L) (hTP:TracePreserving L) (τ ρ:Density I) (hτ:τ.Faithful) (hfix:L τ.mat=τ.mat): relativeEntropy ρ τ-relativeEntropy (cptpState L hCP hTP ρ) τ≥ TraceEntropy.Universal.L (distance ρ τ-distance (cptpState L hCP hTP ρ) τ):=by sorry
end ArbitraryFiniteCPTP
def referenceVec (h:ℝ):BlochVec:=![0,0,Real.tanh h]
theorem referenceVecInBall (h:ℝ):inBall (referenceVec h) := by
  change Real.sqrt (0^2+0^2+(Real.tanh h)^2)≤1
  rw [zero_pow TraceEntropy.ExplicitProofAux.natNeZeroTwo.out,zero_add,zero_add,Real.sqrt_sq_eq_abs,abs_le]
  exact ⟨(Real.neg_one_lt_tanh h).le,(Real.tanh_lt_one h).le⟩
def referenceDensity (h:ℝ):Density (Fin 2):=bDensity (referenceVec h) (referenceVecInBall h)
def lambdaChannel (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1):Channel (Fin 2) (Fin 2×Fin 2):= ⟨fun e=>kraus h ε e.1 e.2,by rw [Fintype.sum_prod_type];exact kraus_complete h ε he⟩
theorem referenceDensity_faithful (h:ℝ):(referenceDensity h).Faithful:=by sorry
theorem referenceDensity_mat (h:ℝ):(referenceDensity h).mat=TraceEntropy.Bloch.τ h:=by sorry
theorem lambdaChannel_apply (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1) (A:QMat (Fin 2)): (lambdaChannel h ε he).apply A=TraceEntropy.Bloch.Λ h ε A:=by sorry
def phaseValue (θ:ℝ) (i:Fin 2):ℂ:=if i=0 then 1 else Strip.zexp θ
def phaseUnitary (θ:ℝ):QMat (Fin 2):=diagonal (phaseValue θ)
theorem phaseUnitary_gram (θ:ℝ):(phaseUnitary θ)ᴴ*phaseUnitary θ=1:=by sorry
theorem lambdaChannel_phase_covariant (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1) (θ:ℝ) (A:QMat (Fin 2)): (lambdaChannel h ε he).apply (phaseUnitary θ*A*(phaseUnitary θ)ᴴ)= phaseUnitary θ*((lambdaChannel h ε he).apply A)*(phaseUnitary θ)ᴴ:=by sorry
theorem lambdaChannel_fixed (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1): Fixes (lambdaChannel h ε he) (referenceDensity h):=by sorry
theorem lambdaChannel_faithful (h ε:ℝ) (hh:0<h) (he:ε∈Ioo (0:ℝ) 1) (ρ:Density (Fin 2)): ((lambdaChannel h ε ⟨he.1.le,he.2.le⟩).state ρ).Faithful:=by sorry
theorem lambdaChannel_stronglyPositive (h ε:ℝ) (hh:0<h) (he:ε∈Ioo (0:ℝ) 1) (A:QMat (Fin 2)) (hA:A.PosSemidef) (hzero:A≠0): ((lambdaChannel h ε ⟨he.1.le,he.2.le⟩).apply A).PosDef:=by sorry
theorem lambdaChannel_unique_fixed (h ε:ℝ) (hh:0<h) (he:ε∈Ioo (0:ℝ) 1) (ρ:Density (Fin 2)) (hf:Fixes (lambdaChannel h ε ⟨he.1.le,he.2.le⟩) ρ):ρ=referenceDensity h:=by sorry
def halfDiskVec (x:BlochVec):ℝ×ℝ:=(Real.sqrt ((x 0)^2+(x 1)^2),x 2)
def outVec (h ε:ℝ) (x:BlochVec):BlochVec:=![0,0,outZ h ε (x 2)]
theorem lambdaChannel_bMat (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1) (x:BlochVec): (lambdaChannel h ε he).apply (bMat x)=bMat (outVec h ε x):=by sorry
theorem lambdaChannel_state (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1) (x:BlochVec) (hx:inBall x): ∃ hy:inBall (outVec h ε x),(lambdaChannel h ε he).state (bDensity x hx)=bDensity (outVec h ε x) hy:=by sorry
theorem lambda_actual_objectives (h ε:ℝ) (hh:0<h) (he:ε∈Icc (0:ℝ) 1) (x:BlochVec) (hx:inBall x): Delta (lambdaChannel h ε he) (referenceDensity h) (bDensity x hx)=loss h ε (halfDiskVec x) ∧ Sigma (lambdaChannel h ε he) (referenceDensity h) (bDensity x hx)=production h ε (halfDiskVec x):=by sorry
theorem lambda_coefficient_literal (h ε:ℝ) (hh:0<h) (he:ε∈Icc (0:ℝ) 1): coefficient (lambdaChannel h ε he) (referenceDensity h)=TraceEntropy.Bloch.LambdaCoefficient h ε:=by sorry
def resetChannel (h:ℝ):Channel (Fin 2) (Fin 2×Fin 2):=lambdaChannel h 1 (by norm_num)
theorem reset_actual_state (h:ℝ) (ρ:Density (Fin 2)):(resetChannel h).state ρ=referenceDensity h:=by sorry
theorem reset_coefficient_literal (h:ℝ) (hh:0<h): coefficient (resetChannel h) (referenceDensity h)=Real.tanh h/h:=by sorry
theorem physical_bloch_bkm (h:ℝ) (hh:0<h) (x:BlochVec): bkm (referenceDensity h).mat (bLin x) (referenceDensity h).psd.isHermitian= Qbkm h (x 0) (x 1) (x 2):=by sorry
theorem physical_lambda_tangent_scalars (h ε:ℝ) (hh:0<h) (he:ε∈Icc (0:ℝ) 1) (x:BlochVec): tangentN (lambdaChannel h ε he) (bLin x) (bLin_herm x)=tangentLoss ε (x 0) (x 1) (x 2) ∧ tangentE (lambdaChannel h ε he) (referenceDensity h) (bLin x) (bLin_herm x)= tangentEnergy h ε (x 0) (x 1) (x 2):=by sorry
theorem physical_lambda_tangent (h ε:ℝ) (hh:0<h) (he:ε∈Ioo (0:ℝ) 1): tangentCoefficient (lambdaChannel h ε ⟨he.1.le,he.2.le⟩) (referenceDensity h)=Real.tanh h/h:=by sorry
def physicalLambda (h ε:ℝ):Channel (Fin 2) (Fin 2×Fin 2):= if he:ε∈Icc (0:ℝ) 1 then lambdaChannel h ε he else lambdaChannel h 0 (by norm_num)
theorem finite_primitive_full_theorem : coefficient (lambdaChannel (7/2) (1/1000) (by norm_num)) (referenceDensity (7/2))>8125/27042 ∧ 8125/27042>(2/7:ℝ) ∧ 2/7>coefficient (resetChannel (7/2)) (referenceDensity (7/2)) ∧ ∀ h ε:ℝ,(hh:0<h)→(he:ε∈Ioo (0:ℝ) 1)→ tangentCoefficient (lambdaChannel h ε ⟨he.1.le,he.2.le⟩) (referenceDensity h)= coefficient (resetChannel h) (referenceDensity h) ∧ coefficient (resetChannel h) (referenceDensity h)=Real.tanh h/h:=by sorry
theorem physical_almost_dephasing_limit (ε:ℝ→ℝ) (he:∀ᶠ h in atTop,ε h∈Ioo (0:ℝ) 1) (hε:Tendsto (fun h=>h*ε h) atTop (𝓝 0)): Tendsto (fun h=>coefficient (physicalLambda h (ε h)) (referenceDensity h)) atTop (𝓝 Lstar) ∧ Tendsto (fun h=>1/h*(coefficient (physicalLambda h (ε h)) (referenceDensity h)/ coefficient (resetChannel h) (referenceDensity h))) atTop (𝓝 Lstar):=by sorry section QEB variable {J:Type*} [Fintype J] [DecidableEq J]
def SeparablePositive (A:QMat (Fin 2×J)):Prop:= ∃ m:ℕ,∃ P:Fin m→QMat (Fin 2),∃ Q:Fin m→QMat J, (∀ i,(P i).PosSemidef)∧(∀ i,(Q i).PosSemidef)∧A=∑ i,P i ⊗ₖ Q i
theorem lambda_entanglement_breaking (h ε:ℝ) (he:ε∈Icc (0:ℝ) 1) (A:QMat (Fin 2×J)) (hA:A.PosSemidef):SeparablePositive (ancillaExtension ((lambdaChannel h ε he).apply) A):=by sorry
end QEB section QCompose variable {I E F:Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
def composeK (C:Channel I E) (D:Channel I F) (e:E×F):QMat I:=D.K e.2*C.K e.1
theorem composeK_tp (C:Channel I E) (D:Channel I F): ∑ e:E×F,(composeK C D e)ᴴ*composeK C D e=(1:QMat I):=by sorry
def composeChannel (C:Channel I E) (D:Channel I F):Channel I (E×F):=⟨composeK C D,composeK_tp C D⟩
theorem physical_loss_telescope (C:Channel I E) (D:Channel I F) (τ ρ:Density I) : Delta (composeChannel C D) τ ρ=Delta C τ ρ+Delta D τ (C.state ρ) ∧ Sigma (composeChannel C D) τ ρ=Sigma C τ ρ+Sigma D τ (C.state ρ):=by sorry
theorem physical_leastSingular_composition (C:Channel (Fin 2) E) (D:Channel (Fin 2) F) (hC:Fixes C maximallyMixed) (hD:Fixes D maximallyMixed): leastSingular C*leastSingular D≤leastSingular (composeChannel C D):=by sorry
theorem physical_coefficient_composition (C:Channel I E) (D:Channel I F) (τ:Density I) (hC:Fixes C τ) (hD:Fixes D τ) (hτ:τ.Faithful): coefficient (composeChannel C D) τ≤min 1 (coefficient C τ+coefficient D τ):=by sorry
theorem physical_unital_composition (C:Channel (Fin 2) E) (D:Channel (Fin 2) F) (hC:Fixes C maximallyMixed) (hD:Fixes D maximallyMixed): coefficient (composeChannel C D) maximallyMixed≤ (coefficient C maximallyMixed+coefficient D maximallyMixed)/ (1+coefficient C maximallyMixed*coefficient D maximallyMixed):=by sorry end QCompose section QTensor variable {I J E F:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
def tensorK (C:Channel I E) (D:Channel J F) (e:E×F):QMat (I×J):=C.K e.1 ⊗ₖ D.K e.2
theorem tensorK_tp (C:Channel I E) (D:Channel J F): ∑ e:E×F,(tensorK C D e)ᴴ*tensorK C D e=1:=by sorry
def tensorChannel (C:Channel I E) (D:Channel J F):Channel (I×J) (E×F):=⟨tensorK C D,tensorK_tp C D⟩
def uniformDensity (I:Type*) [Fintype I] [DecidableEq I] [Nonempty I]:Density I:=
  ⟨((Fintype.card I:ℝ)⁻¹) • 1,Matrix.PosSemidef.one.smul (by positivity),by
    rw [Matrix.trace_smul,Matrix.trace_one,Complex.real_smul,Complex.ofReal_inv]
    have h:(Fintype.card I:ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
    simpa using inv_mul_cancel₀ h⟩
end QTensor open TraceEntropy.Composition section Nary
variable {E:Type} [Fintype E] [DecidableEq E]
@[reducible] def TensorEnv (E:Type):ℕ→Type := Nat.rec Unit (fun _ T=>E×T)
instance tensorEnvFintype : (n:ℕ)→Fintype (TensorEnv E n) := Nat.rec (motive:=fun n=>Fintype (TensorEnv E n)) (inferInstanceAs (Fintype Unit)) (fun n ih=>letI:=ih;inferInstanceAs (Fintype (E×TensorEnv E n)))
instance tensorEnvDecidableEq : (n:ℕ)→DecidableEq (TensorEnv E n) := Nat.rec (motive:=fun n=>DecidableEq (TensorEnv E n)) (inferInstanceAs (DecidableEq Unit)) (fun n ih=>letI:=ih;inferInstanceAs (DecidableEq (E×TensorEnv E n)))
theorem wireNonemptyZero : Nonempty (Wire 0) := ⟨()⟩
theorem wireNonemptySucc (n:ℕ) (h:Nonempty (Wire n)) : Nonempty (Wire (n+1)) := Nonempty.map (fun w:Wire n=>((0:Fin 2),w)) h
instance wireNonemptyQ : (n:ℕ)→Nonempty (Wire n) := Nat.rec (motive:=fun n=>Nonempty (Wire n)) wireNonemptyZero wireNonemptySucc
def identityUnitChannel:Channel Unit Unit:=⟨fun _=>1,by simp⟩
def naryTensorChannel : (n:ℕ)→(Fin n→Channel (Fin 2) E)→Channel (Wire n) (TensorEnv E n)
  | 0,_=>identityUnitChannel
  | n+1,C=>tensorChannel (C 0) (naryTensorChannel n (fun i=>C i.succ))
end Nary section QHetero variable {n:ℕ} {Es:Fin n→Type} [∀ i,Fintype (Es i)] [∀ i,DecidableEq (Es i)]
def paddedK (i:Fin n) (C:Channel (Fin 2) (Es i)) (e:_root_.Sigma Es):QMat (Fin 2):= if h:e.1=i then C.K (h ▸ e.2) else 0
theorem paddedK_tp (i:Fin n) (C:Channel (Fin 2) (Es i)): ∑ e:_root_.Sigma Es,(paddedK i C e)ᴴ*paddedK i C e=(1:QMat (Fin 2)):=by sorry
def paddedChannel (i:Fin n) (C:Channel (Fin 2) (Es i)):Channel (Fin 2) (_root_.Sigma Es):=⟨paddedK i C,paddedK_tp i C⟩
def heterogeneousTensorChannel (C:∀ i,Channel (Fin 2) (Es i)):Channel (Wire n) (TensorEnv (_root_.Sigma Es) n):= naryTensorChannel n (fun i=>paddedChannel i (C i))
theorem physical_heterogeneous_tensor_tangent (hn:0<n) (C:∀ i,Channel (Fin 2) (Es i)) (hu:∀ i,Fixes (C i) maximallyMixed): singularFormula (∏ i,leastSingular (C i))≤tangentCoefficient (heterogeneousTensorChannel C) (uniformDensity (Wire n)):=by sorry
theorem physical_heterogeneous_tensor_hyperbolic (hn:0<n) (C:∀ i,Channel (Fin 2) (Es i)) (hu:∀ i,Fixes (C i) maximallyMixed) (hs:∀ i,0<leastSingular (C i)): Real.tanh (∑ i,Real.artanh (coefficient (C i) maximallyMixed))≤ tangentCoefficient (heterogeneousTensorChannel C) (uniformDensity (Wire n)):=by sorry
theorem physical_heterogeneous_tensor_singular_endpoint (hn:0<n) (C:∀ i,Channel (Fin 2) (Es i)) (hu:∀ i,Fixes (C i) maximallyMixed) (hz:∃ i,leastSingular (C i)=0): tangentCoefficient (heterogeneousTensorChannel C) (uniformDensity (Wire n))=1 ∧ coefficient (heterogeneousTensorChannel C) (uniformDensity (Wire n))=1:=by sorry end QHetero section QRepeated variable {E:Type} [Fintype E] [DecidableEq E]
theorem physical_repeated_tensor_limit (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (hs:leastSingular C<1): Tendsto (fun n:ℕ=>tangentCoefficient (naryTensorChannel n (fun _=>C)) (uniformDensity (Wire n))) atTop (𝓝 1):=by sorry
theorem physical_no_dimension_free_strict_bound (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (hs:leastSingular C<1) (c:ℝ) (hc:c<1): ∃ n:ℕ,0<n∧ c<tangentCoefficient (naryTensorChannel n (fun _=>C)) (uniformDensity (Wire n))∧ c<coefficient (naryTensorChannel n (fun _=>C)) (uniformDensity (Wire n)):=by sorry
end QRepeated end TraceEntropy.Quantum end QuantumCanonical
section DonorBinaryCore
open scoped BigOperators
open Finset Set
namespace TraceEntropy.Binary
variable {ι : Type*} [Fintype ι]
structure Experiment (ι : Type*) [Fintype ι] where
  p0 : ι → ℝ
  p1 : ι → ℝ
  p0_nonneg : ∀ i, 0 ≤ p0 i
  p1_nonneg : ∀ i, 0 ≤ p1 i
  sum_p0 : ∑ i, p0 i = 1
  sum_p1 : ∑ i, p1 i = 1
  support : ∀ i, 0 < p0 i + p1 i
namespace Experiment
variable (K : Experiment ι)
def δ (i : ι) : ℝ := K.p1 i - K.p0 i
def ν (x : ℝ) (i : ι) : ℝ := (1-x) * K.p0 i + x*K.p1 i
def q : ℝ := (∑ i, |K.δ i|) / 2
def ω : ℝ := 1-K.q
def h (x : ℝ) : ℝ := 1/x + 1/(1-x)
def h₂ (x : ℝ) : ℝ := 2/x^3 + 2/(1-x)^3
def F2 (x : ℝ) : ℝ := h x - ∑ i, (K.δ i)^2 / K.ν x i
def F4 (x : ℝ) : ℝ := h₂ x - ∑ i, 2*(K.δ i)^4 / (K.ν x i)^3
theorem curvature2 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : K.ω * h x ≤ K.F2 x:=by sorry
theorem curvature4 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : K.ω * h₂ x ≤ K.F4 x:=by sorry
end Experiment end TraceEntropy.Binary end DonorBinaryCore
section DonorBinaryCalculus
open scoped BigOperators
open Finset Set Filter
namespace TraceEntropy.Binary
def ar (A B c x : ℝ) : ℝ := rel (A+B*x) c
def ar1 (A B c x : ℝ) : ℝ := B*(Real.log (A+B*x)-Real.log c+1)
def ar2 (A B x : ℝ) : ℝ := B^2/(A+B*x)
def ar3 (A B x : ℝ) : ℝ := -B^3/(A+B*x)^2
def ar4 (A B x : ℝ) : ℝ := 2*B^4/(A+B*x)^3
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Experiment
variable (K : Experiment ι)
def outputKL (a x : ℝ) : ℝ := ∑ i, rel (K.ν x i) (K.ν a i)
def G (a x : ℝ) : ℝ := ar 0 1 a x + ar 1 (-1) (1-a) x - ∑ i, ar (K.p0 i) (K.δ i) (K.ν a i) x
theorem G_eq_actual (a x : ℝ) : K.G a x = binaryKL a x - K.outputKL a x:=by sorry
def G1 (a x : ℝ) : ℝ := ar1 0 1 a x + ar1 1 (-1) (1-a) x - ∑ i, ar1 (K.p0 i) (K.δ i) (K.ν a i) x
def G2 (x : ℝ) : ℝ := ar2 0 1 x + ar2 1 (-1) x - ∑ i, ar2 (K.p0 i) (K.δ i) x
def G3 (x : ℝ) : ℝ := ar3 0 1 x + ar3 1 (-1) x - ∑ i, ar3 (K.p0 i) (K.δ i) x
def G4 (x : ℝ) : ℝ := ar4 0 1 x + ar4 1 (-1) x - ∑ i, ar4 (K.p0 i) (K.δ i) x
theorem G_deriv (a x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : @HasDerivAt.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real Real.instAddCommGroup (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))) (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@PolynormableSpace.continuousSMul.{0, 0} Real Real Real.normedField Real.instAddCommGroup (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real Real.normedField))))) (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@instPolynormableSpaceOfIsNormableSpace.{0, 0} Real Real Real.normedField Real.instAddCommGroup (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real Real.normedField))))) (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@instIsNormableSpace.{0, 0} Real Real Real.normedField (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing)))) (@NormedField.toNormedSpace.{0} Real Real.normedField)))) (K.G a) (K.G1 a x) x:=by sorry
theorem G1_deriv (a x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : @HasDerivAt.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real Real.instAddCommGroup (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))) (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@PolynormableSpace.continuousSMul.{0, 0} Real Real Real.normedField Real.instAddCommGroup (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real Real.normedField))))) (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@instPolynormableSpaceOfIsNormableSpace.{0, 0} Real Real Real.normedField Real.instAddCommGroup (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real Real.normedField))))) (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@instIsNormableSpace.{0, 0} Real Real Real.normedField (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing)))) (@NormedField.toNormedSpace.{0} Real Real.normedField)))) (K.G1 a) (K.G2 x) x:=by sorry
theorem G2_deriv (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : @HasDerivAt.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real Real.instAddCommGroup (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))) (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@PolynormableSpace.continuousSMul.{0, 0} Real Real Real.normedField Real.instAddCommGroup (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real Real.normedField))))) (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@instPolynormableSpaceOfIsNormableSpace.{0, 0} Real Real Real.normedField Real.instAddCommGroup (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real Real.normedField))))) (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@instIsNormableSpace.{0, 0} Real Real Real.normedField (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing)))) (@NormedField.toNormedSpace.{0} Real Real.normedField)))) K.G2 (K.G3 x) x:=by sorry
theorem G3_deriv (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : @HasDerivAt.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real Real.instAddCommGroup (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))) (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@PolynormableSpace.continuousSMul.{0, 0} Real Real Real.normedField Real.instAddCommGroup (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real Real.normedField))))) (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@instPolynormableSpaceOfIsNormableSpace.{0, 0} Real Real Real.normedField Real.instAddCommGroup (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real Real.normedField))))) (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@instIsNormableSpace.{0, 0} Real Real Real.normedField (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing)))) (@NormedField.toNormedSpace.{0} Real Real.normedField)))) K.G3 (K.G4 x) x:=by sorry
theorem G2_eq_F2 (x : ℝ) : K.G2 x = K.F2 x:=by sorry
theorem G4_eq_F4 (x : ℝ) : K.G4 x = K.F4 x:=by sorry
def Xi (a : ℝ) : ℝ := -1/a^2 + 1/(1-a)^2 + ∑ i, (K.δ i)^3/(K.ν a i)^2
theorem G3_ref (a : ℝ) : K.G3 a = K.Xi a:=by sorry
end Experiment end TraceEntropy.Binary end DonorBinaryCalculus
section DonorBinaryOptimizer
open scoped BigOperators Interval Topology
open Finset Set Filter MeasureTheory intervalIntegral
namespace TraceEntropy.Binary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Experiment
variable (K : Experiment ι)
def domain (a : ℝ) : Set ℝ := Ioo (-a) (1-a)
def R (a s : ℝ) : ℝ := ∫ r in (0:ℝ)..1, (1-r)*K.G2 (a+r*s)
theorem R_mul_eq_G (a s : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hs : s ∈ domain a) : s^2 * K.R a s = K.G a (a+s):=by sorry
theorem R_nonzero_eq (a s : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hs : s ∈ domain a) (hns : s ≠ 0) : K.R a s = K.G a (a+s)/s^2:=by sorry
theorem R_zero (a : ℝ) : K.R a 0 = K.G2 a/2:=by sorry
theorem R_strong_ineq (a s t ell μ : ℝ) (ha0 : 0<a) (ha1 : a<1) (hs : s ∈ domain a) (ht : t ∈ domain a) (hEll : 0≤ell) (hμ : 0≤μ) (hsm : ell+μ=1) : K.R a (ell*s+μ*t) ≤ ell*K.R a s+μ*K.R a t-(4/3:ℝ)*K.ω*ell*μ*(s-t)^2:=by sorry
def R1 (a s : ℝ) : ℝ := ∫ r in (0:ℝ)..1, (1-r)*r*K.G3 (a+r*s)
def R2 (a s : ℝ) : ℝ := ∫ r in (0:ℝ)..1, (1-r)*r^2*K.G4 (a+r*s)
theorem R_deriv (a s : ℝ) (ha0 : 0<a) (ha1 : a<1) (hs : s∈domain a) : HasDerivAt (K.R a) (K.R1 a s) s:=by sorry
theorem R1_deriv (a s : ℝ) (ha0 : 0<a) (ha1 : a<1) (hs : s∈domain a) : HasDerivAt (K.R1 a) (K.R2 a s) s:=by sorry
theorem R2_lower (a s : ℝ) (ha0 : 0<a) (ha1 : a<1) (hs : s∈domain a) : (8/3:ℝ)*K.ω ≤ K.R2 a s:=by sorry
theorem R1_zero (a : ℝ) : K.R1 a 0=K.Xi a/6:=by sorry
theorem R1_formula (a s : ℝ) (ha0 : 0<a) (ha1 : a<1) (hs : s∈domain a) (hn : s≠0) : K.R1 a s=(s*K.G1 a (a+s)-2*K.G a (a+s))/s^3:=by sorry
theorem R1_right_endpoint (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) (M : ℝ) (hM : 0<M) : ∃ ε>0, ∀ s∈domain a, 1-a-ε<s → M<K.R1 a s:=by sorry
theorem R1_left_endpoint (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) (M : ℝ) (hM : 0<M) : ∃ ε>0, ∀ s∈domain a, s < -a+ε → K.R1 a s < -M:=by sorry
theorem optimizer_exists_unique (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) : ∃! s, s∈domain a ∧ K.R1 a s=0:=by sorry
theorem optimizer_sign (a z : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) (hz : z∈domain a) (root : K.R1 a z=0) : (z=0 ↔ K.Xi a=0) ∧ (0<z ↔ K.Xi a<0) ∧ (z<0 ↔ 0<K.Xi a):=by sorry
theorem optimizer_stationary (a z : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hz : z∈domain a) (root : K.R1 a z=0) (hne : z≠0) : z*K.G1 a (a+z)=2*K.G a (a+z):=by sorry
theorem optimizer_gap (a z x : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) (hz : z∈domain a) (hx : x∈domain a) (root : K.R1 a z=0) : (4/3:ℝ)*K.ω*(x-z)^2 ≤ K.R a x-K.R a z:=by sorry
theorem trial_value_bound (a z x : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) (hz : z∈domain a) (hx : x∈domain a) (root : K.R1 a z=0) : K.R a x-3*(K.R1 a x)^2/(16*K.ω) ≤ K.R a z:=by sorry
theorem trial_distance_bound (a z x : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) (hz : z∈domain a) (hx : x∈domain a) (root : K.R1 a z=0) : |x-z|≤3*|K.R1 a x|/(8*K.ω):=by sorry
def decrement (a s : ℝ) : ℝ := |(1-(a+s))-(1-a)|+|(a+s)-a|- ∑ i, |K.ν (a+s) i-K.ν a i|
theorem decrement_eq (a s : ℝ) : K.decrement a s=2*K.ω*|s|:=by sorry
theorem disjoint_case (a s : ℝ) (hq : K.q=1) : K.decrement a s=0:=by sorry
def Rclosed (a s : ℝ) : ℝ := if s=0 then K.G2 a/2 else K.G a (a+s)/s^2
theorem Rclosed_eq_R (a s : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hs : s∈domain a) : K.Rclosed a s=K.R a s:=by sorry
theorem Rclosed_continuous (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) : Continuous (K.Rclosed a):=by sorry
theorem Rclosed_optimizer_gap (a z x : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) (hz : z∈domain a) (root : K.R1 a z=0) (hx : x∈Icc (-a) (1-a)) : K.Rclosed a z+(4/3:ℝ)*K.ω*(x-z)^2≤K.Rclosed a x:=by sorry
def admissible (a : ℝ) : Set ℝ := {s | s∈Icc (-a) (1-a) ∧ 0<K.G a (a+s)}
def actualRatio (a s : ℝ) : ℝ := (K.decrement a s)^2/(2*K.G a (a+s))
def optimalCoefficient (a : ℝ) : ℝ := sSup (K.actualRatio a '' K.admissible a)
theorem coefficient_formula (a z : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) (hz : z∈domain a) (root : K.R1 a z=0) : K.optimalCoefficient a=2*K.ω^2/K.R a z:=by sorry
theorem coefficient_attainment (a z x : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) (hz : z∈domain a) (root : K.R1 a z=0) (hx : x∈K.admissible a) : K.actualRatio a x=K.optimalCoefficient a ↔ x=z:=by sorry
theorem tangent_only (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) (hXi : K.Xi a=0) : K.optimalCoefficient a=4*K.ω^2/K.G2 a ∧ (∀ x∈K.admissible a, K.actualRatio a x≠K.optimalCoefficient a):=by sorry
end Experiment end TraceEntropy.Binary end DonorBinaryOptimizer
section DonorBinaryConsequences
open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral
namespace TraceEntropy.Binary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Experiment
variable (K : Experiment ι)
theorem disjoint_support (hq : K.q=1) : ∀ i, K.p0 i=0 ∨ K.p1 i=0:=by sorry
theorem coefficient_disjoint (a : ℝ) (hq : K.q=1) : K.optimalCoefficient a=0:=by sorry
theorem nonzero_optimizer_full (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) (hXi : K.Xi a≠0) : ∃! z : ℝ, z∈domain a ∧ z≠0 ∧ K.R1 a z=0 ∧ z*K.G1 a (a+z)=2*K.G a (a+z) ∧ K.optimalCoefficient a=2*K.ω^2*z^2/K.G a (a+z) ∧ 4*K.ω^2/K.G2 a<K.optimalCoefficient a:=by sorry
def etaSquared (a : ℝ) : ℝ := a*(1-a)*∑ i,K.δ i^2/K.ν a i
theorem tangent_denominator_identity (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) : K.G2 a=(1-K.etaSquared a)/(a*(1-a)):=by sorry
theorem tangent_correlation (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (hω : 0<K.ω) : 4*K.ω^2/K.G2 a=4*K.ω^2*a*(1-a)/(1-K.etaSquared a):=by sorry
end Experiment
open Experiment
def sharpExperiment (w : ℝ) (hw : w∈Ioo (0:ℝ) 1) : Experiment (Fin 3) where
  p0 := fun i=>if i=0 then w else if i=1 then 1-w else 0
  p1 := fun i=>if i=0 then w else if i=2 then 1-w else 0
  p0_nonneg := by intro i; fin_cases i <;> simp <;> linarith [hw.1,hw.2]
  p1_nonneg := by intro i; fin_cases i <;> simp <;> linarith [hw.1,hw.2]
  sum_p0 := by simp [Fin.sum_univ_succ] <;> ring
  sum_p1 := by simp [Fin.sum_univ_succ] <;> ring
  support := by intro i; fin_cases i <;> simp <;> linarith [hw.1,hw.2]
theorem sharp_G (w a x : ℝ) (hw : w∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) 1) : (sharpExperiment w hw).G a x=w*Experiment.binaryKL a x:=by sorry
theorem sharp_ω (w : ℝ) (hw : w∈Ioo (0:ℝ) 1) : (sharpExperiment w hw).ω=w:=by sorry
theorem sharp_fourth (w x : ℝ) (hw : w∈Ioo (0:ℝ) 1) (hx : x∈Ioo (0:ℝ) 1) : (sharpExperiment w hw).G4 x=w*h₂ x:=by sorry
end TraceEntropy.Binary end DonorBinaryConsequences
section DonorBinaryMaxCorrelationCore
open scoped BigOperators
open Finset Set
namespace TraceEntropy.Binary
variable {ι : Type*} [Fintype ι]
namespace Experiment
variable (K : Experiment ι)
def inputMean (a f0 f1:ℝ):ℝ:=(1-a)*f0+a*f1
def inputVariance (a f0 f1:ℝ):ℝ:= (1-a)*(f0-inputMean a f0 f1)^2+a*(f1-inputMean a f0 f1)^2
def outputMean (a:ℝ) (g:ι→ℝ):ℝ:=∑ i,K.ν a i*g i
def outputVariance (a:ℝ) (g:ι→ℝ):ℝ:= ∑ i,K.ν a i*(g i-K.outputMean a g)^2
def binaryCovariance (a f0 f1:ℝ) (g:ι→ℝ):ℝ:= ∑ i,((1-a)*K.p0 i*(f0-inputMean a f0 f1)+ a*K.p1 i*(f1-inputMean a f0 f1))*(g i-K.outputMean a g)
def squaredCorrelation (a f0 f1:ℝ) (g:ι→ℝ):ℝ:= (K.binaryCovariance a f0 f1 g)^2/ (inputVariance a f0 f1*K.outputVariance a g)
def squaredMaximalCorrelation (a:ℝ):ℝ:= sSup (insert 0 {v:ℝ|∃ f0 f1:ℝ,∃ g:ι→ℝ, 0 < inputVariance a f0 f1∧0<K.outputVariance a g∧ v=K.squaredCorrelation a f0 f1 g})
theorem input_variance_formula (a f0 f1:ℝ): inputVariance a f0 f1=a*(1-a)*(f1-f0)^2:=by sorry
theorem covariance_formula (a f0 f1:ℝ) (g:ι→ℝ): K.binaryCovariance a f0 f1 g= a*(1-a)*(f1-f0)*(∑ i,K.δ i*(g i-K.outputMean a g)):=by sorry
end Experiment end TraceEntropy.Binary end DonorBinaryMaxCorrelationCore
section DonorBinaryMaxCorrelation
open scoped BigOperators
open Finset Set
namespace TraceEntropy.Binary
variable {ι : Type*} [Fintype ι]
namespace Experiment
variable (K : Experiment ι)
theorem actual_squared_maximal_correlation (a:ℝ) (ha:a∈Ioo (0:ℝ) 1): K.squaredMaximalCorrelation a=K.etaSquared a:=by sorry
end Experiment end TraceEntropy.Binary end DonorBinaryMaxCorrelation
section DonorBlochCore
open scoped BigOperators Topology
open Set Filter Real
open TraceEntropy.Binary
namespace TraceEntropy.Bloch
def relEntropy (h : ℝ) (w : ℝ×ℝ) : ℝ := φ (radius w)-φ (Real.tanh h)-h*(w.2-Real.tanh h)
def resetRatio (h : ℝ) (w : ℝ×ℝ) : ℝ := (refDistance (Real.tanh h) w)^2/(2*relEntropy h w)
def resetCoefficient (h : ℝ) : ℝ := sSup {v:ℝ|∃ w∈halfDisk,0<relEntropy h w∧v=resetRatio h w}
theorem reset_coefficient (h : ℝ) (hh : 0<h) : resetCoefficient h=Real.tanh h/h:=by sorry
end TraceEntropy.Bloch end DonorBlochCore
section DonorBlochMatrix
open scoped BigOperators ComplexConjugate ComplexOrder
open Matrix Finset Set
namespace TraceEntropy.Bloch
theorem ρ_hermitian (u v z : ℝ) : (ρ u v z).IsHermitian:=by sorry
def entropyTrace (A : QubitMatrix) (h : A.IsHermitian) : ℝ := (Matrix.trace (h.cfc (fun x=>x*Real.log x))).re
def logτ (h : ℝ) : QubitMatrix := Matrix.diagonal (fun i:Fin 2=>if i=0 then (Real.log ((1+Real.tanh h)/2):ℂ) else (Real.log ((1-Real.tanh h)/2):ℂ))
def quantumRelEntropy (h u v z : ℝ) : ℝ := entropyTrace (ρ u v z) (ρ_hermitian u v z) - (Matrix.trace (ρ u v z*logτ h)).re
end TraceEntropy.Bloch end DonorBlochMatrix
section DonorBlochDephasing
open scoped BigOperators Topology
open Set Filter Real
namespace TraceEntropy.Bloch
def popLoss (s ε z : ℝ) : ℝ := ε*|s-z|
def popDef (h ε z : ℝ) : ℝ := φ z-φ (outZ h ε z)+h*ε*(Real.tanh h-z)
theorem loss_split (h ε : ℝ) (w : ℝ×ℝ) : loss h ε w=cohLoss (Real.tanh h) w+popLoss (Real.tanh h) ε w.2:=by sorry
theorem production_split (h ε : ℝ) (w : ℝ×ℝ) : production h ε w=cohDef w+popDef h ε w.2:=by sorry
theorem cohDef_lower (w : ℝ×ℝ) (hw : w∈halfDisk) : w.1^2/2≤cohDef w:=by sorry
theorem popDef_lower (h ε z : ℝ) (hh : 0<h) (he : ε∈Icc (0:ℝ) 1) (hz : z∈Icc (-1:ℝ) 1) : ε*(Real.tanh h-z)^2/2≤popDef h ε z:=by sorry
theorem all_loss_bound (h ε : ℝ) (hh : 0<h) (he : ε∈Icc (0:ℝ) 1) (w : ℝ×ℝ) (hw : w∈halfDisk) : 0≤production h ε w ∧ (loss h ε w)^2≤2*(1+ε)*production h ε w:=by sorry
def finiteWitness : ℝ×ℝ := (Real.sqrt 31/16,15/16)
theorem finite_loss_sq : (loss (7/2) (1/1000) finiteWitness)^2>65/768:=by sorry
end TraceEntropy.Bloch end DonorBlochDephasing
section DonorBlochFinite
open scoped BigOperators Topology
open Real Set Filter
namespace TraceEntropy.Bloch
theorem finite_primitive_separation : LambdaCoefficient (7/2) (1/1000)>8125/27042 ∧ (8125/27042:ℝ)>2/7 ∧ 2/7>resetCoefficient (7/2):=by sorry
def inputTangentEntropy (h u v z t : ℝ) : ℝ := quantumRelEntropy h (t*u) (t*v) (Real.tanh h+t*z)
theorem actual_BKM_Hessian (h u v z : ℝ) (hh : 0<h) : deriv (deriv (inputTangentEntropy h u v z)) 0=Qbkm h u v z:=by sorry
def tangentCoefficient (h ε : ℝ) : ℝ := sSup {r:ℝ|∃ u v z:ℝ,0<tangentEnergy h ε u v z ∧ r=(tangentLoss ε u v z)^2/tangentEnergy h ε u v z}
theorem tangent_exact (h ε : ℝ) (hh : 0<h) (he : ε∈Ioo (0:ℝ) 1) : tangentCoefficient h ε=Real.tanh h/h:=by sorry
end TraceEntropy.Bloch end DonorBlochFinite
section DonorBlochUniform
open Real Set Filter
open scoped Topology
namespace TraceEntropy.Bloch
theorem Q_uniform_at_one (η : ℝ) (hη : 0<η) : ∃ δ>0,∀ s∈Icc (0:ℝ) 1,1-δ<s→∀ w∈halfDisk,|coherenceQuotient s w-L w|<η:=by sorry
theorem L_continuous : ContinuousOn L halfDisk:=by sorry
theorem Lstar_attained : ∃ w∈halfDisk,L w=Lstar∧∀ v∈halfDisk,L v≤Lstar:=by sorry
end TraceEntropy.Bloch end DonorBlochUniform
section DonorBlochLimit
open Set Filter Real
open scoped Topology
namespace TraceEntropy.Bloch
theorem almost_dephasing_limit (ε : ℝ→ℝ) (he : ∀ᶠ h in atTop,ε h∈Ioo (0:ℝ) 1) (hε : Tendsto (fun h=>h*ε h) atTop (𝓝 0)) : Tendsto (fun h=>LambdaCoefficient h (ε h)) atTop (𝓝 Lstar) ∧ Tendsto (fun h=>1/h*(LambdaCoefficient h (ε h)/resetCoefficient h)) atTop (𝓝 Lstar):=by sorry
def H2 (p : ℝ) : ℝ := -p*Real.log p-(1-p)*Real.log (1-p)
theorem Lstar_explicit_witness : (27-2*Real.sqrt 26)/(338*H2 (1/26))≤Lstar:=by sorry
end TraceEntropy.Bloch end DonorBlochLimit
section DonorClassicalCore
open scoped BigOperators
open Finset Set
open TraceEntropy.Binary
namespace TraceEntropy.Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
structure FixedChannel (X Y : Type*) [Fintype X] [Fintype Y] where
  K : X → Y → ℝ
  K_nonneg : ∀ x y,0≤K x y
  row_sum : ∀ x,∑ y,K x y=1
  μ : X→ℝ
  μ_pos : ∀ x,0<μ x
  μ_sum : ∑ x,μ x=1
  output_support : ∀ y,0<∑ x,μ x*K x y
namespace FixedChannel
variable (K : FixedChannel X Y)
def Law (p : X→ℝ) : Prop := (∀ x,0≤p x) ∧ ∑ x,p x=1
def out (p : X→ℝ) (y : Y) : ℝ := ∑ x,p x*K.K x y
def ν : Y→ℝ := K.out K.μ
def Delta (p : X→ℝ) : ℝ := (∑ x,|p x-K.μ x|)-(∑ y,|K.out p y-K.ν y|)
def Sigma (p : X→ℝ) : ℝ := (∑ x,rel (p x) (K.μ x))-(∑ y,rel (K.out p y) (K.ν y))
def massA (p : X→ℝ) (x : X) (y : Y) : ℝ := p x*K.K x y
def massB (p : X→ℝ) (x : X) (y : Y) : ℝ := K.out p y*(K.μ x*K.K x y/K.ν y)
theorem Sigma_perspective (p : X→ℝ) (hp : Law p) : K.Sigma p=∑ x,∑ y,rel (K.massA p x y) (K.massB p x y):=by sorry
def mix (p q : X→ℝ) (lam μ : ℝ) : X→ℝ := fun x=>lam*p x+μ*q x
theorem Sigma_mix_convex (p q : X→ℝ) (hp : Law p) (hq : Law q) (lam μ : ℝ) (hlam : 0≤lam) (hμ : 0≤μ) (hs : lam+μ=1) : K.Sigma (mix p q lam μ)≤lam*K.Sigma p+μ*K.Sigma q:=by sorry
theorem Sigma_density (p : X→ℝ) : K.Sigma p=(∑ x,K.μ x*(p x/K.μ x)*Real.log (p x/K.μ x))- ∑ y,K.ν y*(K.out p y/K.ν y)*Real.log (K.out p y/K.ν y):=by sorry
end FixedChannel end TraceEntropy.Classical end DonorClassicalCore
section DonorClassicalFrontier
open scoped BigOperators
open Finset Set Filter
open TraceEntropy.Binary
namespace TraceEntropy.Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
namespace FixedChannel
variable (K : FixedChannel X Y)
def Chamber (A : Finset X) (p : X→ℝ) : Prop := (∀ x∈A,K.μ x≤p x) ∧ ∀ x∉A,p x≤K.μ x
def massDiff (A : Finset X) (p : X→ℝ) : ℝ := ∑ x∈A,(p x-K.μ x)
theorem Delta_chamber (A : Finset X) (p : X→ℝ) (hp : Law p) (hc : K.Chamber A p) : K.Delta p/2=K.massDiff A p-(∑ y,|K.out p y-K.ν y|)/2:=by sorry
def ChamberFeasible (A : Finset X) (t : ℝ) (p : X→ℝ) : Prop := Law p ∧ K.Chamber A p ∧ (∑ y,|K.out p y-K.ν y|)/2-K.massDiff A p+t≤0
theorem scale_to_equality (A : Finset X) (d : ℝ) (hd : 0≤d) (p : X→ℝ) (hp : Law p) (hc : K.Chamber A p) (hdec : d≤K.Delta p) : ∃ q:X→ℝ,Law q∧K.Chamber A q∧K.Delta q=d∧K.Sigma q≤K.Sigma p:=by sorry
theorem exact_frontier (d : ℝ) (hd : 0≤d) (hfeas : ∃ p:X→ℝ,Law p∧K.Delta p=d) : ∃ (A:Finset X) (p:X→ℝ), Law p∧K.Delta p=d∧K.ChamberFeasible A (d/2) p ∧ (∀ q:X→ℝ,Law q→K.Delta q=d→K.Sigma p≤K.Sigma q) ∧ (∀ (B:Finset X) (q:X→ℝ),K.ChamberFeasible B (d/2) q→K.Sigma p≤K.Sigma q):=by sorry
def equalityValue (d : ℝ) : ℝ := sInf (K.Sigma '' {p:X→ℝ|Law p∧K.Delta p=d})
def FA (A : Finset X) (t : ℝ) : EReal := by
  classical
  exact if ({p:X→ℝ|K.ChamberFeasible A t p}:Set (X→ℝ)).Nonempty then
    (sInf (K.Sigma '' {p:X→ℝ|K.ChamberFeasible A t p}):ℝ)
    else ⊤
theorem frontier_minimum (d : ℝ) (hd : 0≤d) (hfeas : ∃ p:X→ℝ,Law p∧K.Delta p=d) : ∃ A:Finset X,(K.equalityValue d:EReal)=K.FA A (d/2) ∧ ∀ B:Finset X,K.FA A (d/2)≤K.FA B (d/2):=by sorry
end FixedChannel end TraceEntropy.Classical end DonorClassicalFrontier
section DonorClassicalCone
open scoped BigOperators
open Finset Set Filter
open TraceEntropy.Binary
namespace TraceEntropy.Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
namespace FixedChannel
variable (K : FixedChannel X Y)
def RelentrCone (a b r : ℝ) : Prop := 0≤a ∧ 0≤b ∧ ((a=0∧0≤r)∨(0<a∧0<b∧a*Real.exp (-r/a)≤b))
theorem relentrCone_iff (a b r : ℝ) (ha : 0≤a) (hb : 0≤b) (hz : b=0→a=0) : RelentrCone a b r↔rel a b≤r:=by sorry
def ConeFeasible (A : Finset X) (t c : ℝ) (p : X→ℝ) (v : Y→ℝ) (r : X→Y→ℝ) : Prop := Law p ∧ K.Chamber A p ∧ (∀ y,K.out p y-K.ν y≤v y∧-(K.out p y-K.ν y)≤v y) ∧ (∑ y,v y)/2-K.massDiff A p+t≤0 ∧ (∀ x y,RelentrCone (K.massA p x y) (K.massB p x y) (r x y)) ∧ ∑ x,∑ y,r x y≤c
theorem cone_program_equivalence (A : Finset X) (t c : ℝ) (p : X→ℝ) : (∃ (v:Y→ℝ) (r:X→Y→ℝ),K.ConeFeasible A t c p v r) ↔ K.ChamberFeasible A t p ∧ K.Sigma p≤c:=by sorry
def tmax (A : Finset X) : ℝ := sSup ((fun p:X→ℝ=>K.Delta p/2) '' {p:X→ℝ|Law p∧K.Chamber A p})
theorem chamber_tmax (A : Finset X) : ∃ p:X→ℝ,Law p∧K.Chamber A p∧K.Delta p/2=K.tmax A ∧ ∀ q : X→ℝ,Law q→K.Chamber A q→K.Delta q/2≤K.tmax A:=by sorry
theorem chamber_feasible_range (A : Finset X) (t : ℝ) : (∃ p:X→ℝ,K.ChamberFeasible A t p)↔t≤K.tmax A:=by sorry
theorem positive_chamber_min (A : Finset X) (t : ℝ) (ht : 0<t) (hf : t≤K.tmax A) : ∃ p:X→ℝ,Law p∧K.Chamber A p∧K.Delta p=2*t∧0<K.Sigma p∧ K.FA A t=(K.Sigma p:EReal) ∧ (∀ r:X→ℝ,K.ChamberFeasible A t r→K.Sigma p≤K.Sigma r):=by sorry
def actualRatio (p : X→ℝ) : ℝ := K.Delta p^2/(2*K.Sigma p)
def ratioValues : Set ℝ := insert 0 {r | ∃ p:X→ℝ,Law p ∧ 0<K.Sigma p ∧ r=K.actualRatio p}
def chamberScores : Set ℝ := insert 0 {r | ∃ (A:Finset X) (t:ℝ),0<t∧t≤K.tmax A∧r=2*t^2/(K.FA A t).toReal}
def coefficient : ℝ := sSup K.ratioValues
theorem coefficient_chamber_formula : K.coefficient=sSup K.chamberScores:=by sorry
theorem coefficient_zero_if_no_positive_chamber (h : ∀ A:Finset X,K.tmax A≤0) : K.coefficient=0:=by sorry
end FixedChannel end TraceEntropy.Classical end DonorClassicalCone
section DonorClassicalHessian
open scoped BigOperators Topology
open Finset Set Filter
open TraceEntropy.Binary
namespace TraceEntropy.Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
namespace FixedChannel
variable (K : FixedChannel X Y)
def line (p u : X→ℝ) (s : ℝ) : X→ℝ := fun x=>p x+u x*s
def hessianForm (p u : X→ℝ) : ℝ := (∑ x,(u x)^2/p x)-∑ y,(K.out u y)^2/K.out p y
theorem actual_hessian (p u : X→ℝ) (hp : ∀ x,0<p x) : deriv (deriv (fun s=>K.Sigma (line p u s))) 0=K.hessianForm p u:=by sorry
theorem hessian_nonneg (p u : X→ℝ) (hp : ∀ x,0<p x) : 0≤K.hessianForm p u:=by sorry
end FixedChannel end TraceEntropy.Classical end DonorClassicalHessian
section DonorClassicalLinearTmax
open scoped BigOperators
open Finset Set
open TraceEntropy.Binary
namespace TraceEntropy.Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
namespace FixedChannel
variable (K : FixedChannel X Y)
def LinearChamberFeasible (A : Finset X) (t : ℝ) (p : X→ℝ) (v : Y→ℝ) : Prop := Law p ∧ K.Chamber A p ∧ (∀ y,K.out p y-K.ν y≤v y∧-(K.out p y-K.ν y)≤v y) ∧ (∑ y,v y)/2-K.massDiff A p+t≤0
theorem linear_chamber_projection (A : Finset X) (t : ℝ) (p : X→ℝ) : (∃ v:Y→ℝ,K.LinearChamberFeasible A t p v) ↔ K.ChamberFeasible A t p:=by sorry
theorem linear_tmax_attained (A : Finset X) : (∃ (p:X→ℝ) (v:Y→ℝ),K.LinearChamberFeasible A (K.tmax A) p v) ∧ (∀ (t:ℝ) (p:X→ℝ) (v:Y→ℝ),K.LinearChamberFeasible A t p v→t≤K.tmax A):=by sorry
theorem sparse_cone_program_equivalence (A : Finset X) (t c : ℝ) (p : X→ℝ) : (∃ (v:Y→ℝ) (r:X→Y→ℝ),K.LinearChamberFeasible A t p v ∧ (∀ x y,0<K.K x y→RelentrCone (K.massA p x y) (K.massB p x y) (r x y)) ∧ (∑ x,∑ y,if 0<K.K x y then r x y else 0)≤c) ↔ K.ChamberFeasible A t p ∧ K.Sigma p≤c:=by sorry
end FixedChannel end TraceEntropy.Classical end DonorClassicalLinearTmax
section DonorClassicalReset
open scoped BigOperators
open Finset Set
open TraceEntropy.Binary TraceEntropy.Binary.Experiment
namespace TraceEntropy.Classical
namespace FixedChannel
variable {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (K:FixedChannel X Y)
theorem classical_reset_benchmark (A:Finset X) (p:X→ℝ) (hp:Law p) (hc:K.Chamber A p) : binaryKL (∑ x∈A,K.μ x) ((∑ x∈A,K.μ x)+K.Delta p/2)≤K.Sigma p:=by sorry
theorem strict_hahn_benchmark (p:X→ℝ) (hp:Law p) :
    let A:=univ.filter fun x=>K.μ x<p x
    binaryKL (∑ x∈A,K.μ x) ((∑ x∈A,K.μ x)+K.Delta p/2)≤K.Sigma p:=by sorry
end FixedChannel end TraceEntropy.Classical end DonorClassicalReset
section DonorClassicalResetSharp
open scoped BigOperators
open Finset Set
open TraceEntropy.Binary TraceEntropy.Binary.Experiment
namespace TraceEntropy.Classical
namespace FixedChannel
variable {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (K:FixedChannel X Y)
def refMass (A:Finset X):ℝ:=∑ x∈A,K.μ x
def reset : FixedChannel X Unit where
  K:=fun _ _=>1
  K_nonneg:=by intros; norm_num
  row_sum:=by intro x; simp
  μ:=K.μ
  μ_pos:=K.μ_pos
  μ_sum:=K.μ_sum
  output_support:=by intro y; simp [K.μ_sum]
def resetInput (A:Finset X) (t:ℝ) (i:X):ℝ:= if i∈A then K.μ i*(K.refMass A+t)/K.refMass A else K.μ i*(1-K.refMass A-t)/(1-K.refMass A)
theorem resetInput_exact (A:Finset X) (t:ℝ) (ha:0<K.refMass A) (ha':K.refMass A<1) (ht:0≤t) (ht':K.refMass A+t≤1) : Law (K.resetInput A t) ∧ K.reset.Delta (K.resetInput A t)=2*t ∧ K.reset.Sigma (K.resetInput A t)=binaryKL (K.refMass A) (K.refMass A+t):=by sorry
theorem reset_extremal : K.coefficient≤K.reset.coefficient:=by sorry
def identity : FixedChannel X X where
  K:=fun x y=>if x=y then 1 else 0
  K_nonneg:=by intro x y; split_ifs <;> norm_num
  row_sum:=by intro x; simp
  μ:=K.μ
  μ_pos:=K.μ_pos
  μ_sum:=K.μ_sum
  output_support:=by
    intro y; rw [Finset.sum_eq_single y]
    · rw [if_pos rfl,mul_one]; exact K.μ_pos y
    · intro x hx hxy; rw [if_neg hxy,mul_zero]
    · exact fun hy=>False.elim (hy (Finset.mem_univ y))
theorem identity_lossless (p:X→ℝ) : K.identity.Delta p=0 ∧ K.identity.Sigma p=0:=by sorry
end FixedChannel end TraceEntropy.Classical end DonorClassicalResetSharp
section DonorClassicalReferenceReset
open scoped BigOperators
open Finset Set
open TraceEntropy.Binary TraceEntropy.Binary.Experiment
namespace TraceEntropy.Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
namespace FixedChannel
variable (K:FixedChannel X Y)
def resetToReference : FixedChannel X X where
  K:=fun _ y=>K.μ y
  K_nonneg:=fun _ y=>(K.μ_pos y).le
  row_sum:=fun _=>K.μ_sum
  μ:=K.μ
  μ_pos:=K.μ_pos
  μ_sum:=K.μ_sum
  output_support:=by
    intro y
    rw [←Finset.sum_mul,K.μ_sum,one_mul]
    exact K.μ_pos y
theorem reference_reset_out (p:X→ℝ) (hp:Law p) (y:X): K.resetToReference.out p y=K.μ y:=by sorry
theorem reference_reset_losses (p:X→ℝ) (hp:Law p): K.resetToReference.Delta p=K.reset.Delta p ∧ K.resetToReference.Sigma p=K.reset.Sigma p:=by sorry
theorem reference_reset_coefficient_eq : K.resetToReference.coefficient=K.reset.coefficient:=by sorry
theorem literal_reference_reset_extremal : K.coefficient≤K.resetToReference.coefficient:=by sorry
theorem literal_reference_reset_sharp (A:Finset X) (t:ℝ) (ha:0<K.refMass A) (ha':K.refMass A<1) (ht:0≤t) (ht':K.refMass A+t≤1): Law (K.resetInput A t)∧K.resetToReference.Delta (K.resetInput A t)=2*t∧ K.resetToReference.Sigma (K.resetInput A t)=binaryKL (K.refMass A) (K.refMass A+t):=by sorry
end FixedChannel end TraceEntropy.Classical end DonorClassicalReferenceReset
section DonorCompositionCore
open scoped BigOperators
open Set Filter Real
namespace TraceEntropy.Composition
variable {S : Type*}
def loss (d : S→ℝ) (F : S→S) (x : S) : ℝ := d x-d (F x)
def prod (e : S→ℝ) (F : S→S) (x : S) : ℝ := e x-e (F x)
def ratio (d e : S→ℝ) (F : S→S) (x : S) : ℝ := (loss d F x)^2/(2*prod e F x)
def values (d e : S→ℝ) (F : S→S) : Set ℝ := insert 0 {r:ℝ|∃ x:S,0<prod e F x∧r=ratio d e F x}
def coeff (d e : S→ℝ) (F : S→S) : ℝ := sSup (values d e F)
def Envelope (d e : S→ℝ) (F : S→S) : Prop := ∀ x,0≤prod e F x ∧ (loss d F x)^2≤2*prod e F x
theorem loss_telescope (d : S→ℝ) (F G : S→S) (x : S) : loss d (G∘F) x=loss d F x+loss d G (F x):=by sorry
theorem prod_telescope (e : S→ℝ) (F G : S→S) (x : S) : prod e (G∘F) x=prod e F x+prod e G (F x):=by sorry
theorem coefficient_composition (d e : S→ℝ) (F G : S→S) (hF : Envelope d e F) (hG : Envelope d e G) (hGF : Envelope d e (G∘F)) : coeff d e (G∘F)≤min 1 (coeff d e F+coeff d e G):=by sorry
def c (s:ℝ) : ℝ := (1-s)/(1+s)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def smin (T : V→ₗ[ℝ] V) : ℝ := sInf {r:ℝ|∃ v:V,‖v‖=1∧r=‖T v‖}
theorem unital_actual_bound (T U : V→ₗ[ℝ] V) (hV : ∃ v:V,‖v‖=1) : c (smin (T.comp U))≤(c (smin T)+c (smin U))/(1+c (smin T)*c (smin U)):=by sorry
end TraceEntropy.Composition end DonorCompositionCore
section DonorPottsCore
open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
structure Mixture (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  ρ : ι → ℝ
  w_pos : ∀ j, 0 < w j
  w_sum : ∑ j, w j = 1
  ρ_nonneg : ∀ j, 0 ≤ ρ j
  ρ_le : ∀ j, ρ j ≤ 1
  nonident : ∃ j, ρ j < 1
namespace Mixture
variable (M : Mixture ι)
def moment (n : ℕ) : ℝ := ∑ j, M.w j * M.ρ j ^ n
def β : ℝ := 1 - M.moment 1
def scale (ρ r : ℝ) : ℝ := 1 - ρ + ρ*r
def xlog (r : ℝ) : ℝ := r*Real.log r
def φ (r : ℝ) : ℝ := xlog r - ∑ j, M.w j * xlog (scale (M.ρ j) r)
variable {α : Type*} [Fintype α] [DecidableEq α]
def cardR (A : Finset α) : ℝ := A.card
def mean (A : Finset α) (r : α → ℝ) : ℝ := (∑ i ∈ A, r i)/cardR A
def twoLevel (A : Finset α) (r : α→ℝ) (i : α) : ℝ := if i∈A then mean A r else mean Aᶜ r
def totalΦ (r : α→ℝ) : ℝ := ∑ i, M.φ (r i)
theorem chamber_unique (A : Finset α) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (r : α→ℝ) (hr : ∀ i, 0≤r i) : M.totalΦ (twoLevel A r) ≤ M.totalΦ r ∧ (M.totalΦ (twoLevel A r)=M.totalΦ r ↔ r=twoLevel A r):=by sorry
def uniform (α : Type*) [Fintype α] : ℝ := 1/(Fintype.card α:ℝ)
def pottsOutput (j : ι) (p : α→ℝ) (x : α) : ℝ := M.ρ j*p x + (1-M.ρ j)*uniform α
def decrement (p : α→ℝ) : ℝ := (∑ x, |p x-uniform α|) - ∑ j, M.w j*(∑ x, |M.pottsOutput j p x-uniform α|)
def entropy (p : α→ℝ) : ℝ := (∑ x, rel (p x) (uniform α)) - ∑ j, M.w j*(∑ x, rel (M.pottsOutput j p x) (uniform α))
theorem decrement_formula (p : α→ℝ) : M.decrement p=M.β*(∑ x,|p x-uniform α|):=by sorry
theorem entropy_formula [Nonempty α] (p : α→ℝ) : M.entropy p=uniform α*M.totalΦ (fun x=>p x/uniform α):=by sorry
def g (a t : ℝ) : ℝ := TraceEntropy.Binary.Experiment.binaryKL a (a+t)
def G (a t : ℝ) : ℝ := g a t - ∑ j, M.w j * g a (M.ρ j*t)
end Mixture end TraceEntropy.Potts end DonorPottsCore
section DonorPottsBinary
open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary TraceEntropy.Binary.Experiment
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M : Mixture ι)
def Q (a t : ℝ) : ℝ := if t=0 then (1-M.moment 2)*h a/2 else M.G a t/t^2
end Mixture end TraceEntropy.Potts end DonorPottsBinary
section DonorPottsFrontier
open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary TraceEntropy.Binary.Experiment
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def cutWeight (ρ r : ℝ) : ℝ := 1-max ρ r
namespace Mixture
variable (M : Mixture ι)
def W (r : ℝ) : ℝ := ∑ j,M.w j*cutWeight (M.ρ j) r
theorem Q_repr (a t : ℝ) (ha : a∈Set.Ioo (0:ℝ) 1) (ht : t∈Experiment.domain a) : M.Q a t=∫ r in (0:ℝ)..1,M.W r*h (a+r*t):=by sorry
theorem W_integral : (∫ r in (0:ℝ)..1,M.W r)=(1-M.moment 2)/2:=by sorry
theorem central_comparison (a₁ a₂ t : ℝ) (h1 : 0<a₁) (h12 : a₁<a₂) (h2 : a₂≤1/2) (ht : t∈Set.Ico (0:ℝ) (1-a₁)) : M.Q a₂ (((1/2-a₂)/(1/2-a₁))*t)<M.Q a₁ t:=by sorry
theorem moment_lower (a t : ℝ) (ha : a∈Set.Ioo (0:ℝ) 1) (ht : t∈Experiment.domain a) : 2*(1-M.moment 2)≤M.Q a t:=by sorry
end Mixture end TraceEntropy.Potts end DonorPottsFrontier
section DonorPottsFinite
open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M : Mixture ι)
theorem complement_domination (a t : ℝ) (ha : a∈Ioo (0:ℝ) (1/2)) (ht : t∈Icc (0:ℝ) a) : M.G a t≤M.G (1-a) t:=by sorry
theorem complement_strict (a t : ℝ) (ha : a∈Ioo (0:ℝ) (1/2)) (ht : t∈Ioc (0:ℝ) a) : M.G a t<M.G (1-a) t:=by sorry
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
def probLaw (p : α→ℝ) : Prop := (∀ i, 0≤p i) ∧ ∑ i,p i=1
def fraction (A : Finset α) : ℝ := cardR A*uniform α
def mass (A : Finset α) (p : α→ℝ) : ℝ := ∑ i∈A,p i
def chamberLaw (A : Finset α) (t : ℝ) (i : α) : ℝ := if i∈A then uniform α+t/cardR A else uniform α-t/cardR Aᶜ
theorem uniform_pos : 0<uniform α:=by sorry
theorem chamber_entropy_min (A : Finset α) (hA : A.Nonempty) (hc : Aᶜ.Nonempty) (p : α→ℝ) (hp : probLaw p) (t : ℝ) (ht : mass A p=fraction A+t) : M.entropy (chamberLaw A t)≤M.entropy p ∧ (M.entropy (chamberLaw A t)=M.entropy p ↔ p=chamberLaw A t):=by sorry
theorem chamber_entropy_value (A : Finset α) (hA : A.Nonempty) (hc : Aᶜ.Nonempty) (t : ℝ) : M.entropy (chamberLaw A t)=M.G (fraction A) t:=by sorry
end Mixture end TraceEntropy.Potts end DonorPottsFinite
section DonorPottsSelection
open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M : Mixture ι)
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
theorem sum_uniform : ∑ _i : α,uniform α=1:=by sorry
def eligible (A : Finset α) (t : ℝ) : Prop := A.Nonempty ∧ Aᶜ.Nonempty ∧ fraction A≤1/2 ∧ t≤1-fraction A
theorem frontier (t : ℝ) (ht : 0<t) (he : ∃ A : Finset α, eligible A t) : ∃ A : Finset α, eligible A t ∧ (∀ B : Finset α, eligible B t→M.G (fraction A) t≤M.G (fraction B) t) ∧ probLaw (chamberLaw A t) ∧ M.decrement (chamberLaw A t)=2*M.β*t ∧ M.entropy (chamberLaw A t)=M.G (fraction A) t ∧ (∀ p:α→ℝ, probLaw p→M.decrement p=2*M.β*t→M.entropy (chamberLaw A t)≤M.entropy p):=by sorry
theorem eligible_card (A : Finset α) (t : ℝ) (hA : eligible A t) : 1≤A.card ∧ A.card≤Fintype.card α/2 ∧ t≤1-(A.card:ℝ)/(Fintype.card α:ℝ):=by sorry
end Mixture end TraceEntropy.Potts end DonorPottsSelection
section DonorPottsActualFlagCore
open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary
open TraceEntropy.Classical
namespace TraceEntropy.Potts
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M:Mixture ι)
variable {α:Type*} [Fintype α] [DecidableEq α] [Nonempty α]
def flaggedEntry (x:α) (o:ι×α):ℝ:= M.w o.1*(M.ρ o.1*(if x=o.2 then 1 else 0)+(1-M.ρ o.1)*uniform α)
theorem flaggedEntry_nonneg (x:α) (o:ι×α): 0≤M.flaggedEntry x o:=by sorry
theorem flaggedEntry_rowSum (x:α): ∑ o:ι×α,M.flaggedEntry x o=1:=by sorry
theorem flagged_joint_out (p:α→ℝ) (hp:probLaw p) (j:ι) (y:α): ∑ x,p x*M.flaggedEntry x (j,y)=M.w j*M.pottsOutput j p y:=by sorry
theorem uniform_probLaw : probLaw (fun _ : α=>uniform α):=by sorry
theorem pottsOutput_uniform (j:ι) (y:α): M.pottsOutput j (fun _ : α=>uniform α) y=uniform α:=by sorry
def flaggedChannel (α:Type*) [Fintype α] [DecidableEq α] [Nonempty α]:
    FixedChannel α (ι×α) where
  K:=M.flaggedEntry
  K_nonneg:=M.flaggedEntry_nonneg
  row_sum:=M.flaggedEntry_rowSum
  μ:=fun _=>uniform α
  μ_pos:=fun _=>uniform_pos
  μ_sum:=sum_uniform
  output_support:=by
    intro o
    rw [M.flagged_joint_out (fun _=>uniform α) uniform_probLaw o.1 o.2,
      M.pottsOutput_uniform]
    exact mul_pos (M.w_pos o.1) uniform_pos
theorem flagged_channel_out (p:α→ℝ) (hp:probLaw p) (j:ι) (y:α): (M.flaggedChannel α).out p (j,y)=M.w j*M.pottsOutput j p y:=by sorry
theorem actual_flagged_channel_losses (p:α→ℝ) (hp:probLaw p): (M.flaggedChannel α).Delta p=M.decrement p∧ (M.flaggedChannel α).Sigma p=M.entropy p:=by sorry
end Mixture end TraceEntropy.Potts end DonorPottsActualFlagCore
section DonorPottsCoefficient
open scoped BigOperators Interval Topology
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M : Mixture ι)
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
def central (α : Type*) [Fintype α] : ℝ := ((Fintype.card α/2:ℕ):ℝ)/(Fintype.card α:ℝ)
def actualRatio (p : α→ℝ) : ℝ := (M.decrement p)^2/(2*M.entropy p)
def admissible (p : α→ℝ) : Prop := probLaw p ∧ 0<M.entropy p
def coefficient (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] : ℝ := sSup {v:ℝ | ∃ p:α→ℝ, M.admissible p ∧ v=M.actualRatio p}
theorem central_coefficient (hn : 2≤Fintype.card α) : ∃ z∈Ico (0:ℝ) (1-central α), M.coefficient α=2*M.β^2/M.Q (central α) z ∧ (z=0↔central α=1/2) ∧ (∀ t∈Icc (0:ℝ) (1-central α),M.Q (central α) z≤M.Q (central α) t∧ (M.Q (central α) z=M.Q (central α) t↔t=z)):=by sorry
theorem central_even (hn : 2≤Fintype.card α) (he : Even (Fintype.card α)) : central α=1/2:=by sorry
theorem even_coefficient (hn : 2≤Fintype.card α) (he : Even (Fintype.card α)) : M.coefficient α=M.β^2/(1-M.moment 2):=by sorry
theorem central_odd (hn : 2≤Fintype.card α) (ho : Odd (Fintype.card α)) : central α<1/2 ∧ 4*central α*(1-central α)=1-1/(Fintype.card α:ℝ)^2:=by sorry
theorem odd_coefficient_bounds (hn : 2≤Fintype.card α) (ho : Odd (Fintype.card α)) : M.β^2/(1-M.moment 2)*(1-1/(Fintype.card α:ℝ)^2)<M.coefficient α ∧ M.coefficient α≤M.β^2/(1-M.moment 2):=by sorry
end Mixture end TraceEntropy.Potts end DonorPottsCoefficient
section DonorPottsOptimizers
open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M : Mixture ι)
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
theorem zero_decrement_uniform (p : α→ℝ) (h : M.decrement p=0) : ∀ i,p i=uniform α:=by sorry
theorem even_nonattainment (hn : 2≤Fintype.card α) (he : Even (Fintype.card α)) (p : α→ℝ) (hp : M.admissible p) : M.actualRatio p≠M.coefficient α:=by sorry
theorem odd_complete_optimizer (hn : 2≤Fintype.card α) (ho : Odd (Fintype.card α)) : ∃ z∈Ioo (0:ℝ) (1-central α), z*(deriv (M.G (central α)) z)=2*M.G (central α) z ∧ M.coefficient α=2*M.β^2/M.Q (central α) z ∧ (∀ p:α→ℝ, M.admissible p→ (M.actualRatio p=M.coefficient α↔ ∃ A:Finset α,A.card=Fintype.card α/2 ∧ p=chamberLaw A z)):=by sorry
end Mixture end TraceEntropy.Potts end DonorPottsOptimizers
section DonorPottsConsequences
open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M : Mixture ι)
theorem W_first_moment : (∫ r in (0:ℝ)..1,r*M.W r)=(1-M.moment 3)/6:=by sorry
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
theorem frontier_all_minimizers (p : α→ℝ) (hp : probLaw p) (t : ℝ) (ht : 0<t) (hd : M.decrement p=2*M.β*t) (hmin : ∀ q : α→ℝ,probLaw q→M.decrement q=2*M.β*t→M.entropy p≤M.entropy q) : ∃ A : Finset α, eligible A t ∧ p=chamberLaw A t ∧ ∀ B : Finset α, eligible B t→M.G (fraction A) t≤M.G (fraction B) t:=by sorry
theorem feasible_t_exists (hn : 2≤Fintype.card α) (t : ℝ) (ht : t≤1-uniform α) : ∃ A : Finset α,eligible A t:=by sorry
theorem feasible_decrement_range (p : α→ℝ) (hp : probLaw p) : 0≤M.decrement p ∧ M.decrement p≤2*M.β*(1-uniform α):=by sorry
end Mixture
def halfMixture : Mixture Unit where
  w:=fun _=>1
  ρ:=fun _=>1/2
  w_pos:=fun _=>by norm_num
  w_sum:=by simp
  ρ_nonneg:=fun _=>by norm_num
  ρ_le:=fun _=>by norm_num
  nonident:=⟨(),by norm_num⟩
theorem ternary_exact_witness :
    let D := (1/3)*Real.log 2-(1/2)*Real.log (9/8)
    (8/27:ℝ)<1/(18*D) ∧ 1/(18*D)≤halfMixture.coefficient (Fin 3):=by sorry
end TraceEntropy.Potts end DonorPottsConsequences
section DonorPottsZeroFrontier
open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary
namespace TraceEntropy.Potts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M : Mixture ι)
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
theorem zero_frontier_exact (hn : 2≤Fintype.card α) : ∃ A : Finset α, eligible A 0 ∧ probLaw (chamberLaw A 0) ∧ M.decrement (chamberLaw A 0)=0 ∧ M.entropy (chamberLaw A 0)=0 ∧ (∀ B : Finset α, eligible B 0→M.G (fraction B) 0=0) ∧ (∀ p:α→ℝ, probLaw p→M.decrement p=0→p=chamberLaw A 0 ∧ M.entropy p=0):=by sorry
theorem frontier_complete_all_decrements (hn : 2≤Fintype.card α) (δ:ℝ) (hδ : δ∈Icc (0:ℝ) (2*M.β*(1-uniform α))) : ∃ A:Finset α, eligible A (δ/(2*M.β)) ∧ (∀ B:Finset α, eligible B (δ/(2*M.β))→ M.G (fraction A) (δ/(2*M.β))≤M.G (fraction B) (δ/(2*M.β))) ∧ probLaw (chamberLaw A (δ/(2*M.β))) ∧ M.decrement (chamberLaw A (δ/(2*M.β)))=δ ∧ M.entropy (chamberLaw A (δ/(2*M.β)))=M.G (fraction A) (δ/(2*M.β)) ∧ (∀ p:α→ℝ, probLaw p→M.decrement p=δ→ M.entropy (chamberLaw A (δ/(2*M.β)))≤M.entropy p) ∧ (∀ p:α→ℝ, probLaw p→M.decrement p=δ→ (∀ q:α→ℝ, probLaw q→M.decrement q=δ→M.entropy p≤M.entropy q)→ ∃ B:Finset α, eligible B (δ/(2*M.β)) ∧ p=chamberLaw B (δ/(2*M.β)) ∧ ∀ C:Finset α, eligible C (δ/(2*M.β))→ M.G (fraction B) (δ/(2*M.β))≤M.G (fraction C) (δ/(2*M.β))):=by sorry
end Mixture end TraceEntropy.Potts end DonorPottsZeroFrontier
section DonorPottsActualFlagChannel
open scoped BigOperators Interval
open Finset Set Filter MeasureTheory intervalIntegral TraceEntropy.Binary
open TraceEntropy.Classical
namespace TraceEntropy.Potts
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
namespace Mixture
variable (M:Mixture ι)
variable {α:Type*} [Fintype α] [DecidableEq α] [Nonempty α]
theorem actual_flagged_channel_coefficient (hn:2≤Fintype.card α): (M.flaggedChannel α).coefficient=M.coefficient α:=by sorry
theorem actual_flagged_frontier (hn:2≤Fintype.card α) (δ:ℝ) (hδ:δ∈Icc (0:ℝ) (2*M.β*(1-uniform α))): ∃ A:Finset α,eligible A (δ/(2*M.β))∧ (∀ B:Finset α,eligible B (δ/(2*M.β))→M.G (fraction A) (δ/(2*M.β))≤M.G (fraction B) (δ/(2*M.β)))∧ FixedChannel.Law (chamberLaw A (δ/(2*M.β)))∧(M.flaggedChannel α).Delta (chamberLaw A (δ/(2*M.β)))=δ∧ (M.flaggedChannel α).Sigma (chamberLaw A (δ/(2*M.β)))=M.G (fraction A) (δ/(2*M.β))∧ (∀ p:α→ℝ,FixedChannel.Law p→(M.flaggedChannel α).Delta p=δ→(M.flaggedChannel α).Sigma (chamberLaw A (δ/(2*M.β)))≤(M.flaggedChannel α).Sigma p)∧ (∀ p:α→ℝ,FixedChannel.Law p→(M.flaggedChannel α).Delta p=δ→ (∀ q:α→ℝ,FixedChannel.Law q→(M.flaggedChannel α).Delta q=δ→(M.flaggedChannel α).Sigma p≤(M.flaggedChannel α).Sigma q)→ ∃ B:Finset α,eligible B (δ/(2*M.β))∧p=chamberLaw B (δ/(2*M.β))∧ ∀ C:Finset α,eligible C (δ/(2*M.β))→M.G (fraction B) (δ/(2*M.β))≤M.G (fraction C) (δ/(2*M.β))):=by sorry
end Mixture end TraceEntropy.Potts end DonorPottsActualFlagChannel
section DonorTensorDirection
open scoped BigOperators Kronecker Topology
open Matrix Finset Set Filter Real
namespace TraceEntropy.Composition
open TraceEntropy.Bloch Unitary
def pauliHalf (u v z : ℝ) : QubitMatrix := ρ u v z-ρ 0 0 0
abbrev WMat (n:ℕ) := Matrix (Wire n) (Wire n) ℂ
def tensor : (n:ℕ)→(Fin n→QubitMatrix)→WMat n
  | 0,_ => 1
  | n+1,f => f 0 ⊗ₖ tensor n (fun i=>f i.succ)
variable {I : Type*} [Fintype I] [DecidableEq I]
def hnTrace (A : Matrix I I ℂ) (h : A.IsHermitian) : ℝ := ∑ i,|h.eigenvalues i|
def maxmixQ (A : Matrix I I ℂ) (h : A.IsHermitian) : ℝ := (Fintype.card I:ℝ)*∑ i,(h.eigenvalues i)^2
theorem hyperbolic_product (n:ℕ) (s:Fin n→ℝ) (hs:∀ i,s i∈Ioc (0:ℝ) 1) : c (∏ i,s i)=Real.tanh (∑ i,Real.artanh (c (s i))):=by sorry
theorem repeated_nonisometric_limit (s:ℝ) (hs:s∈Ico (0:ℝ) 1) : Tendsto (fun n:ℕ=>c (s^n)) atTop (𝓝 1):=by sorry
theorem tensor_pauli_witness (n:ℕ) (hn:0<n) (u v z x y w s : Fin n→ℝ) (hi : ∀ i,(u i)^2+(v i)^2+(z i)^2=1) (ho : ∀ i,(x i)^2+(y i)^2+(w i)^2=1) (hs : ∀ i,s i∈Icc (0:ℝ) 1) (L : Fin n→QubitMatrix→ₗ[ℂ] QubitMatrix) (T : WMat n→ₗ[ℂ] WMat n) (hT : ∀ f:Fin n→QubitMatrix,T (tensor n f)=tensor n (fun i=>L i (f i))) (hL : ∀ i,L i (pauliHalf (u i) (v i) (z i))= (s i:ℂ) • pauliHalf (x i) (y i) (w i)) (hp : ∏ i,s i<1) : ∃ X:WMat n, ∃ hX:X.IsHermitian, ∃ hTX:(T X).IsHermitian, X.trace=0 ∧ 0<maxmixQ X hX-maxmixQ (T X) hTX ∧ (hnTrace X hX-hnTrace (T X) hTX)^2/ (maxmixQ X hX-maxmixQ (T X) hTX)=c (∏ i,s i):=by sorry
def tangentValues (n : ℕ) (T : WMat n→ₗ[ℂ] WMat n) : Set ℝ := insert 0 {v:ℝ|∃ X:WMat n, ∃ hX:X.IsHermitian, ∃ hTX:(T X).IsHermitian, X.trace=0 ∧ 0<maxmixQ X hX-maxmixQ (T X) hTX ∧ v=(hnTrace X hX-hnTrace (T X) hTX)^2/ (maxmixQ X hX-maxmixQ (T X) hTX)}
theorem tensor_witness_lower (n:ℕ) (T:WMat n→ₗ[ℂ] WMat n) (r:ℝ) (hr:∃ X:WMat n, ∃ hX:X.IsHermitian, ∃ hTX:(T X).IsHermitian, X.trace=0 ∧ 0<maxmixQ X hX-maxmixQ (T X) hTX ∧ (hnTrace X hX-hnTrace (T X) hTX)^2/ (maxmixQ X hX-maxmixQ (T X) hTX)=r) (hb:BddAbove (tangentValues n T)) : r≤sSup (tangentValues n T):=by sorry
end TraceEntropy.Composition end DonorTensorDirection

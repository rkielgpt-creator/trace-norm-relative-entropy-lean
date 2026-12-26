module
public import TraceNormV2ExplicitProofAux
public import QuantumChannel
public import QuantumTangent
public import BlochMatrix
public import Mathlib.Topology.Order.Compact
@[expose] public section

open Set Filter Matrix
open scoped BigOperators ComplexConjugate Topology ComplexOrder
noncomputable section
namespace TraceEntropy.Quantum
open TraceEntropy.Bloch

abbrev BlochVec := Fin 3→ℝ

def bNorm (x:BlochVec) : ℝ := Real.sqrt ((x 0)^2+(x 1)^2+(x 2)^2)

def inBall (x:BlochVec) : Prop := bNorm x≤1

def bSphere : Set BlochVec := {x | bNorm x=1}

def bMat (x:BlochVec) : QMat (Fin 2) := TraceEntropy.Bloch.ρ (x 0) (x 1) (x 2)

def b0 : QMat (Fin 2) := bMat 0

def bLin (x:BlochVec) : QMat (Fin 2) := bMat x-b0

def bExtract (A:QMat (Fin 2)) : BlochVec :=
  ![2*(A 0 1).re,-2*(A 0 1).im,(A 0 0).re-(A 1 1).re]

theorem bNorm_nonneg (x:BlochVec) : 0≤bNorm x:=Real.sqrt_nonneg _

theorem bNorm_sq (x:BlochVec) : bNorm x ^ 2=(x 0)^2+(x 1)^2+(x 2)^2 :=
  Real.sq_sqrt (by positivity)

theorem bNorm_cont : Continuous bNorm := by unfold bNorm; fun_prop

@[simp] theorem bNorm_zero : bNorm (0:BlochVec)=0 := by simp [bNorm]

theorem bNorm_eq_zero (x:BlochVec) : bNorm x=0↔x=0 := by
  constructor
  · intro h; have hh:=bNorm_sq x; rw [h,zero_pow (by norm_num : 2≠0)] at hh
    have h0:(x 0)^2=0:=by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
    have h1:(x 1)^2=0:=by nlinarith [sq_nonneg (x 0),sq_nonneg (x 2)]
    have h2:(x 2)^2=0:=by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
    funext i
    fin_cases i
    · change x 0=0; exact sq_eq_zero_iff.mp h0
    · change x 1=0; exact sq_eq_zero_iff.mp h1
    · change x 2=0; exact sq_eq_zero_iff.mp h2
  · rintro rfl; exact bNorm_zero

theorem bNorm_smul (a:ℝ) (x:BlochVec) : bNorm (a • x)=|a| * bNorm x := by
  have hs : (bNorm (a • x))^2=(|a| * bNorm x)^2 := by
    rw [bNorm_sq,mul_pow,sq_abs,bNorm_sq]
    simp [Pi.smul_apply]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · exact h
  · have hh:=bNorm_nonneg (a • x)
    have hr:0≤|a| * bNorm x:=mul_nonneg (abs_nonneg _) (bNorm_nonneg _)
    linarith

theorem bMat_herm (x:BlochVec) : (bMat x).IsHermitian:=ρ_hermitian _ _ _
theorem bMat_trace (x:BlochVec) : (bMat x).trace=1:=ρ_trace _ _ _
theorem bMat_psd_iff (x:BlochVec) : (bMat x).PosSemidef↔inBall x := by
  rw [bMat,inBall,bNorm,ρ_possemidef_iff,Real.sqrt_le_iff]
  norm_num

def bDensity (x:BlochVec) (h:inBall x) : Density (Fin 2) :=
  ⟨bMat x,(bMat_psd_iff x).2 h,bMat_trace x⟩

theorem zeroInBallCertificate : inBall (0 : BlochVec) :=
  let e : (0:ℝ)^2=0 := zero_pow (Nat.succ_ne_zero 1)
  let h1 : (0:ℝ)^2+0^2+0^2=(0+0)+0 := congrArg₂ (fun a b:ℝ=>a+b) (congrArg₂ (fun a b:ℝ=>a+b) e e) e
  let h2 : ((0:ℝ)+0)+0=0 := (congrArg (fun a:ℝ=>a+0) (zero_add (0:ℝ))).trans (zero_add (0:ℝ))
  let h3 : Real.sqrt ((0:ℝ)^2+0^2+0^2)=0 := (congrArg Real.sqrt (h1.trans h2)).trans Real.sqrt_zero
  show Real.sqrt ((0:ℝ)^2+0^2+0^2)≤1 from Eq.mpr (congrArg (fun a:ℝ=>a≤1) h3) (show (0:ℝ)≤1 from zero_le_one)
def maximallyMixed : Density (Fin 2) := bDensity 0 zeroInBallCertificate

theorem maximallyMixed_faithful : maximallyMixed.Faithful := by
  change (bMat 0).PosDef
  have hA:bMat 0=(1/2:ℝ) • (1:QMat (Fin 2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bMat,TraceEntropy.Bloch.ρ,Matrix.one_apply]
  rw [hA]
  exact Matrix.PosDef.one.smul (by norm_num : (0:ℝ)<1/2)

theorem bExtract_bMat (x:BlochVec) : bExtract (bMat x)=x := by
  funext i
  fin_cases i <;> simp [bExtract,bMat,TraceEntropy.Bloch.ρ] <;> ring

theorem bExtract_zero : bExtract (0:QMat (Fin 2))=0 := by
  funext i; fin_cases i <;> simp [bExtract]

theorem bExtract_add (A B:QMat (Fin 2)) : bExtract (A+B)=bExtract A+bExtract B := by
  funext i; fin_cases i <;> simp [bExtract] <;> ring

theorem bExtract_sub (A B:QMat (Fin 2)) : bExtract (A-B)=bExtract A-bExtract B := by
  funext i; fin_cases i <;> simp [bExtract] <;> ring

theorem bExtract_smul (a:ℝ) (A:QMat (Fin 2)) : bExtract (a • A)=a • bExtract A := by
  funext i; fin_cases i <;> simp [bExtract,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

theorem bLin_add (x y:BlochVec) : bLin (x+y)=bLin x+bLin y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bLin,b0,bMat,TraceEntropy.Bloch.ρ] <;> ring

theorem bLin_smul (a:ℝ) (x:BlochVec) : bLin (a • x)=a • bLin x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bLin,b0,bMat,TraceEntropy.Bloch.ρ,Complex.real_smul] <;> ring

theorem bMat_from_extract (A:QMat (Fin 2)) (hA:A.IsHermitian) (ht:A.trace=1) :
    bMat (bExtract A)=A := by
  obtain ⟨u,v,z,rfl⟩:=rho_surject A hA ht
  have h:=bExtract_bMat (![u,v,z]:BlochVec)
  simpa [bMat] using congrArg bMat h

theorem bDensity_exhaustive (ρ:Density (Fin 2)) :
    ∃ x:BlochVec,∃ hx:inBall x,ρ=bDensity x hx := by
  let x:=bExtract ρ.mat
  have he:bMat x=ρ.mat:=bMat_from_extract _ ρ.psd.isHermitian ρ.trace_one
  have hx:inBall x:=(bMat_psd_iff x).1 (by rw [he];exact ρ.psd)
  exact ⟨x,hx,density_eq_of_mat he.symm⟩

theorem bSphere_compact : IsCompact bSphere := by
  have hc:IsClosed bSphere:=isClosed_eq bNorm_cont continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _:Fin 3=>isCompact_Icc (a:=(-1:ℝ)) (b:=1))) hc ?_
  intro x hx i hi
  have hh:=bNorm_sq x
  have he:bNorm x=1:=hx
  rw [he] at hh
  have h0:(x 0)^2≤(1:ℝ)^2:=by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
  have h1:(x 1)^2≤(1:ℝ)^2:=by nlinarith [sq_nonneg (x 0),sq_nonneg (x 2)]
  have h2:(x 2)^2≤(1:ℝ)^2:=by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  fin_cases i
  · change x 0∈Icc (-1:ℝ) 1; exact abs_le.mp ((sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by simpa [sq_abs] using h0))
  · change x 1∈Icc (-1:ℝ) 1; exact abs_le.mp ((sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by simpa [sq_abs] using h1))
  · change x 2∈Icc (-1:ℝ) 1; exact abs_le.mp ((sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by simpa [sq_abs] using h2))

theorem bSphere_nonempty : bSphere.Nonempty := by
  refine ⟨![1,0,0],?_⟩
  norm_num [bSphere,bNorm]

variable {E:Type*} [Fintype E] [DecidableEq E]

/-- This is the real linear Bloch matrix induced by the actual Kraus channel,
not an independently supplied matrix with a supposed correspondence. -/
def blochT (C:Channel (Fin 2) E) : BlochVec→ₗ[ℝ] BlochVec where
  toFun x:=bExtract (C.apply (bLin x))
  map_add' x y:=by rw [bLin_add,C.apply_add,bExtract_add]
  map_smul' a x:=by
    change bExtract (C.apply (bLin (a • x)))=a • bExtract (C.apply (bLin x))
    rw [bLin_smul]
    change bExtract (C.apply ((a:ℂ) • bLin x))=_
    rw [C.apply_smul]
    exact bExtract_smul a _

theorem bT_cont (C:Channel (Fin 2) E) : Continuous (blochT C) :=
  (blochT C).continuous_of_finiteDimensional

theorem bT_formula (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (x:BlochVec) :
    C.apply (bMat x)=bMat (blochT C x) := by
  change C.apply b0=b0 at hu
  have hHerm:(C.apply (bMat x)).IsHermitian :=
    C.positiveTP.map_hermitian (bMat x) (bMat_herm x)
  have htr:(C.apply (bMat x)).trace=1:=by rw [C.apply_trace,bMat_trace]
  have he:bExtract (C.apply (bMat x))=blochT C x := by
    change bExtract (C.apply (bMat x))=bExtract (C.apply (bMat x-b0))
    rw [C.apply_sub,hu,bExtract_sub,show bExtract b0=0 from bExtract_bMat 0,sub_zero]
  exact (bMat_from_extract _ hHerm htr).symm.trans (congrArg bMat he)

theorem bT_ball (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (x:BlochVec) (hx:inBall x) :
    inBall (blochT C x) := by
  apply (bMat_psd_iff _).1
  rw [←bT_formula C hu x]
  exact C.apply_psd _ ((bMat_psd_iff x).2 hx)

theorem bT_contract (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) (x:BlochVec) :
    bNorm (blochT C x)≤bNorm x := by
  by_cases h:bNorm x=0
  · have e: x=0:=(bNorm_eq_zero x).1 h
    simp [e]
  · have hp:0<bNorm x:=lt_of_le_of_ne (bNorm_nonneg x) (Ne.symm h)
    let y:=(bNorm x)⁻¹ • x
    have hy:bNorm y=1:=by rw [bNorm_smul,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ h]
    have hh:=bT_ball C hu y hy.le
    unfold inBall at hh
    have he:bNorm (blochT C y)=(bNorm x)⁻¹*bNorm (blochT C x):=by
      dsimp [y]; rw [LinearMap.map_smul,bNorm_smul,abs_of_pos (inv_pos.mpr hp)]
    rw [he] at hh
    simpa using (inv_mul_le_iff₀ hp).mp hh

def leastSingular (C:Channel (Fin 2) E) : ℝ :=
  sInf ((fun x=>bNorm (blochT C x)) '' bSphere)

theorem leastSingular_attained (C:Channel (Fin 2) E) :
    ∃ x∈bSphere,bNorm (blochT C x)=leastSingular C ∧ ∀ y∈bSphere,leastSingular C≤bNorm (blochT C y) := by
  obtain ⟨x,hx,hm⟩:=bSphere_compact.exists_isMinOn bSphere_nonempty
    (bNorm_cont.comp (bT_cont C)).continuousOn
  have hb:BddBelow ((fun x=>bNorm (blochT C x)) '' bSphere):=⟨0,by rintro _ ⟨y,hy,rfl⟩;exact bNorm_nonneg _⟩
  have he:leastSingular C=bNorm (blochT C x):=by
    apply le_antisymm (csInf_le hb ⟨x,hx,rfl⟩)
    exact le_csInf (bSphere_nonempty.image _) (by rintro _ ⟨y,hy,rfl⟩;exact hm hy)
  refine ⟨x,hx,he.symm,?_⟩
  intro y hy
  rw [he]
  exact hm hy

theorem leastSingular_mem (C:Channel (Fin 2) E) (hu:Fixes C maximallyMixed) :
    leastSingular C∈Icc (0:ℝ) 1 := by
  obtain ⟨x,hx,he,_⟩:=leastSingular_attained C
  rw [←he]
  refine ⟨bNorm_nonneg _,(bT_contract C hu x).trans_eq hx⟩

end TraceEntropy.Quantum

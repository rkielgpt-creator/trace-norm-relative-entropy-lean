module
public import TraceNormV2ExplicitProofAux
public import ClassicalCone
@[expose] public section

open scoped BigOperators Topology
open Finset Set Filter
open TraceEntropy.Binary

noncomputable section
namespace TraceEntropy.Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
namespace FixedChannel
variable (K : FixedChannel X Y)

def line (p u : X→ℝ) (s : ℝ) : X→ℝ := fun x=>p x+u x*s

theorem out_line (p u : X→ℝ) (s : ℝ) (y : Y) :
    K.out (line p u s) y=K.out p y+K.out u y*s := by
  unfold out line
  simp_rw [add_mul,show ∀ x,u x*s*K.K x y=u x*K.K x y*s by intro x; ring,
    Finset.sum_add_distrib,←Finset.sum_mul]

theorem out_pos_of_positive (p : X→ℝ) (hp : ∀ x,0<p x) (y : Y) : 0<K.out p y := by
  have hex : ∃ x,0<K.K x y := by
    by_contra h
    push_neg at h
    have hh : ∀ x,K.K x y=0 := fun x=>le_antisymm (h x) (K.K_nonneg x y)
    have hz : K.ν y=0 := by unfold ν out; simp [hh]
    exact (K.ν_pos y).ne' hz
  obtain ⟨x,hx⟩ := hex
  unfold out
  exact Finset.sum_pos' (fun x _=>mul_nonneg (hp x).le (K.K_nonneg x y))
    ⟨x,mem_univ x,mul_pos (hp x) hx⟩

def lineD1 (p u : X→ℝ) (s : ℝ) : ℝ :=
  (∑ x,ar1 (p x) (u x) (K.μ x) s)-
  ∑ y,ar1 (K.out p y) (K.out u y) (K.ν y) s

def lineD2 (p u : X→ℝ) (s : ℝ) : ℝ :=
  (∑ x,ar2 (p x) (u x) s)-∑ y,ar2 (K.out p y) (K.out u y) s

theorem Sigma_line_deriv (p u : X→ℝ) (s : ℝ)
    (hp : ∀ x,p x+u x*s≠0) (hq : ∀ y,K.out p y+K.out u y*s≠0) :
    HasDerivAt (fun s=>K.Sigma (line p u s)) (K.lineD1 p u s) s := by
  have h1 : HasDerivAt (fun s=>∑ x,ar (p x) (u x) (K.μ x) s)
      (∑ x,ar1 (p x) (u x) (K.μ x) s) s := by
    apply HasDerivAt.fun_sum
    intro x hx; exact ar_deriv _ _ _ _ (hp x)
  have h2 : HasDerivAt (fun s=>∑ y,ar (K.out p y) (K.out u y) (K.ν y) s)
      (∑ y,ar1 (K.out p y) (K.out u y) (K.ν y) s) s := by
    apply HasDerivAt.fun_sum
    intro y hy; exact ar_deriv _ _ _ _ (hq y)
  convert h1.sub h2 using 1
  · funext z; simp [Sigma,line,ar,K.out_line]
  · rfl

theorem lineD1_deriv (p u : X→ℝ) (s : ℝ)
    (hp : ∀ x,p x+u x*s≠0) (hq : ∀ y,K.out p y+K.out u y*s≠0) :
    HasDerivAt (K.lineD1 p u) (K.lineD2 p u s) s := by
  have h1 : HasDerivAt (fun s=>∑ x,ar1 (p x) (u x) (K.μ x) s)
      (∑ x,ar2 (p x) (u x) s) s := by
    apply HasDerivAt.fun_sum
    intro x hx; exact ar1_deriv _ _ _ _ (hp x)
  have h2 : HasDerivAt (fun s=>∑ y,ar1 (K.out p y) (K.out u y) (K.ν y) s)
      (∑ y,ar2 (K.out p y) (K.out u y) s) s := by
    apply HasDerivAt.fun_sum
    intro y hy; exact ar1_deriv _ _ _ _ (hq y)
  convert h1.sub h2 using 1
  · rfl
  · rfl

def hessianForm (p u : X→ℝ) : ℝ :=
  (∑ x,(u x)^2/p x)-∑ y,(K.out u y)^2/K.out p y

/-- Literal Hessian quadratic form of the actual entropy production (50).
No fixed-reference or normalized tangent assumption is needed beyond
strictly positive coordinates of the base law. -/
theorem actual_hessian (p u : X→ℝ) (hp : ∀ x,0<p x) :
    deriv (deriv (fun s=>K.Sigma (line p u s))) 0=K.hessianForm p u := by
  have hx (x : X) : ∀ᶠ s in 𝓝 (0:ℝ),p x+u x*s≠0 := by
    have hc : ContinuousAt (fun s:ℝ=>p x+u x*s) 0 := by fun_prop
    have hn : p x+u x*0≠0 := by simpa using (hp x).ne'
    exact hc.eventually (isOpen_compl_singleton.mem_nhds (by simpa using hn))
  have hy (y : Y) : ∀ᶠ s in 𝓝 (0:ℝ),K.out p y+K.out u y*s≠0 := by
    have hc : ContinuousAt (fun s:ℝ=>K.out p y+K.out u y*s) 0 := by fun_prop
    have hn : K.out p y+K.out u y*0≠0 := by simpa using (K.out_pos_of_positive p hp y).ne'
    exact hc.eventually (isOpen_compl_singleton.mem_nhds (by simpa using hn))
  have he : deriv (fun s=>K.Sigma (line p u s)) =ᶠ[𝓝 0] K.lineD1 p u := by
    filter_upwards [Filter.eventually_all.mpr hx,Filter.eventually_all.mpr hy] with s hs1 hs2
    exact (K.Sigma_line_deriv p u s hs1 hs2).deriv
  have hh : HasDerivAt (deriv (fun s=>K.Sigma (line p u s))) (K.lineD2 p u 0) 0 :=
    (K.lineD1_deriv p u 0 (fun x=>by simpa using (hp x).ne')
      (fun y=>by simpa using (K.out_pos_of_positive p hp y).ne')).congr_of_eventuallyEq he
  rw [hh.deriv]
  simp [lineD2,hessianForm,ar2]

/-- Positivity by the physical weighted-variance identity in each output. -/
theorem hessian_nonneg (p u : X→ℝ) (hp : ∀ x,0<p x) :
    0≤K.hessianForm p u := by
  have hout (y : Y) : 0<K.out p y := K.out_pos_of_positive p hp y
  have hpoint (y : Y) : (K.out u y)^2/K.out p y ≤∑ x,(u x)^2/p x*K.K x y := by
    let c := K.out u y/K.out p y
    have hvar : 0≤∑ x,p x*K.K x y*(u x/p x-c)^2 :=
      Finset.sum_nonneg fun x _=>mul_nonneg
        (mul_nonneg (hp x).le (K.K_nonneg x y)) (sq_nonneg _)
    have he1 (x : X) : p x*K.K x y*(u x/p x-c)^2=
      u x^2/p x*K.K x y-2*c*(u x*K.K x y)+c^2*(p x*K.K x y) := by
      field_simp [(hp x).ne'] <;> ring
    simp_rw [he1,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hvar
    change 0≤(∑ x,u x^2/p x*K.K x y)-2*c*K.out u y+c^2*K.out p y at hvar
    have he2 : -2*c*K.out u y+c^2*K.out p y=-((K.out u y)^2/K.out p y) := by
      dsimp [c]
      field_simp [(hout y).ne'] <;> ring
    have hvar' : 0≤(∑ x,u x^2/p x*K.K x y)+(-2*c*K.out u y+c^2*K.out p y) := by linarith
    rw [he2] at hvar'
    exact sub_nonneg.mp (by simpa only [sub_eq_add_neg] using hvar')
  have hs : ∑ y,(K.out u y)^2/K.out p y ≤ ∑ y,∑ x,(u x)^2/p x*K.K x y :=
    Finset.sum_le_sum fun y _=>hpoint y
  rw [Finset.sum_comm] at hs
  simp_rw [← Finset.mul_sum,K.row_sum,mul_one] at hs
  exact sub_nonneg.mpr hs

end FixedChannel
end TraceEntropy.Classical


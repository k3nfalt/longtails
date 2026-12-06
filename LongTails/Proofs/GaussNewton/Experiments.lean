import Mathlib
import LongTails.Proofs.GaussNewton.Oscillator

open scoped BigOperators RealInnerProductSpace
open Finset Real
namespace GaussNewtonJMLR.Oscillator
noncomputable section

def residual {n} (φ : ℝ → ℝ) (x : V n) : V n :=
  WithLp.toLp 2 (Fin.cases (x 0 - 1) fun i ↦ x i.succ - φ (x i.castSucc))

def jac {n} (w : Fin n → ℝ) : V n →L[ℝ] V n :=
  (LinearMap.id - shift w).toContinuousLinearMap

@[simp] theorem jac_apply {n} (w : Fin n → ℝ) (v : V n) : jac w v = v - shift w v := rfl

theorem residual_deriv {φ dφ : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (dφ t) t)
    {n} (x : V n) : HasFDerivAt (residual φ)
      (jac (fun i ↦ dφ (x i.castSucc))) x := by
  rw [← hasFDerivWithinAt_univ]
  apply (hasFDerivWithinAt_piLp 2).mpr
  intro i
  apply HasFDerivAt.hasFDerivWithinAt
  cases i using Fin.cases with
  | zero =>
    convert (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin (n+1))).sub_const 1 using 1 <;> first | rfl | (ext v; simp [PiLp.sub_apply])
  | succ i =>
    convert (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i.succ).sub
      ((hφ _).comp_hasFDerivAt x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i.castSucc)) using 1 <;> rfl

def cheb (t : ℝ) := 2 * t^2 - 1
def trig (t : ℝ) := -cos (π*t)

theorem cheb_deriv (t : ℝ) : HasDerivAt cheb (4*t) t := by
  unfold cheb
  convert (((hasDerivAt_id t).pow 2).const_mul 2).sub_const 1 using 1 <;> first | rfl | (simp; ring)

theorem trig_deriv (t : ℝ) : HasDerivAt trig (π*sin (π*t)) t := by
  unfold trig
  convert (((hasDerivAt_id t).const_mul π).cos.neg) using 1 <;> first | rfl | (simp; ring)

theorem adjoint_bound {n} (A : V n →L[ℝ] V n) {C : ℝ}
    (hA : ∀ v, ‖v‖ ≤ C * ‖A v‖) (v : V n) : ‖v‖ ≤ C * ‖A.adjoint v‖ := by
  have hi : Function.Injective A := by
    intro x y h
    have := hA (x-y)
    exact sub_eq_zero.mp (by simpa [map_sub,h] using this)
  obtain ⟨x,hx⟩ := ((LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi) v
  change A x = v at hx
  by_cases hv : v = 0
  · simp [hv]
  have hh : ‖v‖^2 ≤ ‖A.adjoint v‖ * ‖x‖ := by
    rw [← real_inner_self_eq_norm_sq, ← hx, ← A.adjoint_inner_left]
    exact real_inner_le_norm _ _
  have hc := hA x
  rw [hx] at hc
  have h := hh.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  exact (le_of_mul_le_mul_right (a := ‖v‖) (by nlinarith) (norm_pos_iff.mpr hv))

theorem trig_nondegenerate {n} (x v : V n) :
    (∑ j ∈ range (n+1), π^j)⁻¹ ^ 2 * ‖v‖^2 ≤
      ‖(fderiv ℝ (residual trig) x).adjoint v‖^2 := by
  rw [(residual_deriv trig_deriv x).fderiv]
  have h := adjoint_bound (jac (fun i : Fin n ↦ π * sin (π * x i.castSucc))) (trig_bound x) v
  have hp : 0 < ∑ j ∈ range (n+1), π^j := Finset.sum_pos
    (fun j _ ↦ pow_pos pi_pos j) (by simp)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rwa [← div_eq_inv_mul, div_le_iff₀ hp, mul_comm]

def ones (n : ℕ) : V n := WithLp.toLp 2 (fun _ ↦ 1)
def start (n : ℕ) : V n := WithLp.toLp 2 (Fin.cases (-1) fun _ ↦ 1)

theorem root_iff {φ : ℝ → ℝ} (hp : φ 1 = 1) {n} (x : V n) :
    residual φ x = 0 ↔ x = ones n := by
  constructor
  · intro h
    ext i
    change x i = 1
    induction i using Fin.induction with
    | zero => exact sub_eq_zero.mp (congrArg (fun v : V n ↦ v 0) h)
    | succ i ih =>
      have hs := congrArg (fun v : V n ↦ v i.succ) h
      change x i.succ - φ (x i.castSucc) = 0 at hs
      exact sub_eq_zero.mp (by simpa [ih,hp] using hs)
  · rintro rfl
    ext i
    cases i using Fin.cases <;> simp [residual,ones,hp]

theorem start_residual {φ : ℝ → ℝ} (hm : φ (-1) = 1) (hp : φ 1 = 1) (n : ℕ) :
    residual φ (start n) = EuclideanSpace.single 0 (-2) := by
  ext i
  cases i using Fin.cases with
  | zero => norm_num [residual, start]
  | succ i =>
    rw [PiLp.single_apply]
    simp only [Fin.succ_ne_zero, ↓reduceIte, residual, start, WithLp.ofLp_toLp,
      Fin.cases_succ]
    have hen (j : Fin (n+1)) : φ (Fin.cases (-1 : ℝ) (fun _ ↦ 1) j) = 1 := by
      cases j using Fin.cases <;> assumption
    rw [hen,sub_self]

theorem adjoint_first {n} (w : Fin n → ℝ) (a : ℝ) :
    (jac w).adjoint (EuclideanSpace.single 0 a) = EuclideanSpace.single 0 a := by
  apply ext_inner_right ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [EuclideanSpace.inner_single_left, PiLp.sub_apply]

theorem start_gradient {φ dφ : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (dφ t) t)
    (hm : φ (-1) = 1) (hp : φ 1 = 1) (n : ℕ) :
    HasGradientAt (fun x : V n ↦ (1/2:ℝ)*‖residual φ x‖^2)
      (EuclideanSpace.single 0 (-2)) (start n) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert ((residual_deriv hφ (start n)).norm_sq.const_mul (1/2)) using 1
  ext v
  rw [start_residual hm hp]
  simp [InnerProductSpace.toDual_apply_apply,PiLp.sub_apply,EuclideanSpace.inner_single_left]

@[simp] theorem cheb_at_one : cheb 1 = 1 := by norm_num [cheb]
@[simp] theorem cheb_at_neg_one : cheb (-1) = 1 := by norm_num [cheb]
@[simp] theorem trig_at_one : trig 1 = 1 := by simp [trig]
@[simp] theorem trig_at_neg_one : trig (-1) = 1 := by simp [trig]

theorem trig_jac_identity {n} {x : V n} (hx : ∀ i, x i = -1 ∨ x i = 1) :
    fderiv ℝ (residual trig) x = ContinuousLinearMap.id ℝ (V n) := by
  rw [(residual_deriv trig_deriv x).fderiv]
  ext v i
  cases i using Fin.cases with
  | zero => simp [PiLp.sub_apply]
  | succ i =>
    rcases hx i.castSucc with hi | hi <;> simp [PiLp.sub_apply,hi]

theorem gradient_step (n : ℕ) :
    start n - EuclideanSpace.single 0 (-2) = ones n := by
  ext i
  cases i using Fin.cases <;> norm_num [start,ones,PiLp.sub_apply]

theorem first_armijo {φ : ℝ → ℝ} (hm : φ (-1) = 1) (hp : φ 1 = 1)
    (n : ℕ) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/2) :
    let x := start n
    let g : V n := EuclideanSpace.single 0 (-2)
    ¬(‖residual φ (x - (2:ℝ) • g)‖^2 / 2 ≤ ‖residual φ x‖^2 / 2 - c*2*‖g‖^2) ∧
      ‖residual φ (x-g)‖^2 / 2 ≤ ‖residual φ x‖^2 / 2 - c*‖g‖^2 := by
  dsimp only
  rw [gradient_step, (root_iff hp _).2 rfl, start_residual hm hp,
    PiLp.norm_single]
  have hf : residual φ (start n - (2:ℝ) • EuclideanSpace.single 0 (-2)) 0 = 2 := by
    norm_num [residual,start,PiLp.sub_apply,PiLp.smul_apply]
  have hi := PiLp.norm_apply_le (p := 2)
    (residual φ (start n - (2:ℝ) • EuclideanSpace.single 0 (-2))) 0
  rw [hf] at hi
  norm_num at hi ⊢
  constructor <;> nlinarith

end
end GaussNewtonJMLR.Oscillator

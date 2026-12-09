import LongTails.Proofs.GaussNewton.CompositeExecution

namespace GaussNewton.ConvexModels
open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {m : E → E → ℝ} {L ε R s : ℝ}

omit [InnerProductSpace ℝ E] [ProperSpace E] in
private lemma start_optimal (ct : Continuous f) (ne : ∃ z, f z = s)
    (hR : infDist 0 {z | f z = s} ≤ R) (h : R ≤ 0) : f 0 = s := by
  exact ((isClosed_eq ct continuous_const).mem_iff_infDist_zero ne).mpr
    (le_antisymm (hR.trans h) infDist_nonneg)

lemma plain_budget (hm : Model f m L 0) (hL : 0 < L) (he : 0 < ε) (hR : 0 ≤ R)
    (x : ℕ → E) (hx : x 0 = 0) (hp : ∀ k, IsProx (m (x k)) (1/L) (x k) (x (k+1)))
    (ct : Continuous f) (ne : ∃ z, f z = s) (dist : infDist 0 {z | f z = s} ≤ R) :
    f (x ⌈L*R^2/(2*ε)⌉₊)-s ≤ ε := by
  generalize hk : ⌈L*R^2/(2*ε)⌉₊ = k
  have cap := Nat.le_ceil (L*R^2/(2*ε))
  rw [hk] at cap
  cases k with
  | zero =>
    have hh := (div_le_iff₀ (by positivity : 0<2*ε)).mp cap
    have hr0 : R ≤ 0 := by
      by_contra! hpos
      norm_num at hh
      nlinarith [mul_pos hL (sq_pos_of_pos hpos)]
    rw [hx,start_optimal ct ne dist hr0, sub_self]
    exact he.le
  | succ k =>
    have h := plain_distance_rate hm hL x hp ct ne k
    rw [hx] at h
    have hh := (div_le_iff₀ (by positivity : 0 < 2*ε)).mp cap
    push_cast at hh
    apply h.trans
    apply (div_le_iff₀ (by positivity)).mpr
    have hsq := mul_le_mul_of_nonneg_left ((sq_le_sq₀ infDist_nonneg hR).mpr dist) hL.le
    linarith

lemma accelerated_budget {A : ℕ → ℝ} {x u y : ℕ → E}
    (hm : Model f m L 0) (hL : 0 < L) (he : 0 < ε) (hR : 0 ≤ R) (hx : x 0 = 0)
    (hr : Accelerated m (fun _ ↦ L) A x u y) (ct : Continuous f)
    (ne : ∃ z, f z = s) (dist : infDist 0 {z | f z = s} ≤ R) :
    f (x ⌈Real.sqrt (2*L*R^2/ε)⌉₊)-s ≤ ε := by
  generalize hk : ⌈Real.sqrt (2*L*R^2/ε)⌉₊ = k
  have cap := Nat.le_ceil (Real.sqrt (2*L*R^2/ε))
  rw [hk] at cap
  have hsq := (Real.sqrt_le_iff.mp cap).2
  have hh := (div_le_iff₀ he).mp hsq
  cases k with
  | zero =>
    have hr0 : R ≤ 0 := by
      by_contra! hpos
      norm_num at hh
      nlinarith [mul_pos hL (sq_pos_of_pos hpos)]
    rw [hx,start_optimal ct ne dist hr0,sub_self]
    exact he.le
  | succ k =>
    obtain ⟨h₁,h₂⟩ := accelerated_distance_rate hm hL le_rfl hr ct ne k
    simp only [mul_zero,add_zero,hx] at h₁ h₂
    apply (h₁.trans h₂).trans
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast at hh
    have hsq' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ infDist_nonneg hR).mpr dist)
      (show 0 ≤ 2*L by positivity)
    nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) k)]

end GaussNewton.ConvexModels

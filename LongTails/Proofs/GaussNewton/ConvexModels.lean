import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

namespace GaussNewton.ConvexModels

open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def IsProx (m : E → ℝ) (a : ℝ) (v p : E) : Prop :=
  ∀ z, a * m p + ‖p - v‖ ^ 2 / 2 ≤ a * m z + ‖z - v‖ ^ 2 / 2

structure Model (f : E → ℝ) (m : E → E → ℝ) (L δ : ℝ) : Prop where
  convex : ∀ x, ConvexOn ℝ univ (m x)
  lower : ∀ x z, m x z ≤ f z + δ
  upper : ∀ x z, f z ≤ m x z + L / 2 * ‖z - x‖ ^ 2 + δ

theorem convex_of_touching_minorants {f : E → ℝ} {m : E → E → ℝ}
    (hm : ∀ x, ConvexOn ℝ univ (m x)) (hl : ∀ x y, m x y ≤ f y)
    (ht : ∀ x, m x x = f x) : ConvexOn ℝ univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  change f z ≤ a * f x + b * f y
  rw [← ht z]
  exact ((hm z).2 (mem_univ x) (mem_univ y) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hl z x) ha) (mul_le_mul_of_nonneg_left (hl z y) hb))

theorem monotone_minorant {ι : Type*} {h : (ι → ℝ) → ℝ} (hh : Monotone h)
    {linearized actual : ι → ℝ} (hminor : ∀ i, linearized i ≤ actual i) :
    h linearized ≤ h actual := hh hminor

theorem composite_error {H : Type*} [NormedAddCommGroup H] {h : H → ℝ}
    (hh : LipschitzWith 1 h) {r j : H} {e : ℝ} (hr : ‖r - j‖ ≤ e) :
    |h r - h j| ≤ e := by
  simpa [Real.dist_eq, dist_eq_norm] using (hh.dist_le_mul r j).trans
    (show (1 : ℝ) * dist r j ≤ e by simpa [dist_eq_norm] using hr)

private theorem combo_sq (v p z : E) {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    ‖((1-t) • p + t • z) - v‖ ^ 2 =
      (1-t)*‖p-v‖^2 + t*‖z-v‖^2 - t*(1-t)*‖z-p‖^2 := by
  have e : (1-t) • p + t • z - v = (1-t) • (p-v) + t • (z-v) := by module
  have d : z-p = (z-v) - (p-v) := by abel
  rw [e, d, norm_add_sq_real, norm_sub_sq_real (z-v) (p-v), norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm (z-v) (p-v),
    Real.norm_of_nonneg (sub_nonneg.mpr h1), Real.norm_of_nonneg ht]
  ring

theorem three_point {m : E → ℝ} {a : ℝ} {v p : E} (hm : ConvexOn ℝ univ m)
    (ha : 0 ≤ a) (hp : IsProx m a v p) (z : E) :
    a*m p + ‖p-v‖^2/2 + ‖z-p‖^2/2 ≤ a*m z + ‖z-v‖^2/2 := by
  have H (t : ℝ) (ht : 0 < t) (h1 : t ≤ 1) :
      a*m p + ‖p-v‖^2/2 + (1-t)*‖z-p‖^2/2 ≤ a*m z + ‖z-v‖^2/2 := by
    have hc := hm.2 (mem_univ p) (mem_univ z) (sub_nonneg.mpr h1) ht.le
      (show 1-t+t = 1 by ring)
    simp only [smul_eq_mul] at hc
    have hx := hp ((1-t) • p + t • z)
    rw [combo_sq _ _ _ ht.le h1] at hx
    have hs := mul_le_mul_of_nonneg_left hc ha
    apply le_of_mul_le_mul_left (a := t) _ ht
    linarith only [hx, hs]
  have ht : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < t ∧ t ≤ 1 :=
    Filter.Eventually.and self_mem_nhdsWithin
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1)))
  apply le_of_tendsto_of_tendsto (f := fun t : ℝ ↦ a*m p + ‖p-v‖^2/2 + (1-t)*‖z-p‖^2/2)
    (g := fun _ : ℝ ↦ a*m z + ‖z-v‖^2/2) (b := nhdsWithin 0 (Ioi 0)) ?_ tendsto_const_nhds
    (ht.mono fun t ht ↦ H t ht.1 ht.2)
  have hc : Continuous (fun t : ℝ ↦ a*m p + ‖p-v‖^2/2 + (1-t)*‖z-p‖^2/2) := by fun_prop
  simpa only [sub_zero, one_mul] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

noncomputable def weight (A L : ℝ) := (1 + Real.sqrt (1+4*L*A))/(2*L)

theorem weight_spec {A L : ℝ} (hA : 0 ≤ A) (hL : 0 < L) :
    0 < weight A L ∧ L * (weight A L)^2 = A + weight A L := by
  unfold weight
  have hs := Real.sq_sqrt (show 0 ≤ 1+4*L*A by positivity)
  constructor
  · positivity
  · have he : 4*L*A = L*4*A := by ring
    rw [he] at hs ⊢
    field_simp
    nlinarith

structure Accelerated (m : E → E → ℝ) (L : ℕ → ℝ) (A : ℕ → ℝ)
    (x u y : ℕ → E) : Prop where
  zero : A 0 = 0
  start : u 0 = x 0
  weights : ∀ k, A (k+1) = A k + weight (A k) (L k)
  center : ∀ k, y k = (A k / A (k+1)) • x k + (weight (A k) (L k) / A (k+1)) • u k
  prox : ∀ k, IsProx (m (y k)) (weight (A k) (L k)) (u k) (u (k+1))
  average : ∀ k, x (k+1) = (A k / A (k+1)) • x k +
    (weight (A k) (L k) / A (k+1)) • u (k+1)

theorem accelerated_step {m : E → ℝ} {f : E → ℝ} {A a L δ : ℝ} {x u p z y w : E}
    (hA : 0 ≤ A) (ha : 0 < a) (hw : L*a^2 = A+a)
    (hy : y = (A/(A+a)) • x + (a/(A+a)) • u)
    (hz : z = (A/(A+a)) • x + (a/(A+a)) • p)
    (hc : ConvexOn ℝ univ m) (hu : f z ≤ m z + L/2 * ‖z-y‖^2 + δ)
    (hl : ∀ s, m s ≤ f s + δ) (hp : IsProx m a u p) :
    (A+a)*(f z-f w) + ‖w-p‖^2/2 ≤ A*(f x-f w) + ‖w-u‖^2/2 + 2*(A+a)*δ := by
  have hs : 0 < A+a := by linarith
  have ha' : 0 ≤ a/(A+a) := by positivity
  have hsum : A/(A+a) + a/(A+a) = 1 := by field_simp
  have hconv := hc.2 (mem_univ x) (mem_univ p) (div_nonneg hA hs.le) ha' hsum
  simp only [← hz, smul_eq_mul] at hconv
  have hd : z-y = (a/(A+a)) • (p-u) := by rw [hy, hz, smul_sub]; abel
  have hnorm : (A+a)*(L/2*‖z-y‖^2) = ‖p-u‖^2/2 := by
    rw [hd, norm_smul, Real.norm_of_nonneg ha']
    field_simp
    linear_combination ‖p-u‖^2 * hw
  have hh : (A+a) * m z ≤ A*m x + a*m p := by
    convert mul_le_mul_of_nonneg_left hconv hs.le using 1
    field_simp
  have hprox := three_point hc ha.le hp w
  linarith only [mul_le_mul_of_nonneg_left hu hs.le, hnorm, hh, hprox,
    mul_le_mul_of_nonneg_left (hl x) hA, mul_le_mul_of_nonneg_left (hl w) ha.le]

section Rates

variable {m : E → E → ℝ} {L A : ℕ → ℝ} {x u y : ℕ → E}
variable (run : Accelerated m L A x u y) (pos : ∀ k, 0 < L k)

include run pos in
theorem weight_nonneg (k : ℕ) : 0 ≤ A k := by
  induction k with
  | zero => rw [run.zero]
  | succ k ih => rw [run.weights]; exact add_nonneg ih (weight_spec ih (pos k)).1.le

include run pos in
theorem weight_pos (k : ℕ) : 0 < A (k+1) := by
  rw [run.weights]
  exact add_pos_of_nonneg_of_pos (weight_nonneg run pos k)
    (weight_spec (weight_nonneg run pos k) (pos k)).1

include run pos in
theorem accumulated (f : E → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (conv : ∀ k, ConvexOn ℝ univ (m (y k))) (lower : ∀ k z, m (y k) z ≤ f z + δ)
    (upper : ∀ k, f (x (k+1)) ≤ m (y k) (x (k+1)) + L k/2 * ‖x (k+1)-y k‖^2 + δ)
    (w : E) (n : ℕ) :
    A n*(f (x n)-f w) + ‖w-u n‖^2/2 ≤ ‖w-x 0‖^2/2 + 2*n*A n*δ := by
  induction n with
  | zero => simp [run.zero, run.start]
  | succ k ih =>
    obtain ⟨ha, hw⟩ := weight_spec (weight_nonneg run pos k) (pos k)
    have hstep := accelerated_step (weight_nonneg run pos k) ha hw
      (by simpa only [← run.weights k] using run.center k)
      (by simpa only [← run.weights k] using run.average k)
      (conv k) (upper k) (lower k) (run.prox k) (w := w)
    rw [←run.weights k] at hstep
    have hinc : 0 ≤ (k : ℝ)*(A (k+1)-A k)*δ := by
      rw [run.weights, add_sub_cancel_left]
      positivity
    push_cast
    linarith only [ih, hstep, hinc]

include run pos in
theorem weights_growth {M : ℝ} (bound : ∀ k, L k ≤ M) (k : ℕ) :
    ((k : ℝ)+2)^2 ≤ 4*M*A (k+1) := by
  have hM : 0 < M := (pos 0).trans_le (bound 0)
  induction k with
  | zero =>
    rw [run.weights, run.zero, weight]
    norm_num
    have hp := pos 0
    field_simp
    exact bound 0
  | succ k ih =>
    let a := weight (A (k+1)) (L (k+1))
    have hA := weight_nonneg run pos (k+1)
    obtain ⟨ha, he⟩ := weight_spec hA (pos (k+1))
    change 0 < a at ha
    change L (k+1)*a^2 = A (k+1)+a at he
    have hb : A (k+1)+a ≤ M*a^2 := by
      rw [← he]
      exact mul_le_mul_of_nonneg_right (bound _) (sq_nonneg _)
    have hMa : 1 ≤ M*a := by
      apply le_of_mul_le_mul_right (a := a) _ ha
      nlinarith only [hb,hA]
    have h2 : ((k:ℝ)+2)^2 ≤ (2*M*a-1)^2 := by
      nlinarith only [ih, mul_le_mul_of_nonneg_left hb hM.le]
    have hlin : (k:ℝ)+2 ≤ 2*M*a-1 := by
      by_contra! h
      nlinarith [mul_self_lt_mul_self (by linarith : 0 ≤ 2*M*a-1) h]
    rw [run.weights (k+1)]
    change ((↑(k+1) : ℝ)+2)^2 ≤ 4*M*(A (k+1)+a)
    push_cast
    nlinarith only [ih,hlin]

include run pos in
theorem accelerated_rate {f : E → ℝ} {M δ : ℝ} (model : Model f m M δ) (hδ : 0 ≤ δ)
    (bound : ∀ k, L k ≤ M)
    (test : ∀ k, f (x (k+1)) ≤ m (y k) (x (k+1)) + L k/2*‖x (k+1)-y k‖^2 + δ)
    (w : E) (k : ℕ) :
    f (x (k+1))-f w ≤ ‖w-x 0‖^2/(2*A (k+1)) + 2*(k+1)*δ ∧
    f (x (k+1))-f w ≤ 2*M*‖w-x 0‖^2/((k:ℝ)+2)^2 + 2*(k+1)*δ := by
  have h := accumulated run pos f δ hδ (fun j ↦ model.convex (y j))
    (fun j ↦ model.lower (y j)) test w (k+1)
  push_cast at h
  have hA := weight_pos run pos k
  have hh : f (x (k+1))-f w ≤ ‖w-x 0‖^2/(2*A (k+1)) + 2*(k+1)*δ := by
    apply (mul_le_mul_iff_left₀ hA).mp
    field_simp
    nlinarith only [h, sq_nonneg ‖w-u (k+1)‖]
  refine ⟨hh, hh.trans (add_le_add_left ?_ _)⟩
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_right (weights_growth run pos bound k)
    (sq_nonneg ‖w-x 0‖)]

theorem fixed_accelerated_rate {f : E → ℝ} {M δ : ℝ} (model : Model f m M δ)
    (hM : 0 < M) (hδ : 0 ≤ δ) (hr : Accelerated m (fun _ ↦ M) A x u y) (w : E) (k : ℕ) :
    f (x (k+1))-f w ≤ 2*M*‖w-x 0‖^2/((k:ℝ)+2)^2 + 2*(k+1)*δ :=
  (accelerated_rate hr (fun _ ↦ hM) model hδ (fun _ ↦ le_rfl)
    (fun j ↦ model.upper (y j) (x (j+1))) w k).2

end Rates

theorem plain_step {f : E → ℝ} {m : E → E → ℝ} {L : ℝ} {x p : E}
    (hm : Model f m L 0) (hL : 0 < L) (hp : IsProx (m x) (1/L) x p) (z : E) :
    f p ≤ f z + L/2 * ‖z-x‖^2 - L/2 * ‖z-p‖^2 := by
  have h := three_point (hm.convex x) (by positivity : 0 ≤ 1/L) hp z
  field_simp at h
  have hlo := hm.lower x z
  have hup := hm.upper x p
  linarith

theorem plain_rate {f : E → ℝ} {m : E → E → ℝ} {L : ℝ} (hm : Model f m L 0)
    (hL : 0 < L) (x : ℕ → E) (step : ∀ j, IsProx (m (x j)) (1/L) (x j) (x (j+1)))
    (z : E) (k : ℕ) :
    f (x (k+1))-f z ≤ L*‖z-x 0‖^2/(2*((k:ℝ)+1)) := by
  have pot (j : ℕ) : (j:ℝ)*(f (x j)-f z) + L/2*‖z-x j‖^2 ≤ L/2*‖z-x 0‖^2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hu := plain_step hm hL (step j) z
      have hdec := plain_step hm hL (step j) (x j)
      simp at hdec
      have hh : f (x (j+1)) ≤ f (x j) := by
        nlinarith [mul_nonneg hL.le (sq_nonneg ‖x j-x (j+1)‖)]
      push_cast
      nlinarith only [ih,hu,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg j)]
  apply (le_div_iff₀ (by positivity)).2
  have h := pot (k+1)
  push_cast at h
  nlinarith only [h,mul_nonneg hL.le (sq_nonneg ‖z-x (k+1)‖)]

end GaussNewton.ConvexModels

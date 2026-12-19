import LongTails.Proofs.FeedbackEnergy
import LongTails.Proofs.FeedbackGeometry

open DistributedTemplate
open LongTails.Setups.TimedErrorFeedback
open LongTails.Algorithms.TimedErrorFeedback
open LongTails.Algorithms.FeedbackPackets
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedFeedback

noncomputable section

namespace Trial

variable {p : Params} (a : Trial p)

variable {f : Point p → ℝ} {u : Point p}

def work (f : Point p → ℝ) (i : Fin 2) (k : ℕ) :=
  ((k : ℝ)+1)^2 * ‖a.v i (k+1) - a.g i (a.y k)‖^2 +
    8 * charge p.L f a.G (a.mom k) (a.mom (k+1))

def variation (i : Fin 2) (k : ℕ) :=
  if k = 0 then (0 : ℝ) else ((k : ℝ)+1)^2 * ‖a.v i (k+1) - a.v i k‖^2

lemma work_controls (hL : 0 < p.L) (H : a.Geometry f u) (i : Fin 2) (k : ℕ) :
    ((k : ℝ)+1)^2 * ‖a.v i (k+1) - a.g i (a.y k)‖^2 +
    (k : ℝ)^2 * ‖a.g i (a.y k) - a.g i (a.mom k).x‖^2 +
    ((k : ℝ)+1)^2 * ‖a.g i (a.mom (k+1)).x - a.g i (a.y k)‖^2 ≤ a.work f i k := by
  unfold work
  linarith only [a.cost_step hL H i k]

lemma work_pos (hL : 0 < p.L) (H : a.Geometry f u) (i : Fin 2) (k : ℕ) :
    0 ≤ a.work f i k := le_trans (by positivity) (a.work_controls hL H i k)

lemma variation_step (hL : 0 < p.L) (H : a.Geometry f u) (i : Fin 2) (k : ℕ) :
    a.variation i (k+1) ≤ 16 * (a.work f i k + a.work f i (k+1)) := by
  let x := a.g i (a.mom (k+1)).x
  let w := a.v i (k+2)
  let v := a.v i (k+1)
  let g := a.g i (a.y (k+1))
  let r := a.g i (a.y k)
  let j := (k : ℝ)+1
  have ha : j^2 * (‖v-r‖^2 + ‖x-r‖^2) ≤ a.work f i k := by
    have h := a.work_controls hL H i k
    dsimp [v,x,r,j]
    linarith only [h,show 0 ≤ (k : ℝ)^2 * ‖a.g i (a.y k) - a.g i (a.mom k).x‖^2 by positivity]
  have hb : j^2 * (‖w-g‖^2 + ‖g-x‖^2) ≤ a.work f i (k+1) := by
    have h := a.work_controls hL H i (k+1)
    rw [Nat.cast_succ] at h
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ j) (le_add_of_nonneg_right zero_le_one) 2)
      (sq_nonneg ‖w-g‖)
    dsimp [w,g,x,j] at hh ⊢
    linarith only [h,hh,show 0 ≤ ((k : ℝ)+1+1)^2 *
      ‖a.g i (a.mom (k+1+1)).x - a.g i (a.y (k+1))‖^2 by positivity]
  have hc : ‖w-v‖^2 ≤ 4 * (‖w-g‖^2 + ‖g-x‖^2 + ‖x-r‖^2 + ‖v-r‖^2) := by
    have h₁ := square_add (w-g) (g-x)
    have h₂ := square_sub (x-r) (v-r)
    have h₃ := square_add (w-x) (x-v)
    rw [sub_add_sub_cancel] at h₁ h₃
    rw [sub_sub_sub_cancel_right] at h₂
    linarith
  have hd : (j+1)^2 ≤ 4*j^2 := by unfold j; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [variation, ite_eq_right (Nat.succ_ne_zero _), Nat.cast_succ]
  change (j+1)^2 * ‖w-v‖^2 ≤ _
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hc (sq_nonneg j),
    mul_le_mul_of_nonneg_right hd (sq_nonneg ‖w-v‖)]

lemma summary (h : a.Calibrated) (H : a.Geometry f u) :
    p.L * (a.c.N : ℝ)^2 * (f (a.mom a.c.N).x - f u) ≤ 20 * (p.L*p.R)^2 ∧
    ∀ i, ∑ k ∈ Finset.range a.c.N, a.variation i k ≤ 2592 * (p.L*p.R)^2 := by
  have hL := h.valid.1
  obtain ⟨hx,hc⟩ := rate hL H.convex H.grad H.lip u H.best H.radius
    a.mom a.E a.c.N rfl a.E_zero (a.evolution h.hm) (a.combined h)
  refine ⟨hx, ?_⟩
  intro i
  have hw : ∑ k ∈ Finset.range a.c.N, a.work f i k ≤ 81 * (p.L*p.R)^2 := by
    simp only [work, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [hc,a.err_cost h i]
  have ha (n : ℕ) :
      ∑ k ∈ Finset.range (n+1), a.variation i k + 16 * a.work f i n ≤
        32 * ∑ k ∈ Finset.range (n+1), a.work f i k := by
    induction n with
    | zero =>
      simp [variation]
      linarith only [a.work_pos hL H i 0]
    | succ n ih =>
      simp only [Finset.sum_range_succ _ (n+1)]
      linarith only [ih,a.variation_step hL H i n]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h.hn.ne'
  rw [hn] at hw ⊢
  linarith only [hw,ha n,a.work_pos hL H i n]

end Trial

end

end LongTails.Proofs.TimedFeedback

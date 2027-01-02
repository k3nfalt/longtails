import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

noncomputable section

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SignedRelay

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def variation (h : List ℝ) : ℝ := (h.map fun t => |t|).sum

def debt (h : List ℝ) : ℝ := (h.map fun t => max (-t) 0).sum

def cost (α : ℝ) (h : List ℝ) : ℝ := (h.map fun t => |t| ^ α).sum

def forward (h : List ℝ) : List ℝ := h.map fun t => max t 0

def evalSteps (g : E → E) (x : E) : List ℝ → E
  | [] => x
  | t :: ts => evalSteps g (x - t • g x) ts

lemma eval_append (g : E → E) (x : E) (l r : List ℝ) :
    evalSteps g x (l ++ r) = evalSteps g (evalSteps g x l) r := by
  induction l generalizing x with
  | nil => rfl
  | cons t ts ih => exact ih _

lemma variation_nonneg (h : List ℝ) : 0 ≤ variation h :=
  List.sum_nonneg fun a ha => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    exact abs_nonneg _

lemma debt_nonneg (h : List ℝ) : 0 ≤ debt h :=
  List.sum_nonneg fun a ha => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    exact le_max_right _ _

lemma cost_nonneg {α : ℝ} (h : List ℝ) : 0 ≤ cost α h :=
  List.sum_nonneg fun a ha => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    exact Real.rpow_nonneg (abs_nonneg _) _

lemma perturb_step {M L : ℝ} (hLt : 0 ≤ L) (hg : E → E) (hb : ∀ x, ‖hg x‖ ≤ M)
    (hl : ∀ x y, ‖hg x - hg y‖ ≤ L * ‖x - y‖) (x y : E) (t : ℝ) :
    ‖(x - t • hg x) - (y - (max t 0) • hg y)‖ ≤
      Real.exp (L * |t|) * (‖x - y‖ + M * max (-t) 0) := by
  have hm := (norm_nonneg _).trans (hb y)
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, max_eq_right (by linarith : -t ≤ 0), mul_zero, add_zero,
      show (x - t • hg x) - (y - t • hg y) = (x - y) - t • (hg x - hg y) by
        rw [smul_sub]; abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have a := mul_le_mul_of_nonneg_left (hl x y) (abs_nonneg t)
    have b := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (L * |t|)) (norm_nonneg (x - y))
    linarith
  rw [max_eq_right ht, max_eq_left (by linarith : 0 ≤ -t), zero_smul, sub_zero,
    show x - t • hg x - y = x - y - t • hg x by abel]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos ht]
  have e := Real.one_le_exp_iff.mpr (mul_nonneg hLt (by linarith : 0 ≤ -t))
  have a := mul_le_mul_of_nonneg_left (hb x) (by linarith : 0 ≤ -t)
  have b := mul_le_mul_of_nonneg_right e (add_nonneg (norm_nonneg (x-y))
    (mul_nonneg hm (by linarith : 0 ≤ -t)))
  linarith

lemma perturb {M L : ℝ} (hL : 0 ≤ L) (g : E → E) (hb : ∀ x, ‖g x‖ ≤ M)
    (hl : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (x y : E) (h : List ℝ) :
    ‖evalSteps g x h - evalSteps g y (forward h)‖ ≤
      Real.exp (L * variation h) * (‖x - y‖ + M * debt h) := by
  have hm := (norm_nonneg _).trans (hb y)
  induction h generalizing x y with
  | nil => simp [evalSteps, forward, debt, variation]
  | cons t ts ih =>
    rw [show forward (t :: ts) = max t 0 :: forward ts from rfl, evalSteps, evalSteps,
      show variation (t :: ts) = |t| + variation ts by simp [variation],
      show debt (t :: ts) = max (-t) 0 + debt ts by simp [debt], mul_add L, Real.exp_add]
    refine (ih _ _).trans ?_
    rw [mul_comm (Real.exp (L * |t|)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have a := perturb_step hL g hb hl x y t
    have b := mul_le_mul_of_nonneg_right
      (Real.one_le_exp_iff.mpr (mul_nonneg hL (abs_nonneg t))) (mul_nonneg hm (debt_nonneg ts))
    linarith

lemma signed_credit {M L α ξ : ℝ} (hL : 0 ≤ L) (hα : 0 ≤ α) (V : E → ℝ) (g : E → E)
    (hb : ∀ x, ‖g x‖ ≤ M) (hl : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hc : ∀ x y, V x + ⟪g x, y-x⟫ ≤ V y)
    (credit : ∀ h : List ℝ, (∀ t ∈ h, 0 ≤ t) → (h.map fun t => t ^ α).sum ≤ 1 →
      h.sum - ξ ≤ V (evalSteps g 0 h))
    (h : List ℝ) (hv : variation h ≤ 1) (hk : cost α h ≤ 1) :
    h.sum - ξ - M ^ 2 * Real.exp L * debt h ≤ V (evalSteps g 0 h) := by
  have hm := (norm_nonneg _).trans (hb 0)
  have hu : ∀ t ∈ forward h, 0 ≤ t := by
    intro t ht
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact le_max_right _ _
  have hs : h.sum ≤ (forward h).sum := by
    clear hu hk hv
    induction h with
    | nil => exact le_rfl
    | cons t ts ih => exact add_le_add (le_max_left t 0) ih
  have hp : ((forward h).map fun t => t ^ α).sum ≤ cost α h := by
    clear hu hk hv hs
    induction h with
    | nil => exact le_rfl
    | cons t ts ih =>
      exact add_le_add (Real.rpow_le_rpow (le_max_right _ _)
        (max_le (le_abs_self t) (abs_nonneg _)) hα) ih
  let x := evalSteps g 0 (forward h)
  let y := evalSteps g 0 h
  have hn : ‖x - y‖ ≤ Real.exp L * (M * debt h) := by
    rw [norm_sub_rev]
    refine (perturb hL g hb hl 0 0 h).trans ?_
    rw [sub_self, norm_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right hL hv)) (mul_nonneg hm (debt_nonneg h))
  have hi := (real_inner_le_norm (g x) (x - y)).trans
    (mul_le_mul (hb x) hn (norm_nonneg _) hm)
  rw [← neg_sub y x, inner_neg_right] at hi
  have hg : (forward h).sum - ξ ≤ V x := credit _ hu (hp.trans hk)
  change _ ≤ V y
  linarith [hc x y]

end LongTails.Proofs.SignedRelay

import LongTails.Proofs.PowerMarginPrefix

open Finset

namespace LongTails.Proofs.PowerMarginPrefix.Trial

variable {n : ℕ} (T U : Trial n)

lemma split_sum (i : Fin n) (f : Tape n → ℝ) (hf : Past i f) :
    ∑ t, 2*T.p i t (t i)*f t = ∑ t, f t := by
  let a (t : Tape n) := 2*T.p i t (t i)*f t
  have h : ∑ t, a (toggle i t) = ∑ t, a t := Equiv.sum_comp (swap i) a
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  change ∑ t, a t + ∑ t, a t = _
  conv_lhs => rhs; rw [← h]
  rw [←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  unfold a
  rw [←hf _ _ (stable i t),← T.known _ _ _ (stable i t),
    show toggle i t i = !(t i) by simp [toggle]]
  cases t i <;> simp <;> nlinarith only [congrArg (· * f t) (T.sum i t)]

lemma variation {r : ℝ} (h : ∀ i t o, |T.p i t o-U.p i t o| ≤ r) {k : ℕ} (hk : k ≤ n) :
    ∑ t, |T.mass k t - U.mass k t| ≤ 2*r*k := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    let f (t : Tape n) := |T.mass k t-U.mass k t|
    have hf : Past i f := by
      intro t u he
      unfold f
      rw [T.seen k _ _ he,U.seen k _ _ he]
    calc
      _ ≤ ∑ t, (2*T.p i t (t i)*f t + 2*r*U.mass k t) := by
        apply sum_le_sum
        intro t _
        rw [T.tick i,U.tick i]
        rw [show 2*T.p i t (t i)*T.mass i t - 2*U.p i t (t i)*U.mass i t =
          2*T.p i t (t i)*(T.mass k t-U.mass k t)+2*(T.p i t (t i)-U.p i t (t i))*U.mass k t
          by unfold i; dsimp; ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) (T.nonneg i t (t i))),
          abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (U.pos k t)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h i t (t i)) (by norm_num)) (U.pos k t))
      _ ≤ _ := by
        rw [sum_add_distrib,T.split_sum i f hf,←mul_sum,U.total _ (by omega),Nat.cast_succ]
        unfold f
        linarith only [ih (by omega)]

lemma value {r c b : ℝ} {f g : Tape n → ℝ} (h : ∀ i t o, |T.p i t o-U.p i t o| ≤ r)
    (hf : ∀ t, |f t| ≤ b) (hg : ∀ t, |f t - g t| ≤ c) (hb : 0 ≤ b) :
    (∑ t, T.mass n t*f t) ≤ (∑ t, U.mass n t*g t) + (2*r*n*b+c) := by
  rw [←sub_le_iff_le_add',←sum_sub_distrib]
  calc
    _ ≤ ∑ t, (|T.mass n t-U.mass n t| * b+U.mass n t*c) := by
      apply sum_le_sum
      intro t _
      rw [show T.mass n t*f t-U.mass n t*g t =
        (T.mass n t-U.mass n t)*f t + U.mass n t*(f t-g t) by ring]
      exact add_le_add ((le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf t) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg t)) (U.pos _ _))
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_mul,←sum_mul,U.total _ le_rfl,one_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (T.variation U h le_rfl) hb) _

end LongTails.Proofs.PowerMarginPrefix.Trial

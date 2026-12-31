import LongTails.Proofs.PowerMarginDrops

open Finset Real
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginFrame

open PowerMarginDrops

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : ℕ → Submodule ℝ E} {n l : ℕ}

def Safe (P : ℕ → Submodule ℝ E) (w : Fin n → E) : Prop :=
  (∀ i : Fin n, proj P i (w i) = w i) ∧
  (∀ i, ‖w i‖ ≤ 1) ∧
  ∀ k ≤ n, ∀ x : E, proj P k x = x →
    (∑ i : Fin n, if i.val < k then ⟪w i,x⟫^2 else 0) ≤ ‖x‖^2

variable {w : Fin n → E}

lemma on_axis (hw : Safe P w) (i : Fin n) (x : E) :
    ⟪w i, x⟫^2 ≤ ‖x‖^2 := by
  have ha := (abs_real_inner_le_norm (w i) x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hw.2.1 i))
  exact (sq_le_sq.mpr (ha.trans (le_abs_self _)))

lemma smooth (a b r : ℝ) :
    r*(a+b)^2 ≤ (r+1)*a^2 + (r+1)*r*b^2 := by
  nlinarith only [sq_nonneg (a-r*b)]

lemma cut (h : Antitone P) (k : ℕ) (x : E) :
    ‖x-proj P k x‖^2 + ‖proj P k x‖^2 = ‖x‖^2 := by
  have he := symm P k x (proj P k x)
  rw [real_inner_self_eq_norm_sq,nested h le_rfl] at he
  rw [norm_sub_sq_real,← he]
  ring

lemma interval (h : Antitone P) (hw : Safe P w) (l : ℕ)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) (hl : b ≤ a + 2^l)
    (x : E) (hx : proj P a x = x) :
    (∑ i : Fin n, if a ≤ i.val ∧ i.val < b then ⟪w i,x⟫^2 else 0) ≤
      ((l:ℝ)+1)^2*‖x‖^2 := by
  induction l generalizing a b x with
  | zero =>
    rw [Nat.cast_zero,zero_add,one_pow,one_mul]
    by_cases he : a < b
    · let j : Fin n := ⟨a,he.trans_le hb⟩
      rw [sum_eq_single j]
      · split
        · exact on_axis hw j x
        positivity
      · intro i _ hi
        apply ite_eq_right
        intro hh
        apply hi; ext; simp only [pow_zero] at hl; change i.val = a; omega
      simp
    rw [sum_eq_zero (fun i _ => ite_eq_right (by omega))]
    positivity
  | succ l ih =>
    let k := min b (a + 2^l)
    have ha : a ≤ k := le_min hab (by omega)
    have hk : k ≤ b := min_le_left _ _
    have hl' : b ≤ k + 2^l := by unfold k; rw [pow_succ] at hl; omega
    let y := x - proj P k x
    let z := proj P k x
    let r := (l:ℝ)+1
    have hr : 0 < r := by unfold r; positivity
    have hy : proj P a y = y := by unfold y; rw [map_sub,hx,earlier h ha]
    have hz : proj P k z = z := nested h le_rfl _
    have h₁ := ih a k ha (hk.trans hb) (min_le_right _ _) y hy
    have h₂ := ih k b hk hb hl' z hz
    have h₃ := hw.2.2 k (hk.trans hb) z hz
    have ht := add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
      (by positivity : 0 ≤ r+1)) (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (r+1)*r))
    rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib] at ht
    apply le_of_mul_le_mul_left _ hr
    rw [mul_sum]
    refine le_trans ?_ (ht.trans ?_)
    · apply sum_le_sum
      intro i _
      by_cases hi : a ≤ i.val ∧ i.val < b
      · rw [ite_eq_left hi]
        rcases lt_or_ge i.val k with hi'|hi'
        · rw [ite_eq_left ⟨hi.1,hi'⟩,ite_eq_right (fun hc => not_le.mpr hi' hc.1),
            ite_eq_left hi',add_zero]
          have he : ⟪w i,x⟫ = ⟪w i,y⟫+⟪w i,z⟫ := by
            rw [← inner_add_right,show y+z=x by unfold y z; abel]
          rw [he]; exact smooth _ _ _
        rw [ite_eq_right (fun hc => not_lt.mpr hi' hc.2),ite_eq_left ⟨hi',hi.2⟩,
          ite_eq_right (not_lt.mpr hi'),zero_add,mul_zero,add_zero]
        have he : ⟪w i,x⟫ = ⟪w i,z⟫ := by
          rw [show z = proj P k x from rfl,← PowerMarginDrops.symm,← hw.1 i,earlier h hi']
        rw [he]
        gcongr
        linarith
      rw [ite_eq_right hi,mul_zero]
      split_ifs <;> positivity
    · have hc : ‖y‖^2 + ‖z‖^2 = ‖x‖^2 := cut h k x
      rw [← mul_add,hc,Nat.cast_succ]
      change (r+1)*(r^2*‖x‖^2) + _ ≤ r*((r+1)^2*‖x‖^2)
      have hzx : ‖z‖^2 ≤ ‖x‖^2 := by linarith only [hc,sq_nonneg ‖y‖]
      nlinarith only [mul_le_mul_of_nonneg_left hzx (by positivity : 0 ≤ (r+1)*r)]

lemma global (h : Antitone P) (hw : Safe P w) (hl : n ≤ 2^l) (x : E) :
    ∑ i, ⟪w i,x⟫^2 ≤ ((l:ℝ)+1)^2*‖x‖^2 := by
  have he := interval h hw l 0 n (by omega) le_rfl (by omega)
    (proj P 0 x) (nested h le_rfl x)
  have hx (i : Fin n) : ⟪w i,proj P 0 x⟫ = ⟪w i,x⟫ := by
    rw [← PowerMarginDrops.symm,← hw.1 i,earlier h (Nat.zero_le _)]
  simp only [hx,Nat.zero_le,Fin.isLt,and_self,ite_true] at he
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) (small _ _ _) 2) (sq_nonneg _))

end LongTails.Proofs.PowerMarginFrame

import LongTails.Proofs.PowerMarginPayout

namespace LongTails.Proofs.PowerMarginPrivate

open Finset Real PowerMarginPrediction PowerMarginRectangle DuelingBinaryTesting
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open scoped RealInnerProductSpace

lemma change {p q x y : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (1/4:ℝ) (3/4)) :
    exp (mix p x y) ≤ (1+8*(p-q)^2)*mix q (exp x) (exp y) := by
  have he := convexOn_exp.2 (Set.mem_univ (x/2)) (Set.mem_univ (y/2))
    hp.1 (sub_nonneg.mpr hp.2) (by ring : p+(1-p)=1)
  simp only [smul_eq_mul,show p*(x/2)+(1-p)*(y/2) = mix p x y /2 by unfold mix; ring] at he
  have hh := (pow_le_pow_left₀ (exp_pos _).le he 2).trans (comparison_cost hq)
  simpa only [sq,← exp_add,add_halves] using hh

variable {Θ M J : Type} [Fintype Θ] [Fintype J]

def Fund (V : Θ → M → ℝ) (B : ℝ) (f : Θ → ℝ) : Prop :=
  ∀ m, (∑ θ, exp (f θ - V θ m)) ≤ B

lemma lift_step {V : Θ → M → ℝ} {B : ℝ} {f g : Θ → ℝ}
    (hf : Fund V B f) (hg : Fund V B g)
    {p c : Θ → ℝ} (hp : ∀ θ, p θ ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ θ, 0 ≤ c θ) {w : ℝ} (hw : 0 ≤ w)
    (branches : ∀ m, ∃ q : ℝ, q ∈ Set.Icc (1/4:ℝ) (3/4) ∧
      ∃ u : J → M, ∀ θ, 8*(p θ-q)^2 ≤ c θ ∨
        ∃ j, 8*(p θ-q)^2 ≤ w*exp (V θ m - V θ (u j))) :
    Fund V B (fun θ => mix (p θ) (f θ) (g θ) - c θ - Fintype.card J*w) := by
  intro m
  obtain ⟨q,hq,u,hu⟩ := branches m
  let R := fun θ z => mix q (exp (f θ - V θ z)) (exp (g θ - V θ z))
  have hq₀ : 0 ≤ q := by linarith [hq.1]
  have hq₁ : 0 ≤ 1-q := by linarith [hq.2]
  have hR θ z : 0 ≤ R θ z :=
    add_nonneg (mul_nonneg hq₀ (exp_pos _).le) (mul_nonneg hq₁ (exp_pos _).le)
  have hb (z) : ∑ θ, R θ z ≤ B := by
    simp only [R,mix,sum_add_distrib,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hf z) hq₀,mul_le_mul_of_nonneg_left (hg z) hq₁]
  let W := (Fintype.card J:ℝ)*w
  have h (θ) : exp (mix (p θ) (f θ) (g θ) - c θ - W - V θ m) * exp W ≤
      R θ m + w * ∑ j, R θ (u j) := by
    rw [← exp_add,show mix (p θ) (f θ) (g θ) - c θ - W - V θ m + W =
      mix (p θ) (f θ-V θ m) (g θ-V θ m) - c θ by unfold mix; ring,exp_sub,
      div_le_iff₀ (exp_pos _)]
    refine (change (hp θ) hq).trans ?_
    change (1+8*(p θ-q)^2)*R θ m ≤ _
    have hh : 0 ≤ w * ∑ j, R θ (u j) := mul_nonneg hw (sum_nonneg fun _ _ => hR _ _)
    rcases hu θ with ht | ⟨j,ht⟩
    · rw [mul_comm _ (exp (c θ))]
      exact mul_le_mul (by linarith only [ht,add_one_le_exp (c θ)])
        (le_add_of_nonneg_right hh) (hR _ _) (exp_pos _).le
    apply le_trans _ (le_mul_of_one_le_right (add_nonneg (hR θ m) hh)
      (one_le_exp_iff.mpr (hc θ)))
    rw [add_mul,one_mul]
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_right ht (hR θ m)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hw
    apply le_trans _ (single_le_sum (f:=fun i => R θ (u i)) (fun _ _ => hR _ _) (mem_univ j))
    simp only [R,mix,mul_add,mul_left_comm (exp _),← exp_add,
      show ∀ x : ℝ, V θ m - V θ (u j) + (x - V θ m) = x - V θ (u j) by intro; ring]
    exact le_rfl
  apply le_of_mul_le_mul_right _ (exp_pos W)
  rw [sum_mul]
  apply (sum_le_sum fun θ _ => h θ).trans
  rw [sum_add_distrib,← mul_sum,sum_comm (f:=fun θ j => R θ (u j))]
  have h₁ := sum_le_sum (s:=univ) fun j _ => hb (u j)
  rw [sum_const,card_univ,nsmul_eq_mul] at h₁
  have hB := (sum_nonneg (s:=univ) fun θ _ => hR θ m).trans (hb m)
  linarith only [hb m,mul_le_mul_of_nonneg_left h₁ hw,
    mul_le_mul_of_nonneg_left (add_one_le_exp W) hB,show W*B=Fintype.card J*w*B from rfl]


lemma extract {V : Θ → M → ℝ} {f : Θ → ℝ} (hf : Fund V (Fintype.card Θ) f)
    {m : M} {b : ℝ} (hv : ∀ θ, V θ m ≤ b) :
    ∑ θ, f θ ≤ Fintype.card Θ*b := by
  have he := sum_le_sum (s:=univ) fun θ _ =>
    (show f θ - b + 1 ≤ exp (f θ - V θ m) from
      (add_one_le_exp _).trans (exp_le_exp.mpr (sub_le_sub_left (hv θ) _)))
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at he
  linarith only [he,hf m]

end LongTails.Proofs.PowerMarginPrivate

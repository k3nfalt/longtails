import LongTails.Proofs.PowerMarginProfile

open Real Set
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBowl

open PowerMarginProfile HsProfile

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Limits (P : Curve) (t a b c : ℝ) : Prop where
  small : |P.f t| ≤ a
  slope : |P.g t| ≤ b
  curve : |P.h t| ≤ c

variable {P Q : Curve} {t a b c a' b' c' : ℝ}

lemma combined (hp : Limits P t a b c) (hq : Limits Q t a' b' c') :
    Limits (plus P Q) t (a+a') (b+b') (c+c') :=
  ⟨(abs_add_le _ _).trans (add_le_add hp.small hq.small),
    (abs_add_le _ _).trans (add_le_add hp.slope hq.slope),
    (abs_add_le _ _).trans (add_le_add hp.curve hq.curve)⟩

lemma product (hp : Limits P t a b c) (hq : Limits Q t a' b' c') :
    Limits (times P Q) t (a*a') (b*a'+a*b') (c*a'+2*b*b'+a*c') := by
  have hm {x y v w : ℝ} (hx : |x| ≤ v) (hy : |y| ≤ w) : |x*y| ≤ v*w := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  refine ⟨hm hp.small hq.small,
    (abs_add_le _ _).trans (add_le_add (hm hp.slope hq.small) (hm hp.small hq.slope)),?_⟩
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hm hp.curve hq.small)
      (hm (hm (by norm_num : |(2:ℝ)| ≤ 2) hp.slope) hq.slope))) (hm hp.small hq.curve))

lemma relax (hp : Limits P t a b c) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    Limits P t a' b' c' :=
  ⟨hp.small.trans ha,hp.slope.trans hb,hp.curve.trans hc⟩

lemma fade (x v : E) (t : ℝ) : Limits (cap x v) t 1 (24*‖v‖) (512*‖v‖^2) := by
  by_cases hz : ‖ray x v t‖ ≤ 1/2
  · let u := cut (1-4*‖ray x v t‖^2)
    have hu : u ≤ 1 := max_le (by nlinarith) zero_le_one
    have hu' : 0 ≤ u := cut_nonneg _
    have ha : |⟪ray x v t,v⟫| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
    have hb : |-4 * (2*⟪ray x v t,v⟫)| ≤ 8*‖v‖ := by
      rw [abs_mul,abs_mul]; norm_num; linarith
    have hc : |3*u^2| ≤ 3 := by
      rw [abs_of_nonneg (by positivity)]
      linarith [pow_le_one₀ hu' hu (n:=2)]
    refine ⟨?_,?_,?_⟩
    · change |u^3| ≤ 1
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ hu' hu
    · change |3*u^2 * (-4 * (2*⟪ray x v t,v⟫))| ≤ _
      rw [abs_mul]
      exact (mul_le_mul hc hb (abs_nonneg _) (by norm_num)).trans (by exact le_of_eq (by ring))
    change |6*u*(-4*(2*⟪ray x v t,v⟫))^2+3*u^2*(-4*(2*‖v‖^2))| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul (3*u^2),abs_pow]
    have he := mul_le_mul (show |6*u| ≤ 6 by rw [abs_of_nonneg (by positivity)]; linarith)
      (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg _) (by norm_num)
    have hi := mul_le_mul_of_nonneg_right hc (abs_nonneg (-4*(2*‖v‖^2)))
    rw [abs_of_nonpos (by nlinarith : -4*(2*‖v‖^2) ≤ 0)] at hi ⊢
    linarith only [he,hi,sq_nonneg ‖v‖]
  have he : 1-4*‖ray x v t‖^2 ≤ 0 := by nlinarith
  constructor <;> simp [cap,cube,radius,cut_of_nonpos he]

lemma vanish (x v : E) (t : ℝ) (h : 1/2 ≤ ‖ray x v t‖) :
    (cap x v).f t = 0 ∧ (cap x v).g t = 0 ∧ (cap x v).h t = 0 := by
  have he : 1-4*‖ray x v t‖^2 ≤ 0 := by nlinarith
  simp [cap,cube,radius,cut_of_nonpos he]

lemma walls (x v : E) (t : ℝ) :
    |(bowl x v).g t| ≤ ‖v‖ ∧ 0 ≤ (bowl x v).h t ∧
      (‖ray x v t‖ ≤ 1/2 → ‖v‖^2/8 ≤ (bowl x v).h t) := by
  let a := ‖ray x v t‖
  have hp : 0 < √(1+a^2) := by positivity
  have ht := sq_sqrt (show 0 ≤ 1+a^2 by positivity)
  have he := abs_real_inner_le_norm (ray x v t) v
  have hu := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hu
  change ⟪ray x v t,v⟫^2 ≤ (a*‖v‖)^2 at hu
  have hc : ‖v‖^2 ≤ ‖v‖^2*(1+a^2)-⟪ray x v t,v⟫^2 := by linarith
  simp only [bowl]
  refine ⟨?_,div_nonneg ((sq_nonneg _).trans hc) (by positivity),?_⟩
  · rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm ‖v‖]
    exact he.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
  intro hz
  have hr : √(1+a^2) ≤ 2 := by
    change a ≤ 1/2 at hz
    nlinarith [show 0 ≤ a from norm_nonneg _]
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hr 3)
    (by positivity)) (by linarith only [hc])

end LongTails.Proofs.PowerMarginBowl

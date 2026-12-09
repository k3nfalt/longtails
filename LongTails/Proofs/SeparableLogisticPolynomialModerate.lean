import LongTails.Proofs.SeparableLogisticModerateScale

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticModerateHorizon
open LongTails.Proofs.SeparableLogisticModerateScale

namespace LongTails.Proofs.SeparableLogisticPolynomialModerate

lemma room {B : ℝ} (hB : 0 < B) (T : ℕ) (hlarge : 16*(6+Real.log ((T:ℝ)+1)) ≤ 9*B) :
    T*(B*9*Real.exp (-(B*9/8))) ≤ 1 ∧ Real.log (1+T*(Real.exp 6-1)) ≤ B*9/8 := by
  let U := (T:ℝ)+1
  have hU : 0 < U := by dsimp only [U]; positivity
  have hU' : 1 ≤ U := by dsimp only [U]; linarith [(Nat.cast_nonneg T : 0 ≤ (T:ℝ))]
  have he : Real.exp (-(6+Real.log U)) = (Real.exp 6)⁻¹/U := by
    rw [Real.exp_neg,Real.exp_add,Real.exp_log hU]; field_simp
  have h16 : 16 ≤ Real.exp 6 := by
    rw [show (6:ℝ)=3+3 by norm_num,Real.exp_add]; nlinarith [Real.add_one_le_exp (3:ℝ)]
  have htail := tail (B*9)
  have hex := Real.exp_le_exp.mpr (show -(B*9/16) ≤ -(6+Real.log U) by dsimp only [U]; linarith)
  rw [he] at hex
  have hh : 16*((Real.exp 6)⁻¹/U) ≤ 1/U := by
    rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hU.le
    rw [← div_eq_mul_inv,div_le_one (Real.exp_pos _)]; exact h16
  constructor
  · calc
      _ ≤ T*(1/U) := mul_le_mul_of_nonneg_left (htail.trans ((mul_le_mul_of_nonneg_left hex (by norm_num)).trans hh)) (Nat.cast_nonneg T)
      _ ≤ 1 := by rw [mul_one_div,div_le_one hU]; dsimp only [U]; linarith
  · have hs : 1+T*(Real.exp 6-1) ≤ U*Real.exp 6 := by dsimp only [U]; nlinarith [Real.add_one_le_exp (6:ℝ)]
    have hp : 0 < 1+T*(Real.exp 6-1) := by
      have h := Real.add_one_le_exp (6:ℝ)
      nlinarith [mul_nonneg (Nat.cast_nonneg T : 0 ≤ (T:ℝ)) (by linarith : 0 ≤ Real.exp 6-1)]
    have hh := Real.log_le_log hp hs
    rw [Real.log_mul hU.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
    dsimp only [U] at hh hU'; linarith [Real.log_nonneg hU']

lemma polynomial {p : Params} (hn : (p.n : ℕ)=10) {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1/512)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hB : 0 < B) (hcap : B*g^11 ≤ 1)
    (hε : 0 < p.ε) (hε' : p.ε ≤ g^17/65536) (he : p.ε < Real.log 2) (T : ℕ) (hT : (T:ℝ)*g^8 ≤ 1) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let b := Real.sqrt (1-g^2)
  have hsq := pow_le_pow_left₀ hg.le hg' 2
  have hbr : b^2=1-g^2 := Real.sq_sqrt (by nlinarith)
  have hb : 1/2 ≤ b := by nlinarith [show 0 ≤ b from Real.sqrt_nonneg _]
  have hn' : (p.n : ℝ)=10 := by exact_mod_cast hn
  have hg₁ : g ≤ 1 := by linarith
  have hlo (r : ℕ) : g^r ≤ 1 := pow_le_one₀ hg.le hg₁
  have hC : Real.exp 6 ≤ 729 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 6
    have h₁ := Real.exp_nat_mul (1:ℝ) 6
    norm_num at h h₁; linarith
  have ht0 := Nat.cast_nonneg T (α := ℝ)
  have hscale : p.ε*(T:ℝ) ≤ g^9/65536 := by
    have cap := mul_le_mul_of_nonneg_right hε' ht0
    have het := mul_le_mul_of_nonneg_right hT (pow_nonneg hg.le 9)
    nlinarith only [cap,het]
  by_cases hx : B*g^2 ≤ 1
  · apply small (k := 9) (by decide) (by omega) hg (by linarith : 0<b) (by linarith) (by linarith) hR hγ hB hε he T
    rw [hn']
    have hex := (Real.exp_le_exp.mpr (by linarith : 2*B*g^2 ≤ 6)).trans hC
    have hh := mul_le_mul_of_nonneg_left hex (mul_nonneg hε.le ht0)
    nlinarith only [hscale,hlo 9,hlo 17,hε',hh]
  · have hx' := le_of_not_ge hx
    have hlog : Real.log ((T:ℝ)+1) ≤ 1+8/g := by
      have hu : (T:ℝ)+1 ≤ 2/g^8 := (le_div_iff₀ (pow_pos hg 8)).mpr (by nlinarith only [hT,hlo 8])
      have hl := Real.log_le_log (by positivity) hu
      rw [Real.log_div (by norm_num) (pow_ne_zero _ hg.ne'),Real.log_pow] at hl
      have hlg := Real.log_le_sub_one_of_pos (inv_pos.mpr hg)
      rw [Real.log_inv] at hlg
      push_cast at hl
      rw [div_eq_mul_inv]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hL : 16*(6+Real.log ((T:ℝ)+1)) ≤ 9*B := by
      apply (le_of_mul_le_mul_right _ (sq_pos_of_pos hg))
      have hh := mul_le_mul_of_nonneg_right hlog (sq_nonneg g)
      have heq : (8/g)*g^2=8*g := by field_simp
      nlinarith only [hh,heq,hx',hg',hsq]
    obtain ⟨h₁,h₂⟩ := room hB T hL
    apply tuned (k := 9) (by decide) (by omega) hg (by linarith) hb (by linarith) hR hγ hB hx' hε he T
    · simpa only [Nat.cast_ofNat] using h₁
    · simpa only [Nat.cast_ofNat] using h₂
    · rw [hn']
      have h₃ := mul_le_mul_of_nonneg_right hscale (mul_nonneg hB.le (sq_nonneg g))
      have h₄ := mul_le_mul_of_nonneg_right hε' (mul_nonneg hB.le (sq_nonneg g))
      have h₅ := mul_le_mul_of_nonneg_right hcap (pow_nonneg hg.le 8)
      have hh := mul_le_mul_of_nonneg_left hC (mul_nonneg (mul_nonneg hε.le ht0) (mul_nonneg hB.le (sq_nonneg g)))
      nlinarith only [h₃,h₄,h₅,hcap,hlo 8,hlo 17,hε',hh,mul_nonneg (mul_nonneg hε.le ht0) (mul_nonneg hB.le (sq_nonneg g))]

end LongTails.Proofs.SeparableLogisticPolynomialModerate

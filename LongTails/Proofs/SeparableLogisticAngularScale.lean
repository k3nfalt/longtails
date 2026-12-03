import LongTails.Proofs.SeparableLogisticCriticalHorizon

namespace LongTails.Proofs.SeparableLogisticAngularScale

lemma parameters {ε β : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hb : 0 < β) (hb' : β ≤ 1) :
    let D := max 1 (β*Real.log (2/ε))
    let h := 2^14*D/β
    let T := ⌈2^24*β*D/ε⌉₊
    let a := ε^3/2^50
    0 < h ∧ Real.log (2/ε) ≤ h/100 ∧ 0 ≤ a ∧ Real.exp (-(h/128)) ≤ a ∧
      100*(1+h*β)*a ≤ ε ∧ 64*(1+h*β)^2 ≤ T*h*ε ∧ (T+1 : ℝ)*a ≤ 1/1000 := by
  let L := Real.log (2/ε)
  let D := max 1 (β*L)
  let h := 2^14*D/β
  let T := ⌈2^24*β*D/ε⌉₊
  let a := ε^3/2^50
  have hd : 1 ≤ D := le_max_left _ _
  have hd' : 0 < D := by linarith only [hd]
  have hh : 0 < h := by dsimp only [h]; positivity
  have hs : h*β=2^14*D := by dsimp only [h]; field_simp
  have hL : 2^14*L ≤ h := by
    apply (mul_le_mul_iff_left₀ hb).mp
    nlinarith only [le_max_right (1:ℝ) (β*L),hs]
  have hε₂ : ε^2 ≤ 1 := (pow_le_pow_left₀ he.le he' 2).trans_eq (by norm_num)
  have hε₃ : ε^3 ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_right hε₂ he.le]
  have hdε : D*ε ≤ 2 := by
    have hl := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<2) he)
    have hle : L ≤ 2/ε := by linarith only [hl]
    have hlp : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith only [he']))
    dsimp only [D]; rw [max_mul_of_nonneg _ _ he.le,max_le_iff,one_mul]
    constructor
    · linarith only [he']
    · nlinarith only [(le_div_iff₀ he).mp hle,mul_le_mul_of_nonneg_right hb' (mul_nonneg hlp he.le)]
  have hDa : D*ε^3 ≤ 2*ε := by
    have hh' := mul_le_mul_of_nonneg_right hdε (sq_nonneg ε)
    nlinarith only [hh',mul_le_mul_of_nonneg_right he' he.le]
  have hlea : Real.exp (-(h/128)) ≤ a := by
    have ha : -(h/128) ≤ -(128*L) := by linarith only [hL]
    apply (Real.exp_le_exp.mpr ha).trans
    rw [neg_mul_eq_mul_neg,show (128:ℝ)=(128:ℕ) by norm_num,Real.exp_nat_mul,
      Real.exp_neg (Real.log _),Real.exp_log (by positivity),inv_div]
    dsimp only [a]; rw [div_pow]
    have hp := pow_le_pow_of_le_one he.le he' (show 3 ≤ 128 by decide)
    have hh' : 0 ≤ ε^3 := by positivity
    exact (div_le_div_of_nonneg_right hp (by norm_num)).trans (div_le_div_of_nonneg_left hh' (by norm_num) (by norm_num))
  have ht : 2^24*β*D ≤ T*ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have ht' : (T:ℝ)*ε ≤ 2^24*β*D+ε := by
    have h₁ := (Nat.ceil_lt_add_one (show 0 ≤ 2^24*β*D/ε by positivity)).le
    change (T:ℝ) ≤ _ at h₁
    have h₂ := mul_le_mul_of_nonneg_right h₁ he.le
    rwa [add_mul,div_mul_cancel₀ _ he.ne',one_mul] at h₂
  have htD : (T:ℝ)*ε^3 ≤ 2^25+1 := by
    have hh' := mul_le_mul_of_nonneg_right ht' (sq_nonneg ε)
    have hc := mul_le_mul_of_nonneg_right hb' (mul_nonneg hd'.le (sq_nonneg ε))
    have hD' := mul_le_mul_of_nonneg_right hdε he.le
    nlinarith only [hh',hc,hD',hε₃,he']
  refine ⟨hh,by change L ≤ h/100; linarith only [hL,hh],by positivity,hlea,?_,?_,?_⟩
  · change 100*(1+h*β)*a ≤ ε
    rw [hs]; dsimp only [a]
    nlinarith only [hε₃,hDa,he]
  · change 64*(1+h*β)^2 ≤ T*h*ε
    rw [hs]
    have h₁ := mul_le_mul_of_nonneg_right ht hh.le
    have h₂ := congrArg (fun x : ℝ => x*D) hs
    nlinarith only [h₁,h₂,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hd 2,mul_le_mul_of_nonneg_right hd hd'.le]
  · change ((T:ℝ)+1)*a ≤ _
    dsimp only [a]
    nlinarith only [htD,hε₃,he']

end LongTails.Proofs.SeparableLogisticAngularScale

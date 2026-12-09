import LongTails.Proofs.SeparableLogisticModerateHorizon

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticModerateHorizon

namespace LongTails.Proofs.SeparableLogisticModerateScale

lemma tail (x : ℝ) : x*Real.exp (-(x/8)) ≤ 16*Real.exp (-(x/16)) := by
  have h := Real.add_one_le_exp (x/16)
  have he : Real.exp (-(x/8))=Real.exp (-(x/16))*Real.exp (-(x/16)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  have hc : x*Real.exp (-(x/16)) ≤ 16 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith
  nlinarith only [mul_le_mul_of_nonneg_right hc (Real.exp_pos (-(x/16))).le]

lemma uniform {p : Params} {k : ℕ} (hk : 0 < k) (hn : k+1=(p.n : ℕ)) {g B H : ℝ}
    (hg : 0 < g) (hg' : g ≤ 1/8) (hR : 0 < p.R) (hγ : p.R*g=p.γ)
    (hB : 0 < B) (hH : B ≤ H) (hε : 0 < p.ε) (he : p.ε < Real.log 2) (T : ℕ)
    (h₁ : (p.n : ℝ)*p.ε*(2+T*(Real.exp 192*((T : ℝ)+1)^32)) < 1)
    (h₂ : (p.n : ℝ)*p.ε*(1+H*(1+T*(Real.exp 6-1))) < 1) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let b := Real.sqrt (1-g^2)
  let U := (T : ℝ)+1
  let Z := 6+Real.log U
  have hU : 0 < U := by dsimp [U]; positivity
  have hU' : 1 ≤ U := by dsimp [U]; linarith [(Nat.cast_nonneg T : 0 ≤ (T : ℝ))]
  have hsq := pow_le_pow_left₀ hg.le hg' 2
  have hbr : b^2=1-g^2 := Real.sq_sqrt (by nlinarith)
  have hb : 1/2 ≤ b := by nlinarith [show 0 ≤ b from Real.sqrt_nonneg _]
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog := Real.log_nonneg hU'
  have hZ : 6 ≤ Z := by dsimp only [Z]; linarith
  by_cases hX : B*g^2 ≤ 16*Z
  · apply small hk hn hg (by linarith : 0<b) (by linarith : g ≤ b) (by linarith) hR hγ hB hε he T
    apply lt_of_le_of_lt _ h₁
    have heq : Real.exp (32*Z)=Real.exp 192*U^32 := by
      dsimp only [Z]
      rw [show 32*(6+Real.log U)=192+32*Real.log U by ring,Real.exp_add]
      congr 1
      simpa using Real.exp_nat_mul (Real.log U) 32 |>.trans (by rw [Real.exp_log hU])
    have hh : Real.exp (2*B*g^2) ≤ Real.exp 192*U^32 := by
      rw [← heq]; apply Real.exp_le_exp.mpr; linarith
    gcongr
  · have hG : g^2 ≤ k := by linarith
    have hX' : 16*Z ≤ B*k := (le_of_not_ge hX).trans (mul_le_mul_of_nonneg_left hG hB.le)
    have hX₁ : 1 ≤ B*g^2 := by linarith
    have hC : 0 ≤ Real.exp 6-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
    apply tuned hk hn hg hg' hb (by linarith) hR hγ hB hX₁ hε he T
    · have ht := tail (B*k)
      have hp := Real.exp_le_exp.mpr (show -(B*k/16) ≤ -Z by linarith)
      have hE : Real.exp (-Z)=(Real.exp 6)⁻¹/U := by
        dsimp only [Z]; rw [Real.exp_neg,Real.exp_add,Real.exp_log hU]; field_simp
      rw [hE] at hp
      have h16 : 16 ≤ Real.exp 6 := by
        have h := Real.add_one_le_exp (3:ℝ)
        rw [show (6:ℝ)=3+3 by norm_num,Real.exp_add]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (by linarith : 4 ≤ Real.exp 3) 2]
      have hscale : 16*((Real.exp 6)⁻¹/U) ≤ 1/U := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hU.le
        rw [← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
        exact h16
      have hshort : B*k*Real.exp (-(B*k/8)) ≤ 1/U := ht.trans
        ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans hscale)
      calc
        _ ≤ T*(1/U) := mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg T)
        _ ≤ 1 := by rw [mul_one_div,div_le_one hU]; dsimp only [U]; linarith
    · have hroom : 1+T*(Real.exp 6-1) ≤ U*Real.exp 6 := by
        dsimp only [U]; nlinarith [Real.add_one_le_exp (6:ℝ),(Nat.cast_nonneg T : 0 ≤ (T : ℝ))]
      have hh := Real.log_le_log (by positivity : 0 < 1+(T : ℝ)*(Real.exp 6-1)) hroom
      rw [Real.log_mul hU.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
      dsimp only [Z] at hX'; linarith
    · apply lt_of_le_of_lt _ h₂
      have hbx := (mul_le_mul_of_nonneg_left (show g^2 ≤ 1 by linarith) hB.le).trans (by simpa using hH)
      gcongr

end LongTails.Proofs.SeparableLogisticModerateScale

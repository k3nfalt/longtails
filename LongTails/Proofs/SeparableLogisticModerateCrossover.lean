import LongTails.Proofs.SeparableLogisticModerateScale

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Proofs.SeparableLogisticTwoTypeHorizon
open LongTails.Proofs.SeparableLogisticModerate
open LongTails.Proofs.SeparableLogisticRareScalar
open LongTails.Proofs.SeparableLogisticActiveData
open LongTails.Proofs.SeparableLogisticModerateHorizon
open LongTails.Proofs.SeparableLogisticModerateScale

namespace LongTails.Proofs.SeparableLogisticModerateCrossover

lemma hard {p : Params} {k T : ℕ} (hk : 0<k) (hn : k+1=(p.n:ℕ)) {g B H : ℝ}
    (hg : 0<g) (tiny : g≤1/8) (hR : 0<p.R) (hy : p.R*g=p.γ)
    (bp : 0<B) (cap : B*(p.n:ℝ)≤H) (eps : 0<p.ε) (start : p.ε<Real.log 2)
    (quota : (p.n:ℝ)≤H*g^2) (ne : (p.n:ℝ)*p.ε≤1/1024)
    (warm : H*g^2*p.ε≤1/8) (steps : (T:ℝ)*(H*g^2*p.ε)≤1/4096)
    (gap : 16*(6+Real.log ((T:ℝ)+1))*g^2≤k) :
    ∃I : Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  let b:=Real.sqrt (1-g^2)
  have g2:=pow_le_pow_left₀ hg.le tiny 2
  have bs : b^2=1-g^2:=Real.sq_sqrt (by nlinarith only [g2])
  have hb : 1/2≤b:=by nlinarith [show 0≤b from Real.sqrt_nonneg _]
  have np : (0:ℝ)≤p.n:=by positivity
  have tp : (0:ℝ)≤T:=Nat.cast_nonneg _
  by_cases low : B*g^2≤1
  · apply small hk hn hg (by linarith : 0<b) (by linarith) (by linarith only [bs]) hR hy bp eps start T
    have ex2 : Real.exp (2:ℝ)≤9:=by
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      nlinarith only [Real.exp_one_lt_three,Real.exp_pos 1,mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le]
    have expcap : Real.exp (2*B*g^2)≤9:=(Real.exp_le_exp.mpr (by linarith only [low])).trans ex2
    have qt: (T:ℝ)*((p.n:ℝ)*p.ε)≤1/4096:=(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right quota eps.le) tp).trans steps
    nlinarith only [mul_le_mul_of_nonneg_left expcap (mul_nonneg tp (mul_nonneg np eps.le)),ne,qt]
  · let U:=(T:ℝ)+1
    let Z:=6+Real.log U
    have hU : 0<U:=by dsimp only [U];positivity
    have hZ : 0≤Z:=by dsimp only [Z,U];linarith [Real.log_nonneg (show 1≤(T:ℝ)+1 by linarith)]
    have hX' : 16*Z≤B*k:=by
      calc
        16*Z≤(B*g^2)*(16*Z):=by nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge low) (show 0≤16*Z by positivity)]
        _ ≤ B*k:=by convert mul_le_mul_of_nonneg_left gap bp.le using 1; dsimp [Z,U]; ring
    have hC : 0≤Real.exp 6-1:=sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
    apply SeparableLogisticModerateHorizon.tuned hk hn hg tiny hb (by linarith only [bs]) hR hy bp (le_of_not_ge low) eps start T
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
    · have expcap : Real.exp 6≤729:=by
        have id : Real.exp 6=(Real.exp 1)^6:=by convert Real.exp_nat_mul 1 6 using 1;norm_num
        rw [id]
        exact_mod_cast pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 6
      have gain : (p.n:ℝ)*p.ε*(B*g^2)≤H*g^2*p.ε:=by
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap (sq_nonneg g)) eps.le]
      have times:= (mul_le_mul_of_nonneg_left gain tp).trans steps
      have term:=mul_le_mul_of_nonneg_left (show Real.exp 6-1≤729 by linarith only [expcap])
        (show 0≤(T:ℝ)*((p.n:ℝ)*p.ε*(B*g^2)) by positivity)
      nlinarith only [ne,gain,warm,times,term]

end LongTails.Proofs.SeparableLogisticModerateCrossover

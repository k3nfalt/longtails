import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Proofs.SeparableLogisticNestedPair.ClippedCalendar
import LongTails.Proofs.SeparableLogisticShiftedCalibration

namespace LongTails.Proofs.SeparableLogisticNestedPair

open SeparableLogisticBoxInverse (odds)

lemma thermal_scale {c B : ℝ} (hc : 100≤c) (hot : c^16≤B) {T : ℕ} (tu : (T:ℝ)≤c^4) :
    (T:ℝ)*5*Real.exp (-(B*(1/c^6))) ≤ 1/(10*B) := by
  have cp : 0<c := by linarith
  have bp : 0<B := (pow_pos cp 16).trans_le hot
  let x := B*(1/c^6)
  have xp : 0<x := by dsimp [x]; positivity
  have x0 : c^10≤x := by
    change c^10≤B*(1/c^6)
    rw [mul_one_div,le_div_iff₀ (by positivity : 0<c^6)]
    exact (by ring_nf at hot ⊢; exact hot)
  have xp2 : c^20≤x^2 := by
    have v := pow_le_pow_left₀ (pow_nonneg cp.le 10) x0 2
    rwa [←pow_mul] at v
  have c1 : 1≤c := by linarith
  have c2 : 300≤c^2 := by nlinarith only [hc,mul_le_mul_of_nonneg_right hc cp.le]
  have p : 300*c^10 ≤ c^20 := by
    calc
      _ ≤ c^2*c^10 := by gcongr
      _ = c^12 := by ring
      _ ≤ _ := pow_le_pow_right₀ c1 (by decide)
  have p' : 300*T*c^6≤x^2 := by
    have t := mul_le_mul_of_nonneg_right tu (pow_nonneg cp.le 6)
    nlinarith only [p,t,xp2]
  have base := Real.pow_div_factorial_le_exp x xp.le 3
  norm_num [Nat.factorial] at base
  have xb : x*c^6=B := by dsimp [x];field_simp
  have p'' := mul_le_mul_of_nonneg_right p' xp.le
  have h : (T:ℝ)*50*B ≤ Real.exp x := by
    calc
      _ = T*50*(x*c^6) := by rw [xb]
      _ ≤ x^3/6 := by nlinarith only [p'']
      _ ≤ _ := by linarith only [base]
  change (T:ℝ)*5*Real.exp (-x) ≤ 1/(10*B)
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith only [h]

lemma feedback_width {c B w D : ℝ} (hc : 100≤c) (hot : c^16≤B)
    (w0 : 1/c^4≤w) (w1 : w≤3/4) (ghost : |D|≤1/(10*B)) :
    |odds w/B-D|≤1/c^7 ∧ (w≤1/4 → 0≤odds w/B-D) := by
  have cp : 0<c := by linarith
  have big : 1≤c := by linarith
  have c4 := one_le_pow₀ (n:=4) big
  have c4' : 4≤c^4 := (by linarith : 4≤c).trans (by simpa using pow_le_pow_right₀ big (show 1≤4 by decide))
  have wp : 0<w := (by positivity : 0<1/c^4).trans_le w0
  have wu : 0<1-w := by linarith
  have ratio : 0<(1-w)/w := div_pos wu wp
  have lo : 1/c^4 ≤ (1-w)/w := by
    apply (le_div_iff₀ wp).mpr
    have v : 1/c^4≤1/4 := one_div_le_one_div_of_le (by norm_num) c4'
    nlinarith only [mul_le_mul_of_nonneg_right v wp.le,w1]
  have up : (1-w)/w ≤ c^4 := by
    rw [div_le_iff₀ wp]
    have x := (div_le_iff₀ (by positivity : 0<c^4)).mp w0
    linarith
  have low := Real.log_le_log (by positivity : 0<1/c^4) lo
  have upp := Real.log_le_log ratio up
  rw [one_div,Real.log_inv,Real.log_pow] at low
  rw [Real.log_pow] at upp
  norm_num only [Nat.cast_ofNat] at low upp
  have ow : |odds w|≤4*c := by
    rw [odds,abs_le]
    constructor <;> linarith only [low,upp,Real.log_le_sub_one_of_pos cp]
  have bp : 0<B := (pow_pos cp 16).trans_le hot
  have D' := abs_le.mp ghost
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos bp]
    have b : |odds w|/B+|D|≤(4*c+1)/B := by
      have d : 1/(10*B)≤1/B := one_div_le_one_div_of_le bp (by linarith)
      rw [add_div]; exact add_le_add (div_le_div_of_nonneg_right ow bp.le) (ghost.trans d)
    apply b.trans
    rw [div_le_div_iff₀ bp (by positivity : 0<c^7)]
    have a := pow_le_pow_right₀ big (show 9≤16 by decide)
    have z := mul_le_mul_of_nonneg_right hc (pow_nonneg cp.le 8)
    have y := pow_le_pow_right₀ big (show 7≤8 by decide)
    nlinarith only [hot,a,z,y]
  · intro quarter
    have lr : 2≤(1-w)/w := (le_div_iff₀ wp).mpr (by linarith)
    have v := Real.log_le_log (by norm_num : (0:ℝ)<2) lr
    have o : (1:ℝ)/10≤odds w := by
      unfold odds
      linarith only [v,Real.log_two_gt_d9]
    have e : 1/(10*B)=(1/10)/B := by ring
    linarith only [D'.2,show 1/(10*B)≤odds w/B by rw [e]; exact div_le_div_of_nonneg_right o bp.le]

end LongTails.Proofs.SeparableLogisticNestedPair

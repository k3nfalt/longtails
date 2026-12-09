import LongTails.Proofs.SeparableLogisticShiftedOutput
import LongTails.Proofs.SeparableLogisticThreeSampleModerate

namespace LongTails.Proofs.SeparableLogisticThreeSampleTime

open SeparableLogisticMixedStages SeparableLogisticMixedPivots SeparableLogisticShiftedOutput
open SeparableLogisticThreeSampleModerate (cutoff logL)


noncomputable def epochs (δ : ℝ) := ⌊1/(2^20*δ)⌋₊

lemma rounds {δ : ℝ} (hp : 0<δ) (tiny : δ≤1/10^7) :
    1/2^21 ≤ (epochs δ:ℝ)*δ ∧ (epochs δ:ℝ)*δ ≤ 1/2^20 := by
  have lo := Nat.lt_floor_add_one (1/(2^20*δ))
  have hi := Nat.floor_le (show 0≤1/(2^20*δ) by positivity)
  have hl := (div_lt_iff₀ (by positivity : 0<2^20*δ)).mp lo
  have hh := (le_div_iff₀ (by positivity : 0<2^20*δ)).mp hi
  change 1 < ((epochs δ:ℝ)+1)*(2^20*δ) at hl
  change (epochs δ:ℝ)*(2^20*δ) ≤ 1 at hh
  constructor <;> nlinarith only [hh,hl,tiny]

noncomputable def pairs (δ L : ℝ) := ⌈L/(1024*δ)⌉₊
noncomputable def tail (δ L : ℝ) := ((1-δ)^2)^(pairs δ L)
noncomputable def noise (δ L : ℝ) := tail δ L*δ/2^20

lemma depth {δ L : ℝ} (hp : 0<δ) (tiny : δ≤1/10^7) (large : 16384≤L) :
    Real.exp (-L/256)≤tail δ L ∧ tail δ L≤1/2^22 ∧ L≤(pairs δ L:ℝ)*(1024*δ) := by
  have a : 0<1-δ := by linarith only [tiny]
  have lp : 0<L := by linarith only [large]
  have D : 0<1024*δ := by positivity
  have lo := (div_le_iff₀ D).mp (Nat.le_ceil (L/(1024*δ)))
  have hi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg lp.le D.le)) D
  rw [add_mul,div_mul_cancel₀ _ D.ne',one_mul] at hi
  change L≤(pairs δ L:ℝ)*(1024*δ) at lo
  change (pairs δ L:ℝ)*(1024*δ)<L+1024*δ at hi
  have loglo : -(3/2)*δ≤Real.log (1-δ) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos a)
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ a]
    nlinarith only [mul_nonneg hp.le (by linarith only [tiny] : 0≤1/2-3/2*δ)]
  have loghi : Real.log (1-δ)≤ -δ := by linarith only [Real.log_le_sub_one_of_pos a]
  have tp : 0<tail δ L := pow_pos (sq_pos_of_pos a) _
  have eq : Real.log (tail δ L)=(pairs δ L:ℝ)*(2*Real.log (1-δ)) := by
    rw [tail,Real.log_pow,Real.log_pow];norm_num
  refine ⟨?_,?_,lo⟩
  · apply (Real.log_le_log_iff (Real.exp_pos _) tp).mp
    rw [Real.log_exp,eq]
    nlinarith only [mul_le_mul_of_nonneg_left loglo (Nat.cast_nonneg (pairs δ L) (α:=ℝ)),hi,large,tiny]
  · apply (Real.log_le_log_iff tp (by norm_num)).mp
    rw [one_div,Real.log_inv,Real.log_pow,eq];norm_num only [Nat.cast_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_left loghi (Nat.cast_nonneg (pairs δ L) (α:=ℝ)),lo,large,Real.log_two_lt_d9]

end LongTails.Proofs.SeparableLogisticThreeSampleTime

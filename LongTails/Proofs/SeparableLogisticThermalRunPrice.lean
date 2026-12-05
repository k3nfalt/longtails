import LongTails.Proofs.SeparableLogisticThermalSwitch
import LongTails.Proofs.SeparableLogisticThermalPrices
import LongTails.Proofs.SeparableLogisticThermalLedger

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalRunPrice

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTrajectory
open SeparableLogisticThermalModel SeparableLogisticThermalRegion SeparableLogisticThermalMicro
open SeparableLogisticThermalPure (width)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g y B m θ τ : ℝ} {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

lemma rates (F : Model z y B m θ τ) (S : Segment z e B m s T) {Q : ℝ}
    (raw : total x B (s+T)-total x B s≤Q) (cap : Q≤512*y^64) :
    let c := y^64
    let L := 1+Real.log (1+B/c)
    (T:ℝ)+(width g:ℝ)≤2^36*c^2 ∧ (1/2≤Q → (T:ℝ)+(width g:ℝ)≤2^21*c*L*Q) := by
  intro c L
  obtain ⟨_,_,Bp,_,_,cal,_,_⟩ := signs F
  let U := total x B (s+T)-total x B s
  let δ := SeparableLogisticTriplePair.angle z e
  let b := z.l (e 1)
  have y1 : 1≤y := by linarith only [F.large]
  have yp := zero_lt_one.trans_le y1
  have c1 : 1≤c := one_le_pow₀ (n:=64) y1
  have cp := zero_lt_one.trans_le c1
  have Dn : 0≤δ*b^2 := mul_nonneg S.angle.le (sq_nonneg b)
  have DN := (SeparableLogisticThermalModel.angle F e).2.1
  have pure := SeparableLogisticThermalPure.time S cal
  have un : 0≤U := sub_nonneg.mpr (total_mono x B (Nat.le_add_right s T))
  have step := SeparableLogisticThermalPrices.mass_price Bp.le cp Dn un (by norm_num : 0≤(65536:ℝ)) DN (t:=(T:ℝ)) (by
    simpa only [δ,b,U,←mul_assoc] using pure)
  change (T:ℝ)≤2*65536*c*(L+U) at step
  have poslog := Real.log_nonneg (by linarith only [div_nonneg Bp.le cp.le] : 1≤1+B/c)
  have lp : 1≤L := by dsimp only [L];linarith only [poslog]
  have w := (durations F e).2.2.2
  change (width g:ℝ)≤132*c at w
  change U≤Q at raw
  have high : B/c≤c^2 := by rw [div_le_iff₀ cp];change B≤(y^64)^2*y^64;linarith only [F.high]
  have lg := Real.log_le_log (by positivity : 0<1+B/c) (by
    nlinarith only [high,one_le_pow₀ (n:=2) c1] : 1+B/c≤2*c^2)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at lg
  norm_num only [Nat.cast_ofNat] at lg
  have limit : L≤4*c := by
    dsimp only [L];linarith only [lg,Real.log_le_sub_one_of_pos cp,Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)),c1]
  refine ⟨?_,?_⟩
  · nlinarith only [step,w,mul_le_mul_of_nonneg_left (raw.trans cap) cp.le,
      mul_le_mul_of_nonneg_left limit cp.le,mul_le_mul_of_nonneg_right c1 cp.le,sq_nonneg c]
  · intro large
    have qn := un.trans raw
    have li := mul_le_mul_of_nonneg_right lp (mul_nonneg cp.le qn)
    have qa := mul_le_mul_of_nonneg_right large (mul_nonneg cp.le (zero_le_one.trans lp))
    nlinarith only [step,w,li,qa,mul_le_mul_of_nonneg_left raw cp.le,
      mul_le_mul_of_nonneg_left lp cp.le,mul_nonneg (mul_nonneg cp.le (zero_le_one.trans lp)) qn]

end LongTails.Proofs.SeparableLogisticThermalRunPrice

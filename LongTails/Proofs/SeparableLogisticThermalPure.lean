import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Proofs.SeparableLogisticThermalRunLength

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalPure

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTrajectory
open SeparableLogisticThermalRegion

noncomputable def width (b : ℝ) := ⌈3+128/b^2⌉₊

lemma resources {B m b : ℝ} (bp : 0<b) (bu : b≤1) (_Bp : 0<B) (cal : m*B=1/16) :
    0<width b ∧ 1+8/(m*B*b^2)<(width b:ℝ) ∧ (width b:ℝ)*b^2≤132 ∧ 128≤(width b:ℝ)*b^2 := by
  have q : 0<b^2 := sq_pos_of_pos bp
  have jm := Nat.le_ceil (3+128/b^2)
  have cap := Nat.ceil_lt_add_one (show 0≤3+128/b^2 by positivity)
  change 3+128/b^2≤(width b:ℝ) at jm
  change (width b:ℝ)<3+128/b^2+1 at cap
  have a : 8/((1/16:ℝ)*b^2)=128/b^2 := by ring
  rw [cal,a]
  have sq := pow_le_pow_left₀ bp.le bu 2
  rw [one_pow] at sq
  have de : 128/b^2*b^2=128 := div_mul_cancel₀ _ q.ne'
  have pos : (0:ℝ)<width b := (by positivity : 0<3+128/b^2).trans_le jm
  refine ⟨by exact_mod_cast pos,by linarith only [jm],?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right cap.le q.le,sq,de]
  · nlinarith only [mul_le_mul_of_nonneg_right jm q.le,q,de]

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B m : ℝ} {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

lemma time (S : Segment z e B m s T) (cal : m*B=1/16) :
    let b := z.l (e 1)
    let δ := angle z e
    let Q := total x B (s+T)-total x B s
    δ*b^2*T≤65536*(1+Real.log (1+2*δ*b^2*B*Q)) := by
  intro b δ Q
  have bp : 0<b := S.positive.trans_le (z.len (e 1)).1
  have dp : 0<δ := S.angle
  have du : δ≤2 := by dsimp only [δ,angle];linarith only [(abs_le.mp (corr z (e 0) (e 1))).2]
  have qn : 0≤Q := sub_nonneg.mpr (total_mono x B (Nat.le_add_right s T))
  let J := width b
  obtain ⟨jp,long,upper,lower⟩ := resources bp (z.len _).2 S.temperature cal
  change 0<J at jp
  change (J:ℝ)*b^2≤132 at upper
  change 128≤(J:ℝ)*b^2 at lower
  have ln := Real.log_nonneg (by linarith only [show 0≤2*δ*b^2*B*Q by positivity [S.temperature]] : 1≤1+2*δ*b^2*B*Q)
  have zen : 0≤δ*b^2 := by positivity
  by_cases small : T<J
  · have bound := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small.le : (T:ℝ)≤J) zen
    nlinarith only [bound,mul_le_mul_of_nonneg_left upper dp.le,du,ln]
  let k := T/J-1
  have atleast : 1≤T/J := (Nat.le_div_iff_mul_le jp).mpr (by simpa using (not_lt.mp small))
  have equal : k+1=T/J := by dsimp only [k];omega
  have room := Nat.mul_div_le T J
  rw [←equal] at room
  have many := SeparableLogisticThermalRunLength.blocks S J k room long
  let μ := (J:ℝ)*(b*m/2)
  change δ*k≤16*Real.exp 1+4+8*Real.log (1+2*δ*(3*b*Q)/μ) at many
  have mp : 0<μ := mul_pos (by exact_mod_cast jp) (div_pos (mul_pos bp S.floor) (by norm_num))
  have μlo : 4≤B*b*μ := by
    dsimp only [μ]
    nlinarith only [lower,congrArg (fun y : ℝ => y*((J:ℝ)*b^2)) cal]
  have cmp : 2*δ*(3*b*Q)/μ≤2*δ*b^2*B*Q := by
    rw [div_le_iff₀ mp]
    nlinarith only [mul_le_mul_of_nonneg_right μlo (by positivity : 0≤δ*b*Q),mul_nonneg (mul_nonneg dp.le bp.le) qn]
  have lg := Real.log_le_log (by positivity : 0<1+2*δ*(3*b*Q)/μ) (add_le_add_right cmp _)
  have rest := Nat.mod_lt T jp
  have eq := Nat.mod_add_div T J
  rw [←equal] at eq
  have cap : T≤J*(k+2) := by rw [show k+2=(k+1)+1 by omega,Nat.mul_succ];omega
  have cost : (T:ℝ)≤(J:ℝ)*((k:ℝ)+2) := by exact_mod_cast cap
  have price := mul_le_mul_of_nonneg_left cost zen
  have total : δ*((k:ℝ)+2)≤64+8*Real.log (1+2*δ*b^2*B*Q) := by
    linarith only [many,lg,du,Real.exp_one_lt_three]
  nlinarith only [price,mul_le_mul_of_nonneg_right upper (by positivity : 0≤δ*((k:ℝ)+2)),
    total,ln]

end LongTails.Proofs.SeparableLogisticThermalPure

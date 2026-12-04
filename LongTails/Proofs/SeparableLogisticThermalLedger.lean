import LongTails.Proofs.SeparableLogisticTriplePartition
import LongTails.Proofs.SeparableLogisticThermalAngle

namespace LongTails.Proofs.SeparableLogisticThermalLedger

noncomputable def credit (c B P : ℝ) := 2^38*c^2*Real.log P+2^21*c*(1+Real.log (1+B/c))*P

lemma log_part {B c P Q : ℝ} (cp : 0<c) (bp : 0≤B) (pp : 0<P) (qn : 0≤Q) :
    2^38*c^2*Real.log ((P+Q)/P)≤credit c B (P+Q)-credit c B P ∧
      2^21*c*(1+Real.log (1+B/c))*Q≤credit c B (P+Q)-credit c B P := by
  have sp : 0<P+Q := by positivity
  have l := Real.log_le_log pp (by linarith only [qn] : P≤P+Q)
  have non := Real.log_nonneg (by linarith only [div_nonneg bp cp.le] : 1≤1+B/c)
  rw [Real.log_div sp.ne' pp.ne']
  dsimp only [credit]
  constructor
  · nlinarith only [mul_nonneg cp.le qn,mul_nonneg (mul_nonneg cp.le qn) non]
  · nlinarith only [mul_le_mul_of_nonneg_left l (sq_nonneg c)]

lemma telescoping {B c P U : ℝ} (cp : 0<c) (bp : 0<B) (pp : 0<P) (pu : P≤U)
    (start : c^2/B≤P) (cap : U≤512*c) :
    credit c B U-credit c B P≤2^50*c^2*(1+Real.log (1+B/c)) := by
  have up := pp.trans_le pu
  have bn : 0≤B/c := (div_pos bp cp).le
  have lp := Real.log_nonneg (by linarith only [bn] : 1≤1+B/c)
  have bound : U/P≤512*(1+B/c) := by
    rw [div_le_iff₀ pp]
    have cost := (div_le_iff₀ bp).mp start
    have same : (B/c)*P*c=B*P := by field_simp
    have csmall : c≤(B/c)*P := by
      apply (mul_le_mul_iff_left₀ cp).mp;linarith only [cost,same]
    linarith only [cap,csmall,pp]
  have lin := Real.log_le_log (div_pos up pp) bound
  rw [Real.log_div up.ne' pp.ne',Real.log_mul (by norm_num) (by positivity),
    show (512:ℝ)=2^9 by norm_num,Real.log_pow] at lin
  norm_num only [Nat.cast_ofNat] at lin
  have logcost : Real.log U-Real.log P≤9+Real.log (1+B/c) := by
    linarith only [lin,Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have work : U-P≤512*c := by linarith only [cap,pp]
  dsimp only [credit]
  nlinarith only [mul_le_mul_of_nonneg_left logcost (sq_nonneg c),
    mul_le_mul_of_nonneg_left work (mul_nonneg cp.le (by linarith only [lp] : 0≤1+Real.log (1+B/c))),
    mul_nonneg (sq_nonneg c) lp,sq_nonneg c]

lemma blocks {ι : Type*} (label : ℕ→Option ι) (q : ℕ→ℝ) (n K : ℕ)
    (kp : 0<K) {C : ℝ} (cn : 0≤C) (mono : Monotone q)
    (single : ∀ j<n,label j=none → (K:ℝ)≤q (j+1)-q j)
    (complete : ∀ j k i,0<k → j+k<n → SeparableLogisticTriplePartition.Run label j k i →
      label (j+k)≠some i → (K:ℝ)*(k+1)≤q (j+k+1)-q j)
    (suffix : ∀ j k i,j+k=n → SeparableLogisticTriplePartition.Run label j k i → (K:ℝ)*k≤C) :
    (K:ℝ)*n≤q n-q 0+C := by
  have real : (0:ℝ)<K := Nat.cast_pos.mpr kp
  have bounds := SeparableLogisticTriplePartition.length label q n (A:=1/(K:ℝ)) (U:=C/(K:ℝ))
    (by positivity) (div_nonneg cn real.le) (by
      intro s sn none
      rw [one_div_mul_eq_div,le_div_iff₀ real,one_mul];exact single s sn none)
    (by intro s k i kp cap run changed
        rw [one_div_mul_eq_div,le_div_iff₀ real,Nat.cast_add_one,mul_comm];exact complete s k i kp cap run changed)
    (by intro s k i cap run;rw [le_div_iff₀ real,mul_comm];exact suffix s k i cap run)
    mono 0 n (Nat.zero_add n)
  rw [one_div_mul_eq_div,←add_div,le_div_iff₀ real,mul_comm] at bounds
  exact bounds

end LongTails.Proofs.SeparableLogisticThermalLedger

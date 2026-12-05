import LongTails.Proofs.SeparableLogisticIsotonic.PeriodScaledFlags
namespace LogisticRenewal.Motif.Segments.Choice
noncomputable section
open LogisticRenewal.Period
variable {a:ℕ→ℝ} {T J:ℕ} {A b c Q:ℝ} (X:Choice a T J A b c Q)
lemma outerFlags {L κ zf zo:ℝ} (ll:256≤L) (cs:64*(1+c)^2≤L) (kn:0≤κ) (kl:κ≤L)
    (b1:1≤b) (bal:A=b^2) (j:Fin X.G.N) (low:32*b≤X.G.r j)
    (fine:zf≤X.U) (other:zo≤64*c*A):
    κ*(2*Size.gain L*zf+2*Size.gain L*X.G.r j+2*Size.gain L*zo)+κ*(2*Size.gain L)*(256*X.F^2)
      ≤Size.d L*(2*Size.gain L*X.G.r j)^2:=by
  have c0:=X.paid.1.trans X.paid.2
  have bp:=zero_lt_one.trans_le b1
  have hi:X.F≤c*b:=X.smallF
  have r0:0≤X.G.r j:=by linarith
  have rr:=mul_self_le_mul_self (by positivity:0≤32*b) low
  have ff:=mul_self_le_mul_self (zero_le_one.trans X.fp) hi
  have mean:=mul_le_mul_of_nonneg_right cs (sq_nonneg b)
  have lift:=mul_le_mul_of_nonneg_left rr (by linarith only [ll]:0≤L)
  have u:X.U≤(1+3*c)*b:=by
    rw [X.fineCap];apply max_le <;> nlinarith only [hi,mul_nonneg c0 bp.le,bp.le]
  have b2:b≤b*b:=by nlinarith only [mul_nonneg bp.le (sub_nonneg.mpr b1)]
  have cb2:=mul_le_mul_of_nonneg_left b2 c0
  have ext:512*X.F^2≤L*(2*X.G.r j)^2:=by nlinarith only [mean,lift,ff,mul_nonneg c0 (sq_nonneg b),sq_nonneg b]
  have gap:2*zf+2*zo≤L*(2*X.G.r j)^2:=by rw [bal] at other;nlinarith only [fine,other,u,b2,cb2,mean,lift,mul_nonneg (sq_nonneg c) (sq_nonneg b),mul_nonneg c0 (sq_nonneg b)]
  have fee:=Size.flags (by linarith only [ll]:2≤L) (f:=2*X.G.r j) (by linarith only [low,b1]) gap ext kn kl
  nlinarith only [fee]
end
end LogisticRenewal.Motif.Segments.Choice

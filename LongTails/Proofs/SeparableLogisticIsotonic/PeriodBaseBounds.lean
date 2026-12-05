import LongTails.Proofs.SeparableLogisticIsotonic.PeriodTableUnit
namespace LogisticRenewal.Motif.Segments.Choice
noncomputable section
open LogisticRenewal.Period
open scoped RealInnerProductSpace
variable {a:ℕ→ℝ} {T J:ℕ} {A b c Q:ℝ} (X:Choice a T J A b c Q)
variable (C:X.CoarseBank) (F:X.FineBank) {L κ:ℝ} (ll:256≤L)
local notation "aa" => Size.a L
local notation "dd" => Size.d L
local notation "z" => physicalScale L
local notation "zp" => scale_pos ll
local notation "Z" => X.table C F aa dd κ z zp
lemma baseBounds (cl:64*(1+c)^2≤L) (b1:1≤b) (ba:b≤A) (kn:0≤κ) (kl:κ≤L)
    (bd:∀i<T,0≤a i ∧ a i≤A) (cap:(∑i∈Finset.range T,a i)≤c*A):
    (∀i,|(Z).finBase i|≤8*Size.gain L*L*b) ∧ (∀j,|(Z).outBase j|≤8*Size.gain L*L*b):=by
  have lm:2≤L:=by linarith
  have sg:=Size.gains lm
  have tube:=X.controls C F aa dd κ z zp b1 ba sg.2.1 kn bd cap
  have pulse:=X.G.pulseBounds (zero_lt_one.trans_le b1) ba (by linarith only [X.fp]) bd cap
  have cp:=X.paid.1.trans X.paid.2
  have cc:c≤L:=by nlinarith only [cl,sq_nonneg c,cp]
  have gp:L≤Size.gain L:=by
    unfold Size.gain
    nlinarith only [mul_nonneg (by linarith only [lm]:0≤L) (show 0≤L^2-1 by nlinarith only [sq_nonneg (L-1),lm]),lm]
  have kg:128*κ≤Size.gain L:=by unfold Size.gain;nlinarith only [kl,mul_nonneg (by linarith only [lm]:0≤L) (show 0≤L^2-1 by nlinarith only [sq_nonneg (L-1),lm]),lm]
  have Gpos:=sg.1.le
  have bp:0<b:=zero_lt_one.trans_le b1
  have Lb:L≤L*b:=by nlinarith only [mul_nonneg (by linarith only [lm]:0≤L) (sub_nonneg.mpr b1)]
  have K0:κ≤Size.gain L*L*b:=by
    have ls:1≤L*b:=by linarith only [Lb,lm]
    nlinarith only [kl,gp,mul_nonneg Gpos (sub_nonneg.mpr ls)]
  constructor
  · intro i
    have idx:(next i=none)→i.val=X.fine.N:=by
      intro e;have hi:=i.isLt;by_contra! no;have q:i.val+1<X.fine.N+1:=by omega
      simp [next,q] at e
    have lift:128*κ*X.F≤Size.gain L*L*b:=by
      have q:=mul_le_mul kg (X.smallF.trans (mul_le_mul_of_nonneg_right cc bp.le)) (by linarith only [X.fp]) Gpos
      linarith only [q,show Size.gain L*(L*b)=Size.gain L*L*b by ring]
    apply ((Z).base_fine_size kn tube.fp i (L:=128*κ*X.F) (fun e=>?_) (by have f:=X.fp;positivity)).trans
    · change κ+128*κ*X.F≤_;linarith only [K0,lift,show 0≤Size.gain L*L*b by positivity]
    · change (X.heat κ z)^2≤128*κ*X.F*(z*X.fine.f i)
      rw [X.heater κ z zp kn,idx e]
      have cmp:=mul_le_mul_of_nonneg_left X.fine.major (show 0≤128*κ*X.F*z by have f:=X.fp;have zz:0<z:=zp;positivity)
      nlinarith only [cmp]
  · intro j
    have ww:=X.innerNorm C F aa dd κ z zp sg.2.2.1.le
    have time:=X.fineSquare C F aa dd κ z zp
    have cost:aa^2+dd^2≤1:=by nlinarith only [sg.2.2.2.2,sg.2.1,sq_nonneg dd]
    have cur:=add_le_add (pow_le_pow_left₀ (norm_nonneg _) ww 2) (mul_le_mul_of_nonneg_left time (sq_nonneg dd))
    have sq:‖(Z).innerPos (X.fine.N+1)‖^2+dd^2*(∑i,((Z).f i)^2)≤(z*(4*X.F))^2:=by
      nlinarith only [cur,mul_le_mul_of_nonneg_right cost (sq_nonneg (z*(4*X.F)))]
    have normSq:X.F^2≤(c*b)^2:=pow_le_pow_left₀ (by linarith only [X.fp]) X.smallF 2
    have cb: c^2≤L:=by nlinarith only [cl,cp]
    have fit:(z*(4*X.F))^2≤z*L*b*(z*X.G.r j):=by
      have p:0≤z:= (zp).le
      have hi: X.F^2≤L*b^2:=by nlinarith only [normSq,mul_le_mul_of_nonneg_right cb (sq_nonneg b)]
      have hi2:=mul_le_mul_of_nonneg_left hi (show 0≤16*z^2 by positivity)
      have low:=mul_le_mul_of_nonneg_left (pulse j).2.2.1 (show 0≤z^2*L*b by positivity)
      nlinarith only [hi2,low,mul_nonneg (sq_nonneg z) (mul_nonneg (by linarith only [lm]:0≤L) (sq_nonneg b))]
    have upper:=(Z).base_outer_size kn tube.ap j (M:=z*L*b) (by have p:=zp;positivity) (sq.trans fit)
    change |(Z).outBase j|≤κ+z*L*b at upper
    exact upper.trans (by change κ+(2*Size.gain L)*L*b≤_;linarith only [K0,show 0≤Size.gain L*L*b by positivity])
end
end LogisticRenewal.Motif.Segments.Choice

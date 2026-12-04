import LongTails.Proofs.SeparableLogisticIsotonic.PeriodPopulation
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodBaseBounds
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
lemma entry (cl:64*(1+c)^2≤L) (b1:1≤b) (ba:b≤A) (bal:A=b^2) (kn:0≤κ) (kl:κ≤L)
    (bd:∀i<T,0≤a i ∧ a i≤A) (cap:(∑i∈Finset.range T,a i)≤c*A):
    ‖(Z).arrival 0‖≤128*z*L^2*b:=by
  have lm:2≤L:=by linarith
  have Gpos:= (Size.gains lm).1
  have gs:1≤z:=by
    unfold physicalScale Size.gain
    nlinarith only [mul_nonneg (show 0≤L by linarith) (show 0≤L^2-1 by nlinarith only [sq_nonneg (L-1),lm]),lm]
  have tube:=X.controls C F aa dd κ z zp b1 ba (Size.gains lm).2.1 kn bd cap
  let j:Fin X.G.N:=⟨0,X.rows⟩
  have old:Table.optionAt X.G.N 0=some j:=by simp [Table.optionAt,X.rows,j]
  have eg:‖(Z).arrival 0‖^2=κ*(((Z).start (some j)).elim 0 (Z).f+(Z).a j)+(Z).U^2:=by
    change ‖(Z).entrance 0 (Table.optionAt X.G.N 0)‖^2=_;rw [old]
    apply (Z).entrance_size kn tube.ap tube.fp j rfl;change aa • (C.scaled z (le_of_lt (scale_pos ll))).pos 0=0;rw [FiniteBank.origin,smul_zero]
  have pulse:=X.G.pulseBounds (zero_lt_one.trans_le b1) ba (by linarith only [X.fp]) bd cap j
  have cp:=X.paid.1.trans X.paid.2
  have bp:=zero_lt_one.trans_le b1
  have uc:X.U≤(1+3*c)*b:=by rw [X.fineCap];apply max_le <;> nlinarith only [X.smallF,bp.le,mul_nonneg cp bp.le]
  have q:((Z).start (some j)).elim 0 (Z).f≤z*((1+3*c)*b):=by
    cases st:(Z).start (some j) with
    | none=>exact mul_nonneg (zp).le (by positivity)
    | some i=>exact mul_le_mul_of_nonneg_left ((X.fine.high i).trans uc) (zp).le
  have zo:(Z).a j≤z*(64*c*b^2):=by
    have rr:=pulse.2.2.2.1.trans pulse.2.1
    have eq:64*(c*A)=64*c*b^2:=by rw [bal];ring
    exact mul_le_mul_of_nonneg_left (rr.trans_eq eq) (zp).le
  have heat:(Z).U^2=κ*z*(256*X.F^2):=X.heater κ z zp kn
  have sum:‖(Z).arrival 0‖^2≤κ*z*((1+3*c)*b+64*c*b^2+256*X.F^2):=by
    rw [eg,heat];nlinarith only [mul_le_mul_of_nonneg_left (add_le_add q zo) kn]
  have bb:b≤b^2:=by nlinarith only [mul_nonneg bp.le (sub_nonneg.mpr b1)]
  have fc:=pow_le_pow_left₀ (zero_le_one.trans X.fp) X.smallF 2
  have tail:(1+3*c)*b+64*c*b^2+256*X.F^2≤16*L*b^2:=by
    nlinarith only [mul_le_mul_of_nonneg_right cl (sq_nonneg b),mul_le_mul_of_nonneg_left bb cp,fc,bb,mul_nonneg cp (sq_nonneg b),mul_nonneg (sq_nonneg c) (sq_nonneg b)]
  have fin:=sum.trans (mul_le_mul_of_nonneg_left tail (mul_nonneg kn (zp).le))
  have grow:16*κ*z*L≤(128*z*L^2)^2:=by
    have step:16*κ*z*L≤16*z*L^2:=by nlinarith only [mul_le_mul_of_nonneg_right kl (show 0≤16*z*L by have zz:=zp;positivity)]
    have pl:1≤z*L^2:=one_le_mul_of_one_le_of_one_le gs (by nlinarith only [sq_nonneg (L-1),lm])
    nlinarith only [step,mul_nonneg (sub_nonneg.mpr pl) (show 0≤z*L^2 by have zz:=zp;positivity),pl]
  have gg:=mul_le_mul_of_nonneg_right grow (sq_nonneg b)
  have nn:0≤128*z*L^2*b:=by have zz:=zp;positivity
  nlinarith only [fin,gg,nn,norm_nonneg ((Z).arrival 0)]
end
end LogisticRenewal.Motif.Segments.Choice

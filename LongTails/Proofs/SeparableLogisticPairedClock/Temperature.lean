import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TemperatureCover
import LongTails.Proofs.SeparableLogisticPairedClock.StepTransfer

namespace LongTails.Proofs.SeparableLogisticPairedClock.Geometry
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticObtuse
noncomputable section

lemma temperature {Q f t B:ℝ} (qp:1024≤Q) (afford:1≤f*Q) (fu:f≤1)
    (tn:0≤t) (tq:t+4≤Q) (hot:Q^8≤B):
    let δ:=1/Q^2
    let Z:=8*Q^2
    let V:=f*δ/4
    (t+4)*Real.log (Z*B)≤B*V ∧
      t*(2*Real.log (2/δ)/B)≤δ ∧ Real.log (2/δ)/B≤δ/2 := by
  intro δ Z V
  have Q0:0<Q:=by linarith only [qp]
  have Q1:1≤Q:=by linarith only [qp]
  have b1:1≤Q^8:=one_le_pow₀ Q1
  have bp:0<B:=zero_lt_one.trans_le (b1.trans hot)
  have fp:0<f:=pos_of_mul_pos_left (zero_lt_one.trans_le afford) Q0.le
  have dp:0<δ:=by dsimp [δ];positivity
  have zp:0<Z:=by dsimp [Z];positivity
  have Vp:0≤V:=by dsimp [V];positivity
  have tu:0≤t+4:=by linarith only [tn]
  have bV : 12*Q^2≤Q^8*V := by
    dsimp only [V,δ]
    field_simp
    have shape:48≤Q^3:=by exact (show (48:ℝ)≤1024^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) qp 3)
    have major := mul_le_mul_of_nonneg_right afford (pow_nonneg Q0.le 3)
    nlinarith only [major,shape]
  have sum:Real.log (Z*Q^8)≤12*Q:=by
    dsimp only [Z]
    rw [Real.log_mul (by positivity) (pow_ne_zero _ Q0.ne'),Real.log_mul (by norm_num) (pow_ne_zero _ Q0.ne'),Real.log_pow,Real.log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos Q0,Real.log_le_sub_one_of_pos (by norm_num:0<(8:ℝ)),qp]
  have base:(t+4)*Real.log (Z*Q^8)≤Q^8*V:=by
    have first:=mul_le_mul_of_nonneg_left sum tu
    have second:=mul_le_mul_of_nonneg_right tq (show 0≤12*Q by positivity)
    nlinarith only [first,second,bV]
  have small:t+4≤Q^8*V:=by
    have h:=mul_le_mul_of_nonneg_right Q1 Q0.le
    nlinarith only [tq,h,bV,Q0]
  have last:=LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.RankThermal.extend zp (pow_pos Q0 8) hot tu small base
  have lg:0≤Real.log (2/δ):=Real.log_nonneg (by dsimp [δ];field_simp;nlinarith only [one_le_pow₀ Q1 (n:=2)])
  have two:2/δ≤Z*B:=by
    dsimp [δ,Z]
    have h:=mul_le_mul_of_nonneg_right (b1.trans hot) (show 0≤8*Q^2 by positivity)
    nlinarith only [h,sq_nonneg Q]
  have comp:Real.log (2/δ)≤Real.log (Z*B):=Real.log_le_log (by positivity) two
  have energy: (t+4)*Real.log (2/δ)≤B*V:=(mul_le_mul_of_nonneg_left comp tu).trans last
  have vd:4*V≤δ:=by dsimp only [V];nlinarith only [mul_le_mul_of_nonneg_right fu dp.le]
  have vb:=mul_le_mul_of_nonneg_left vd bp.le
  refine ⟨last,?_,?_⟩
  · rw [←mul_div_assoc,div_le_iff₀ bp]
    nlinarith only [energy,vb,lg,mul_nonneg tn lg]
  · rw [div_le_iff₀ bp];nlinarith only [energy,vb,lg,mul_nonneg tn lg]

lemma allStep {p:Params} {r N:ℕ} (hn:r+N=(p.n:ℕ)) (hr:2≤r) (hN:1≤N)
    {G:Matrix (Fin r) (Fin r) ℝ} {f s g D Q:ℝ} (net:Network G f s) (key:Fin r)
    (walk:List (Fin r)) (ready:pivots G (2*(1/Q^2)) walk (fun i=>if i=key then D/2 else 0))
    (hg:0<g) (gg:g^2≤1/64) (s1:s≤1) (gap:0<s-r*g^2)
    (fit:g^2+r*(g^2+s/N)^2/(s-r*g^2)≤1)
    (sD:D≤s/8) (D1:D≤1/64) (Dp:0<D) (hγ:p.R*g=p.γ) (rp:0<p.R)
    (ep:0<p.ε) (eu:p.ε<Real.log 2) (qp:1024≤Q) (afford:1≤f*Q) (fu:f≤1)
    (size:(walk.length:ℝ)+4≤Q) (risk:(p.n:ℝ)*p.ε*Q^12≤1)
    (card:(r:ℝ)+2≤8*Q^2) (initial:4≤D*(8*Q^2))
    (room:f*(1/Q^2)/4+6*D≤(N:ℝ)*g^2/2) (B:ℝ) (bp:0<B) :
    ∃I:Instance p,∀j≤walk.length,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
  have n : (p.n:ℕ)≥3:=by omega
  have Q0:0<Q:=by linarith only [qp]
  have Q1:1≤Q:=by linarith only [qp]
  have fp:0<f:=pos_of_mul_pos_left (zero_lt_one.trans_le afford) Q0.le
  apply LongTails.Proofs.SeparableLogisticPairedClock.Steps.allStepsOfHot (k:=(p.n:ℕ)-1) (by omega) (by omega) hg gg rp hγ ep eu qp (by linarith only [size]) risk _ B bp
  intro b large
  obtain ⟨t,num,sc⟩:=temperature qp afford fu (Nat.cast_nonneg walk.length) size large
  have acc:(p.n:ℝ)*p.ε<(1/Q^2)/4:=by
    have q10:5≤Q^10:=(show (5:ℝ)≤1024^10 by norm_num).trans (pow_le_pow_left₀ (by norm_num) qp 10)
    rw [show (12:ℕ)=2+10 by rfl,pow_add] at risk
    have prod:=mul_le_mul_of_nonneg_left q10 (show 0≤(p.n:ℝ)*p.ε*Q^2 by positivity)
    field_simp
    nlinarith only [risk,prod]
  exact horizon hn hr hN key walk net s1 ready hg gap fit sD D1 Dp hγ rp ((one_le_pow₀ Q1).trans large)
    (by positivity) (by rw [div_le_one (by positivity)];exact one_le_pow₀ Q1) acc eu card (by field_simp; norm_num) initial room le_rfl
    (by positivity) t num sc
end
end LongTails.Proofs.SeparableLogisticPairedClock.Geometry

import LongTails.Proofs.SeparableLogisticRelay.VariableThermalMovement
import LongTails.Proofs.SeparableLogisticRelay.VariableThermalPath
import LongTails.Proofs.SeparableLogisticRelay.WideThermalChart

namespace LogisticUniformCollision.Balanced.Wide.Variable

open Replay Param Real Set

structure Profile (B δ:ℝ) (f:Frame) : Prop where
  co : Coeff f
  angle : f.θ∈Icc (0:ℝ) 1
  pitch : f.k∈Icc (0:ℝ) 4
  low : δ/4≤f.δ
  high : f.δ≤δ
  axis : 0≤f.s
  heat : (B*f.δ)*exp 16≤exp (log B-exp 16)

lemma time {B D δ:ℝ} (_bp:0<B) (Dp:0<D) (dp:0<δ) (du:δ≤1/100)
    (cost:D≤B*δ) (temp:10000≤log D) :
    let K:=duration D δ
    4≤δ*(K:ℝ) ∧ (K:ℝ)≤B/100 ∧ (1+50*δ)^K≤D/100:=by
  intro K
  obtain ⟨_,up,len,power⟩:=duration_bound dp du (by linarith only [temp]) Dp (div_mul_cancel₀ D dp.ne')
  have l:log D≤(K:ℝ)*(2000*δ):=(div_le_iff₀ (by positivity)).mp len
  have scale:D/δ≤B:=(div_le_iff₀ dp).mpr cost
  exact ⟨by nlinarith only [l,temp],by linarith only [up,scale],power⟩

lemma finish_height {B:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (k:f.k∈Icc (0:ℝ) 4)
    (dp:0≤f.δ) (height:100*log B≤B*w.h) (sp:0≤f.s) (start:0≤y f w B)
    (lg:100≤log B) (K:ℕ) (length:1≤f.δ*(K:ℝ))
    (order:∀ j ≤ K,y f w B≤y f (orbit B f w j) B ∧ y f (orbit B f w j) B≤y f (orbit B f w K) B)
    (path:∀ j ≤ K,|u f (orbit B f w j) B|≤width B (y f (orbit B f w j) B)):
    log B-100≤y f (orbit B f w K) B:=by
  let p:=orbit B f w
  by_contra! bad
  have top (j:ℕ) (l:j≤K):y f (p j) B≤log B:=by linarith only [(order j l).2,bad]
  have inc (j:ℕ) (l:j<K):(B*f.δ)/10^9≤U f (p (j+1)) B-U f (p j) B:=by
    have raw:=path j l.le
    change |u f (p j) B|≤16+2*max 0 (y f (p j) B-log B) at raw
    rw [max_eq_left (by linarith only [top j l.le]),mul_zero,add_zero] at raw
    rw [show p (j+1)=realStep B f (p j) from at_step B f w j]
    exact odds_gain b C k (height.trans (mul_le_mul_of_nonneg_left (Replay.height f B w j sp).1 (by linarith only [b]))) dp (start.trans (order j l.le).1)
      (top j l.le) (by linarith only [lg]) raw
  have sum (j:ℕ) (l:j≤K):((B*f.δ)/10^9)*j≤U f (p j) B:=by
    induction j with
    | zero=>simp only [Nat.cast_zero,mul_zero];exact (exp_pos _).le
    | succ j ih=>rw [Nat.cast_succ];nlinarith only [ih (by omega),inc j (by omega)]
  have bp:0<B:=by linarith only [b]
  have lower:B/(10:ℝ)^9≤U f (p K) B:=by nlinarith only [sum K le_rfl,mul_le_mul_of_nonneg_left length bp.le]
  have z:=log_le_log (div_pos bp (by norm_num)) lower
  change log (B/10^9)≤log (exp (y f (p K) B)) at z
  rw [log_exp,log_div bp.ne' (by norm_num),log_pow,Nat.cast_ofNat] at z
  change y f (p K) B<log B-100 at bad
  linarith only [z,bad,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)]

end LogisticUniformCollision.Balanced.Wide.Variable

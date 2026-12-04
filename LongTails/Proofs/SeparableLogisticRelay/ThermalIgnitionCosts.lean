import LongTails.Proofs.SeparableLogisticRelay.RelayBalanced

namespace LogisticUniformCollision.Balanced

open Replay Real Set

lemma prefix_weight {B β T:ℝ} {f:Frame} {w:State} (b:0≤B) (a:0≤f.a) (tp:0<T)
    (heat:45*β≤log T) (risk:B*w.E≤45*β) :
    ∃i,1/(1+T)≤weights B f w i:=by
  have q {m:ℝ} (lo:m≤w.E): 1/(1+T)≤sigmoid (-(B*m)):=by
    rw [sigmoid_def,neg_neg,←one_div];apply one_div_le_one_div_of_le (by positivity)
    have low:B*m≤log T:=(mul_le_mul_of_nonneg_left lo b).trans (risk.trans heat)
    have u:exp (B*m)≤T:=(exp_le_exp.mpr low).trans_eq (exp_log tp)
    linarith only [u]
  by_cases neg:w.lam≤0
  · exact ⟨0,q (show w.first≤w.E by dsimp only [State.first];linarith only [neg])⟩
  · exact ⟨1,q (show w.second f≤w.E by dsimp only [State.second];nlinarith only [mul_nonneg a (le_of_not_ge neg)])⟩

noncomputable def ignitionCalls (B β:ℝ):ℕ:=⌈20*log B/β⌉₊

lemma ignition_costs {B β T:ℝ} (bd:1≤β) (logp:220≤log B) (hot:1000*β≤log T)
    (sb:1000*log B≤T) (sT:100*T≤B) :
    let K:=ignitionCalls B β
    20*log B≤β*(K:ℝ) ∧ 8*β*exp β+8*β*(K:ℝ)≤T ∧ (K:ℝ)/B≤1 :=by
  intro K
  have bet:0<β:=by linarith only [bd]
  have tp:0<T:=by linarith only [logp,sb]
  have bp:0<B:=by linarith only [tp,sT]
  have ls:0≤20*log B/β:=div_nonneg (by linarith only [logp]) bet.le
  have lo:20*log B/β≤K:=Nat.le_ceil _
  have hi:(K:ℝ)<20*log B/β+1:=Nat.ceil_lt_add_one ls
  have range:β*(K:ℝ)≤20*log B+β:=by
    have u:=mul_le_mul_of_nonneg_right hi.le bet.le
    rw [add_mul,div_mul_cancel₀ _ bet.ne'] at u;nlinarith only [u]
  have f16:16*β≤exp (16*β):=by linarith only [add_one_le_exp (16*β)]
  have b8:16*β*exp β≤T:=by
    apply (mul_le_mul_of_nonneg_right f16 (exp_pos _).le).trans
    rw [←exp_add]
    exact (exp_le_exp.mpr (show 16*β+β≤log T by linarith only [hot,bd])).trans_eq (exp_log tp)
  have upper:β≤T/1000:=by linarith only [hot,log_le_sub_one_of_pos tp]
  have K0:0≤(K:ℝ):=Nat.cast_nonneg _
  exact ⟨by nlinarith only [(div_le_iff₀ bet).mp lo],by linarith only [b8,range,sb,upper,tp],
    (div_le_iff₀ bp).mpr (by nlinarith only [mul_le_mul_of_nonneg_right bd K0,range,sT,sb,upper,tp])⟩

end LogisticUniformCollision.Balanced

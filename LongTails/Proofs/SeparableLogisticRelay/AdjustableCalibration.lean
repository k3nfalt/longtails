import LongTails.Proofs.SeparableLogisticRelay.RelayBalanced
import LongTails.Proofs.SeparableLogisticRelay.AdjustableClock
import LongTails.Proofs.SeparableLogisticRelay.AdjustableStart
namespace LogisticUniformCollision.Adjustable
open Real Set
noncomputable def residue (β:ℝ):=4*log β/β
noncomputable def offset (M κ β:ℝ):ℕ:=⌊(5/4+κ-1)*M+(5/4+κ)*(1/6)+residue β-1⌋₊
noncomputable def pitch (M κ β:ℝ):=target M (1/6) (residue β) (offset M κ β)
lemma size {M κ β:ℝ} (mp:100≤M) (stiff:2≤M*κ) (small:κ∈Ioc (0:ℝ) (1/100))
    (heat:1≤β) (eps:residue β≤1/10) :
    let k:=pitch M κ β;let m:=offset M κ β
    k∈Icc (5/4:ℝ) (13/10) ∧ k-5/4∈Icc (κ/2) (2*κ) ∧
      (m:ℝ)≤M ∧ (m:ℝ)+1+(1-k)*M-k/6=residue β:=by
  intro k m
  have bp:0<β:=zero_lt_one.trans_le heat
  have ep:0≤residue β:=div_nonneg (mul_nonneg (by norm_num) (log_nonneg heat)) bp.le
  have kk:1≤5/4+κ:=by linarith only [small.1]
  have esc:=amount (M:=M) (t:=1/6) mp (by norm_num) (by norm_num) kk ep
  have ix:1/(M+1/6)≤κ/2:=(div_le_iff₀ (by linarith only [mp] : 0<M+1/6)).mpr (by nlinarith only [stiff,small.1])
  change -(1:ℝ)/(M+1/6)≤k-(5/4+κ) ∧ k-(5/4+κ)≤1/(M+1/6) ∧ (m:ℝ)+1+(1-k)*M-k*(1/6)=residue β at esc
  obtain ⟨lo,hi,match'⟩:=esc
  have l:κ/2≤k-5/4:=by rw [neg_div] at lo;linarith only [ix,lo]
  have u:k-5/4≤2*κ:=by linarith only [ix,hi,small.1]
  have kb:k∈Icc (5/4:ℝ) (13/10):=⟨by linarith only [l,small.1],by linarith only [u,small.2]⟩
  refine ⟨kb,⟨l,u⟩,?_,?_⟩
  · nlinarith only [match',eps,kb.2,mp,mul_le_mul_of_nonneg_right kb.2 (by linarith only [mp] : 0≤M)]
  · nlinarith only [match']
lemma odds {β z y:ℝ} (bp:100≤β) (rel:z∈Icc (β/2) (2*β)) (error:|y-z*residue β|≤1/50):
    8*z≤exp y ∧ exp y≤β^9:=by
  have pos:0<β:=by linarith only [bp]
  have lp:1≤log β:=(le_log_iff_exp_le pos).mpr (by linarith only [bp,exp_one_lt_three])
  have np:0≤residue β:=div_nonneg (by linarith only [lp]) pos.le
  have prod:residue β*β=4*log β:=div_mul_cancel₀ _ pos.ne'
  have d1:=mul_le_mul_of_nonneg_right rel.1 np
  have d2:=mul_le_mul_of_nonneg_right rel.2 np
  have lo:2*log β-1/50≤y:=by nlinarith only [(abs_le.mp error).1,d1,prod]
  have hi:y≤9*log β:=by nlinarith only [(abs_le.mp error).2,d2,prod,lp]
  have p:exp (2*log β-1/50)≥β^2/2:=by
    rw [exp_sub,←Nat.cast_ofNat (n:=2),←log_pow,exp_log (by positivity)]
    apply (le_div_iff₀ (exp_pos _)).mpr
    have two:exp (1/50:ℝ)≤2:=by linarith only [LogisticUniformRelay.exp_upper (by norm_num : 0≤(1/50:ℝ)) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left two (sq_nonneg β)]
  refine ⟨?_,?_⟩
  · apply le_trans _ (p.trans (exp_le_exp.mpr lo));nlinarith only [rel.2,mul_le_mul_of_nonneg_right bp pos.le]
  · rw [←exp_log (pow_pos pos 9),log_pow];apply exp_le_exp.mpr;norm_num only [Nat.cast_ofNat];exact hi
end LogisticUniformCollision.Adjustable

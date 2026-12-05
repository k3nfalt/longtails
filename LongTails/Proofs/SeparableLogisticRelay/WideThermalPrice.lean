import LongTails.Proofs.SeparableLogisticRelay.WideThermalDuration

namespace LogisticUniformCollision.Balanced.Wide

open Real

lemma price {c B δ β : ℝ} (big:10^120≤c) (bd:0<B) (pitch:c*δ=10^28)
    (dp:0<δ) (du:δ≤1/100) (scale:B*δ=β) (temp:2000≤log β) (hot:10^34*B≤c*log c):
    let M:=⌊c/10000⌋₊
    ⌊c^2*log β/10^36⌋₊≤M*duration β δ ∧ 3*(1+100*B*exp (β/100+1))<c^2:=by
  intro M
  have cp:0<c:=by linarith only [big]
  have bp:0<β:=scale ▸ mul_pos bd dp
  have heat:1≤β:=by linarith only [temp,log_le_sub_one_of_pos bp]
  obtain ⟨_,_,kl,_⟩:=duration_bound dp du temp bp scale
  have mm:c/20000≤(M:ℝ):=by have low:=Nat.lt_floor_add_one (c/10000);change c/10000<(M:ℝ)+1 at low;linarith only [low,big]
  have kp:c*log β/10^32≤(duration β δ:ℝ):=by
    apply le_trans _ kl
    apply (le_div_iff₀ (by positivity)).mpr
    have e:=congrArg (fun t:ℝ=>t*log β) pitch
    nlinarith only [e,temp]
  have mult:=mul_le_mul mm kp (by positivity [show 0≤log β by linarith only [temp]]) (Nat.cast_nonneg M)
  have kl':c*log β/(2*10^31)≤(duration β δ:ℝ):=by
    apply le_trans _ kl;apply (le_div_iff₀ (by positivity)).mpr
    have e:=congrArg (fun t:ℝ=>t*log β) pitch;nlinarith only [e,temp]
  have product:=mul_le_mul mm kl' (by positivity [show 0≤log β by linarith only [temp]]) (Nat.cast_nonneg M)
  constructor
  · apply Nat.floor_le_of_le;rw [Nat.cast_mul]
    have pos:0≤c^2*log β:=mul_nonneg (sq_nonneg _) (by linarith only [temp])
    nlinarith only [product,pos]
  have sc:c*β=10^28*B:=by calc c*β=c*(B*δ):=by rw [scale]
                                  _=B*(c*δ):=by ring
                                  _=10^28*B:=by rw [pitch];ring
  have lg:10^6*β≤log c:=by apply (mul_le_mul_iff_right₀ cp).mp;nlinarith only [sc,hot]
  let E:=exp (log c/2)
  have ee:E*E=c:=by dsimp only [E];rw [←exp_add,show log c/2+log c/2=log c by ring,exp_log cp]
  have et:exp (β/100+1)≤E:=exp_le_exp.mpr (by linarith only [lg,heat])
  have cst:log c≤2*E:=by dsimp only [E];linarith only [add_one_le_exp (log c/2)]
  have bsmall:10^34*B≤2*(c*E):=by nlinarith only [hot,mul_le_mul_of_nonneg_left cst cp.le]
  have epos:0≤E:=(exp_pos _).le
  have cap:10^34*(B*exp (β/100+1))≤2*c^2:=by
    nlinarith only [mul_le_mul_of_nonneg_right bsmall epos,mul_le_mul_of_nonneg_left et bd.le,
      congrArg (fun t:ℝ=>c*t) ee]
  nlinarith only [cap,mul_self_le_mul_self (by norm_num : (0:ℝ)≤100) (show 100≤c by linarith only [big])]

end LogisticUniformCollision.Balanced.Wide

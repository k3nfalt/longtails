import LongTails.Proofs.SeparableLogisticRelay.WideThermalState

namespace LogisticUniformCollision.Balanced.Wide

open Real Replay

noncomputable def rampTime (B:ℝ):ℕ:=⌈5*log B⌉₊

lemma ramp_price {B δ β:ℝ} (bp:0<B) (dp:0≤δ) (sc:B*δ=β) (band:1000*β≤log B)
    (big:100≤log B): let J:=rampTime B
    5*log B≤(J:ℝ) ∧ (J:ℝ)≤6*log B ∧ ((J:ℝ)/B)≤1/100 ∧ (J:ℝ)*(100*δ*log B)≤1:=by
  intro J
  have lg:0≤log B:=by linarith only [big]
  have lo:5*log B≤(J:ℝ):=Nat.le_ceil _
  have near:(J:ℝ)<5*log B+1:=Nat.ceil_lt_add_one (by linarith only [lg])
  have hi:(J:ℝ)≤6*log B:=by linarith only [near,big]
  have sq:=pow_div_factorial_le_exp (log B) lg 4
  rw [exp_log bp] at sq;norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.reduceMul,Nat.cast_ofNat,Nat.cast_one] at sq
  have third:(log B)^3≤B:=by nlinarith only [sq,mul_le_mul_of_nonneg_right big (pow_nonneg lg 3),pow_nonneg lg 3]
  have bb:600*log B≤B:=by
    have p:=mul_self_le_mul_self (by norm_num:(0:ℝ)≤100) big
    nlinarith only [mul_le_mul_of_nonneg_right p lg,third,lg]
  refine ⟨lo,hi,(div_le_iff₀ bp).mpr (by linarith only [hi,bb]),?_⟩
  apply (mul_le_mul_iff_left₀ bp).mp
  have q:=mul_le_mul_of_nonneg_right hi (mul_nonneg (mul_nonneg (by norm_num:0≤(100:ℝ)) dp) lg)
  have b:=mul_le_mul_of_nonneg_right band (sq_nonneg (log B))
  nlinarith only [mul_le_mul_of_nonneg_left q bp.le,congrArg (fun z:ℝ=>z*(log B)^2) sc,b,third,bp]

lemma ramp_increment {B s δ x X Y V q z t r:ℝ} (bp:0<B) (dp:0≤δ) (du:δ≤1/100)
    (lg:100≤log B) (room:exp 100≤log B) (d:excess B Y≤log B/100)
    (sz:s≤6*log B) (pos:0≤r) (θ:0≤t) (z0:0≤z)
    (small:B*q≤exp 100 ∨ B*z≤exp 100) (a:|x|≤width B Y+s) (b:|X|≤width B V+s+1)
    (step:X=x+B*(q-z-t*r)) (energy:V≤Y+(B*δ)*z): V≤Y+100*δ*log B:=by
  have w:=next_width (B:=B) energy (mul_nonneg (mul_nonneg bp.le dp) z0)
  have e:width B Y≤log B:=by dsimp only [width];linarith only [lg,d]
  have m:B*z≤ exp 100+2*width B Y+2*s+1+2*((B*δ)*z):=by
    rcases small with h|h
    · nlinarith only [step,h,(abs_le.mp a).2,(abs_le.mp b).1,w,mul_nonneg bp.le (mul_nonneg θ pos)]
    · have g:0≤width B Y+s:=(abs_nonneg x).trans a
      nlinarith only [h,g,mul_nonneg (mul_nonneg bp.le dp) z0]
  have k:B*z≤100*log B:=by nlinarith only [m,e,sz,lg,room,mul_le_mul_of_nonneg_right du (mul_nonneg bp.le z0)]
  nlinarith only [energy,mul_le_mul_of_nonneg_left k dp]

lemma near_floor {B x Y a:ℝ} (bp:0<B) (aa:0≤a) (low:log B-100≤Y):
    B*R (exp Y) x≤exp 100 ∨ B*R (exp Y) (-a*x)≤exp 100:=by
  have k (v:ℝ) (pos:0≤v):B*R (exp Y) v≤exp 100:=by
    have l:=exp_le_exp.mpr (show log B≤100+Y by linarith only [low])
    rw [exp_log bp,exp_add] at l
    dsimp only [R];rw [mul_one_div,div_le_iff₀ (by positivity)]
    have c:=mul_le_mul_of_nonneg_left (one_le_exp pos) (exp_pos Y).le
    nlinarith only [l,mul_le_mul_of_nonneg_left c (exp_pos 100).le,exp_pos 100]
  by_cases q:0≤x
  · exact Or.inl (k _ q)
  · exact Or.inr (k _ (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr aa) (le_of_not_ge q)))

end LogisticUniformCollision.Balanced.Wide

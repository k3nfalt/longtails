import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
namespace LogisticUniformRelay
open Real Set
lemma reciprocal {u e:ℝ} (U:1≤u) (E:e∈Icc (1/4:ℝ) 4) :
    (1/(1+u*e))∈Icc (1/(5*u)) (4/u) :=by
  have up:0<u:=by linarith only [U]
  have pos:0<1+u*e:=by nlinarith only [mul_nonneg up.le (show 0≤e by linarith only [E.1])]
  constructor
  · apply one_div_le_one_div_of_le pos
    nlinarith only [mul_le_mul_of_nonneg_left E.2 up.le,U]
  · rw [div_le_div_iff₀ pos up];nlinarith only [mul_le_mul_of_nonneg_left E.1 up.le]
lemma exp_lower {w x:ℝ} (s:0≤w) :w+w*x≤w*Real.exp x:=by
  nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) s]
lemma exp_upper {x:ℝ} (xp:0≤x) (xu:x≤1/2):Real.exp x≤1+2*x:=by
  have b:=Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at b
  have q:=mul_le_mul_of_nonneg_right b (Real.exp_pos x).le
  rw [inv_mul_cancel₀ (Real.exp_pos x).ne'] at q
  have s:0<1-x:=by linarith only [xu]
  apply (mul_le_mul_iff_right₀ s).mp
  nlinarith only [q,mul_nonneg xp (show 0≤1-2*x by linarith only [xu])]
lemma increment {U q r β:ℝ} (u:1≤U) (b:β∈Icc (0:ℝ) (1/100)) (qr:q∈Icc (1/(5*U)) (4/U))
    (rp:0≤r) (rc:r≤1/(100*U)) :
    U*Real.exp (β*(q-4*r))-U∈Icc (β/10) (8*β) :=by
  have up:0<U:=by linarith only [u]
  have low:1/5≤U*q:=by nlinarith only [(div_le_iff₀ (show 0<5*U by positivity)).mp qr.1]
  have high:U*q≤4:=by nlinarith only [(le_div_iff₀ up).mp qr.2]
  have tiny:U*r≤1/100:=by nlinarith only [(le_div_iff₀ (show 0<100*U by positivity)).mp rc]
  have gain:1/10≤U*(q-4*r):=by nlinarith only [low,tiny]
  have positive:0≤q-4*r:=by by_contra! bad;nlinarith only [gain,mul_neg_of_pos_of_neg up bad]
  have qq: q≤4:=qr.2.trans ((div_le_iff₀ up).mpr (by linarith only [u]))
  have x:β*(q-4*r)≤1/2:=by nlinarith only [mul_le_mul b.2 qq (by linarith only [positive,rp]) (by norm_num : (0:ℝ)≤1/100),mul_nonneg b.1 rp]
  have step:=exp_upper (mul_nonneg b.1 positive) x
  exact ⟨by nlinarith only [exp_lower (x:=β*(q-4*r)) up.le,mul_le_mul_of_nonneg_left gain b.1],
     by nlinarith only [mul_le_mul_of_nonneg_left step up.le,mul_le_mul_of_nonneg_left high b.1,
       mul_nonneg (mul_nonneg b.1 up.le) rp]⟩
lemma return_band {U T β G h d:ℝ} (t:0≤T) (b:β∈Icc (0:ℝ) (1/100)) (s:U∈Icc (T/100) (4*T))
    (gain:G∈Icc (h*β*T/10) (8*h*β*T)) (h0:h∈Icc (9/10:ℝ) 1)
    (drop:d∈Icc (26/10:ℝ) (29/10)) :
    (U+G)*Real.exp (-(d*β))∈Icc (T/100) (4*T) :=by
  have βg:=mul_nonneg b.1 t
  have G0:0≤G:=by nlinarith only [gain.1,mul_nonneg (show 0≤h by linarith only [h0.1]) βg]
  have base:0≤U+G:=by linarith only [s.1,t,G0]
  have dlo:=Real.add_one_le_exp (-(d*β))
  have dpu:=mul_le_mul_of_nonneg_right drop.2 b.1
  have dlb:=mul_le_mul_of_nonneg_right drop.1 b.1
  have E0:0≤1-3*β:=by linarith only [b.2]
  have elo:1-3*β≤Real.exp (-(d*β)):=by linarith only [dlo,dpu,b.1]
  have hlo:=mul_le_mul_of_nonneg_right h0.1 βg
  have hw:=mul_le_mul_of_nonneg_right h0.2 βg
  have g0:9/100*β*T≤G:=by nlinarith only [gain.1,hlo]
  have hi:G≤8*β*T:=by nlinarith only [gain.2,hw]
  have lower:=mul_le_mul (show T/100+9/100*β*T≤U+G by linarith only [s.1,g0]) elo E0 base
  refine ⟨?_,?_⟩
  · nlinarith only [lower,mul_nonneg βg (show 0≤6-27*β by linarith only [b.2])]
  · rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have upper:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d*β)) (by linarith only [t]:0≤4*T)
    have ds:=mul_le_mul_of_nonneg_right dlb t
    nlinarith only [upper,ds,hi,s.2,βg]
end LogisticUniformRelay

import LongTails.Proofs.SeparableLogisticRelay.RelayTrancheHard
import LongTails.Proofs.SeparableLogisticWeightedHorizon
namespace LogisticUniformCollision.Param.Route
open Replay Set LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
lemma below {p:Params} (n:(p.n:ℕ)=3) (R:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (small:p.ε<Real.log 2)
    {B c H η:ℝ} (cg:c=(p.R/p.γ)^2) (scale:p.ε*H^2=1) (fine:2^512≤H)
    (bp:0<B) (cap:10^25*max B H≤c) (rate:3*B=η*p.R^2):
    ∃D:Instance p,∀t≤⌊c*H/10^12⌋₊,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  have temp:10^25*B≤c:=(mul_le_mul_of_nonneg_left (le_max_left B H) (by positivity)).trans cap
  have strong:10^25*H≤c:=(mul_le_mul_of_nonneg_left (le_max_right B H) (by positivity)).trans cap
  have Hbig:10^100≤H:=by
    calc
      (10:ℝ)^100≤((2:ℝ)^4)^100:=pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _=(2:ℝ)^400:=by rw [←pow_mul]
      _≤(2:ℝ)^512:=pow_le_pow_right₀ (by norm_num) (by decide)
      _≤H:=fine
  have hp:0<H:=by linarith only [Hbig]
  have cp:0<c:=by nlinarith only [strong,hp]
  have Cbig:(10:ℝ)^50≤c:=by nlinarith only [strong,Hbig]
  by_cases high:H≤B
  · have pow:Real.log (2^512:ℝ)≤Real.log B:=Real.log_le_log (by positivity) (fine.trans high)
    rw [Real.log_pow] at pow
    have ln2:=Real.log_two_gt_d9
    exact hard n R gp ep cg scale ((pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) (by decide:120≤512)).trans fine) high (by nlinarith only [high,Hbig])
      (by norm_num at pow;linarith only [pow,ln2]) temp rate
  let T:=⌊c*H/10^12⌋₊;let g:=p.γ/p.R
  have ν:(p.n:ℝ)=3:=by exact_mod_cast n
  have γ:p.R*g=p.γ:=by dsimp only [g];field_simp
  have exact:c*g^2=1:=by rw [cg];dsimp only [g];field_simp
  have gu:0<g:=div_pos gp R
  have g8:g≤1/8:=by
    by_contra! no
    have sq:=sq_lt_sq₀ (by norm_num:(0:ℝ)≤1/8) gu.le |>.mpr no
    nlinarith only [mul_lt_mul_of_pos_left sq cp,exact,Cbig]
  have t:(T:ℝ)≤c*H/10^12:=Nat.floor_le (by positivity)
  have t0:1≤T:=by
    apply (Nat.le_floor_iff (by positivity)).mpr
    norm_num
    nlinarith only [mul_le_mul Cbig Hbig (by positivity) cp.le]
  have eps:48*p.ε≤1:=by
    nlinarith only [mul_le_mul_of_nonneg_left (show (48:ℝ)≤H^2 by nlinarith only [Hbig,mul_self_le_mul_self (by norm_num:(0:ℝ)≤10^100) Hbig]) ep.le,scale]
  have ht:(T:ℝ)+1≤(1+c)^2:=by
    have hc:H≤c:=by nlinarith only [strong,Hbig]
    nlinarith only [t,mul_le_mul_of_nonneg_left hc cp.le,cp,sq_nonneg c]
  have rlog:Real.log ((T:ℝ)+1)≤c/100:=by
    have a:=Real.log_le_log (by positivity:0<(T:ℝ)+1) ht
    rw [Real.log_pow] at a
    have l:=Real.log_le_sub_one_of_pos (div_pos (show 0<1+c by linarith only [cp]) (by norm_num:(0:ℝ)<10^5))
    rw [Real.log_div (by linarith only [cp]) (by norm_num),Real.log_pow] at l
    norm_num only [Nat.cast_ofNat] at a l
    have cc:(100000:ℝ)≤c:=(by norm_num:(100000:ℝ)≤10^50).trans Cbig
    linarith only [a,l,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10),cc]
  have room:16*(6+Real.log ((T:ℝ)+1))*g^2≤2:=by
    apply (mul_le_mul_iff_right₀ cp).mp
    nlinarith only [congrArg (fun z:ℝ=>z*(16*(6+Real.log ((T:ℝ)+1)))) exact,rlog,Cbig]
  have budget:((p.n:ℝ)*p.ε)*(T:ℝ)*(B*g^2)≤1/4096:=by
    rw [ν]
    have m:=mul_le_mul_of_nonneg_left t (show 0≤p.ε*(B*g^2) by positivity)
    have s:=mul_le_mul_of_nonneg_left (le_of_not_ge high) (show 0≤p.ε*H by positivity)
    nlinarith only [m,s,scale,congrArg (fun z:ℝ=>z*(p.ε*H*B)) exact]
  obtain ⟨D,live⟩:=SeparableLogisticShortStep.hard (by decide:0<(2:ℕ)) (by omega:2+1=(p.n:ℕ)) gu g8 R γ bp ep small (by rw [ν];linarith only [eps]) T t0 room budget
  have eq:B*(p.n:ℝ)/p.R^2=η:=by rw [ν,div_eq_iff (by positivity:p.R^2≠0)];linarith only [rate]
  rw [eq] at live;exact ⟨D,live⟩
end LogisticUniformCollision.Param.Route

import Mathlib.Tactic
namespace LogisticUniformRelay
lemma compensate {K δ B ρ d u D U:ℝ} (k:1≤K) (b:8*K≤B) (pos:0≤δ) (small:K*δ≤1/4)
    (pp:0≤ρ) (dp:0≤d) (up:0≤U)
    (slow:D≤(1+K*δ)*d+(K*δ/B)*U+K*δ*ρ) (fast:u≤K*(d+ρ)+(K/B)*U) :
    D+ρ-4*(K*δ/B)*U≤(1+4*(K*δ))*(d+ρ-4*(K*δ/B)*u) :=by
  let a:=K/B;let x:=K*δ;let p:=4*(x/B);let L:=1+4*x
  have bp:0<B:=by linarith only [k,b]
  have kp:0≤K:=by linarith only [k]
  have xp:0≤x:=mul_nonneg kp pos
  have pp':0≤p:=by dsimp only [p];positivity
  have Lp:0≤L:=by dsimp only [L];linarith only [xp]
  have Lu:L≤2:=by dsimp only [L,x] at *;linarith only [small]
  have y:0≤a:=div_nonneg kp bp.le
  have a8:a≤1/8:=(div_le_iff₀ bp).mpr (by linarith only [b])
  have capK:L*p*K≤x:=by
    have eq:L*p*K=L*(4*a)*x:=by dsimp [p,a];ring
    rw [eq]
    have k0:=mul_le_mul Lu (show 4*a≤1/2 by linarith only [a8]) (by positivity) (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right k0 xp]
  have capU:L*p*a≤p/2 :=by
    have prod:=mul_le_mul Lu a8 y (by norm_num : 0≤(2:ℝ))
    nlinarith only [mul_le_mul_of_nonneg_right prod pp',pp']
  have infl:=mul_le_mul_of_nonneg_left fast (mul_nonneg Lp pp')
  change D≤(1+x)*d+(x/B)*U+x*ρ at slow
  change D+ρ-p*U≤L*(d+ρ-p*u)
  have t:=mul_le_mul_of_nonneg_right capK (add_nonneg dp pp)
  have h:=mul_le_mul_of_nonneg_right capU up
  have eq:p/4=(x/B):=by dsimp only [p];ring
  change u≤K*(d+ρ)+a*U at fast
  change L*p*u≤L*p*(K*(d+ρ)+a*U) at infl
  rw [←eq] at slow;dsimp only [L] at *
  nlinarith only [infl,t,h,slow,mul_nonneg xp dp,mul_nonneg xp pp,mul_nonneg pp' up]
lemma distortion {K δ B ρ:ℝ} (k:1≤K) (b:8*K≤B) (pos:0≤δ) (small:K*δ≤1/4)
    (pp:0≤ρ) (d u:ℕ→ℝ) (dp:∀i,0≤d i) (up:∀i,0≤u i) (T:ℕ)
    (slow:∀ i<T,d (i+1)≤(1+K*δ)*d i+(K*δ/B)*u (i+1)+K*δ*ρ)
    (fast:∀ i<T,u i≤K*(d i+ρ)+(K/B)*u (i+1)):
    d T≤(1+4*(K*δ))^T*(d 0+ρ)+4*(K*δ/B)*u T :=by
  let s:=4*(K*δ/B);let L:=1+4*(K*δ)
  have kp:0≤K:=by linarith only [k]
  have bp:0<B:=by linarith only [b,k]
  have sp:0≤s:=by dsimp only [s];positivity
  have lp:0≤L:=by dsimp only [L];positivity
  have h (i:ℕ) (le:i≤T):d i+ρ-s*u i≤L^i*(d 0+ρ):=by
    induction i with
    | zero=>simpa using (sub_le_self (d 0+ρ) (mul_nonneg sp (up 0)))
    | succ i ih=>
      have j:i<T:=by omega
      have inc:=compensate k b pos small pp (dp i) (up (i+1)) (slow i j) (fast i j)
      have bound:= mul_le_mul_of_nonneg_left (ih j.le) lp
      change _≤L*(d i+ρ-s*u i) at inc
      rw [pow_succ];nlinarith only [inc,bound]
  have p:=h T le_rfl
  change d T≤L^T*(d 0+ρ)+s*u T
  linarith only [p,pp]
end LogisticUniformRelay

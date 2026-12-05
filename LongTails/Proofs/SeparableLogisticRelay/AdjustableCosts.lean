import LongTails.Proofs.SeparableLogisticRelay.AdjustableLanding
import Mathlib.Analysis.Complex.ExponentialBounds
namespace LogisticUniformCollision.Adjustable
open Real Set
lemma costs {H B δ:ℝ} {m j:ℕ} (hp:100≤H) (bp:1000≤B) (large:1000*log H≤B*δ)
    (maxB:B≤H^3) (length:(j:ℝ)≤H^2) (length':(m:ℝ)≤H^2) :
    let U:=exp (-(B*(δ/8)))
    let E:=3*(j:ℝ)*exp (-(B*(δ/4)))
    let P:=penalty B δ E
    E≤δ/4 ∧ P≤δ/8 ∧ 3*(m:ℝ)*U≤δ/8 ∧ P+3*(m:ℝ)*U≤1/(1000*B):=by
  intro U E P
  have pos:0<H:=by linarith only [hp]
  have posB:0<B:=by linarith only [bp]
  have l:1≤log H:=(le_log_iff_exp_le pos).mpr (by linarith only [exp_one_lt_three,hp])
  have heat:1000≤B*δ:=by linarith only [large,l]
  have dp:0<δ:=pos_of_mul_pos_right (by linarith only [heat] : 0<B*δ) posB.le
  have nonneg:0≤U:=(exp_pos _).le
  have one:1≤H:=by linarith only [hp]
  have bound:U≤1/H^30:=by
    change exp _≤1/H^30
    rw [one_div,←exp_log (pow_pos pos 30),log_pow,←exp_neg]
    norm_num only [Nat.cast_ofNat];apply exp_le_exp.mpr;nlinarith only [large,l]
  have bb:exp (-(B*(δ/4)))≤U:=exp_le_exp.mpr (by nlinarith only [heat])
  have eu:E≤3*H^2*U:=by
    apply mul_le_mul (by linarith only [length]) bb (exp_pos _).le (by positivity)
  have epos:0≤E:=by dsimp only [E];positivity
  have x:1+3*B≤4*H^3:=by nlinarith only [maxB,bp]
  have x0:0≤1+3*B:=by linarith only [bp]
  have h2:1≤H^2:=one_le_pow₀ one
  have h5:1≤H^5:=one_le_pow₀ one
  have ue:0≤3*H^2*U:=by positivity
  have first:(1+3*B)*E+3*U≤15*H^5*U:=by
    nlinarith only [mul_le_mul x eu epos (by positivity),mul_le_mul_of_nonneg_right h5 nonneg]
  have sec:P≤63*H^8*U:=by
    change (1+3*B)*((1+3*B)*E+3*U)+3*U≤_
    nlinarith only [mul_le_mul x first (by positivity) (by positivity),mul_le_mul_of_nonneg_right (one_le_pow₀ one (n:=8)) nonneg]
  have ord:3*(m:ℝ)*U≤3*H^8*U:=by
    nlinarith only [mul_le_mul_of_nonneg_right (length'.trans (pow_le_pow_right₀ one (by norm_num : 2≤8))) nonneg]
  have pq:0≤P:=by dsimp only [P,penalty];positivity
  have cutoff:66*H^8*U≤1/(1000*B):=by
    rw [le_div_iff₀ (by positivity : 0<1000*B)]
    have cap':U*H^30≤1:=(le_div_iff₀ (pow_pos pos 30)).mp bound
    have reserve:66000≤H^19:=by
      have s:=mul_self_le_mul_self (by norm_num : (0:ℝ)≤100) hp
      have s':=mul_le_mul s hp (by norm_num) (by positivity)
      nlinarith only [s',pow_le_pow_right₀ one (by norm_num : 3≤19)]
    nlinarith only [mul_le_mul_of_nonneg_right maxB (show 0≤66000*H^8*U by positivity),
      mul_le_mul_of_nonneg_right reserve (show 0≤H^11*U by positivity),cap']
  have small:1/(1000*B)≤δ/8:=(div_le_iff₀ (by positivity)).mpr (by nlinarith only [heat])
  have all:P+3*(m:ℝ)*U≤1/(1000*B):=by linarith only [sec,ord,cutoff]
  refine ⟨?_,by linarith only [all,small,mul_nonneg (Nat.cast_nonneg m (α:=ℝ)) nonneg],
    by linarith only [all,small,pq],all⟩
  have h28:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by norm_num : 2≤8)) nonneg
  nlinarith only [eu,cutoff,small,h28,mul_nonneg (pow_nonneg pos.le 8) nonneg,dp]
end LogisticUniformCollision.Adjustable

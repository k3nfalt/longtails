import LongTails.Proofs.SeparableLogisticNestedPair.TwoPrice
import LongTails.Proofs.SeparableLogisticCoarseInstance

namespace LongTails.Proofs.SeparableLogisticNestedPair
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution (stoppedStep)
noncomputable section

lemma paddedPrecision {p:Params} (hn:5<(p.n:ℕ)) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (eu:p.ε≤1/4)
    {c:ℝ} (price:(p.R/p.γ)^2=c) (η:ℝ) (pos:0<η) (T:ℕ) (tp:0<T) :
    let v:=min (c/2) ((c/(10^52*p.ε*(1+Real.log c)))^(1/(8:ℝ)))
    (10:ℝ)^100≤v → T≤⌊v^3/10^22⌋₊ → ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  intro v large cap
  have vp:0<v:=by linarith only [large]
  have v1:1≤v:=by linarith only [large]
  have room:v≤c/2:=min_le_left ..
  have cv:v≤c:=by linarith only [room,v1]
  have cp:0<c:=vp.trans_le cv
  let L:=1+Real.log c
  have lp:1≤L:=by dsimp only [L];linarith only [Real.log_nonneg (v1.trans cv)]
  let X:=c/(10^52*p.ε*L)
  have den:0<(10:ℝ)^52*p.ε*L:=by positivity [show 0<L from zero_lt_one.trans_le lp]
  have xp:0<X:=div_pos cp den
  have xu:v≤X^(1/(8:ℝ)):=min_le_right ..
  have powX:(X^(1/(8:ℝ)))^8=X:=by rw [one_div];exact Real.rpow_inv_natCast_pow xp.le (by decide : (8:ℕ)≠0)
  have hi:=mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ vp.le xu 8).trans_eq powX) den.le
  have hfix:X*(10^52*p.ε*L)=c:=div_mul_cancel₀ _ den.ne'
  have bound:10^52*p.ε*v^8*L≤c:=by nlinarith only [hi,hfix]
  by_cases risk:p.ε*v^4≤1/32
  · apply twoPrice hn rp gp ep price large room risk _ η pos T tp cap
    have q:=Real.log_le_log vp cv
    exact (mul_le_mul_of_nonneg_left (by dsimp only [L];linarith only [q] : 1+Real.log v≤L)
      (by positivity : 0≤10^52*p.ε*v^8)).trans bound
  · have v8:p.ε*v^8≤c:=by
      have u:10^52*p.ε*v^8≤c:=(le_mul_of_one_le_right (by positivity) lp).trans bound
      nlinarith only [u,mul_nonneg ep.le (pow_nonneg vp.le 8)]
    have e:v^4/32≤c:=by
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge risk) (pow_nonneg vp.le 4),v8]
    have v3:v^3≤32*c:=(pow_le_pow_right₀ v1 (show 3≤4 by decide)).trans (by linarith only [e])
    have cr:8≤p.R/p.γ:=by
      by_contra! ng
      have z:=pow_le_pow_left₀ (div_nonneg rp.le gp.le) ng.le 2
      nlinarith only [z,price,cv,large]
    have g:p.γ/p.R≤1/8:=by
      rw [div_le_div_iff₀ rp (by norm_num)]
      linarith only [(le_div_iff₀ gp).mp cr]
    apply SeparableLogisticCoarseInstance.exists_coarse p (by omega) gp rp g (by linarith only [eu,Real.log_two_gt_d9])
      ep η pos T
    rw [price]
    apply ((Nat.cast_le.mpr cap).trans (Nat.floor_le (by positivity : 0≤v^3/10^22))).trans
    nlinarith only [v3,mul_le_mul_of_nonneg_right (by linarith only [eu,Real.log_two_gt_d9] :
      1/4≤Real.log 2-p.ε) cp.le,cp]
lemma atPrecision {p:Params} (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (small:p.ε<Real.log 2)
    (η:ℝ) (pos:0<η) (T:ℕ) (tp:0<T) :
    let c:=(p.R/p.γ)^2
    let E:=p.ε*(1+Real.log c)
    T ≤ (if (p.n:ℕ)=5 then
      let v:=min c ((1/(10^60*c^2*E))^(1/(5:ℝ)))
      if 10^100≤v then ⌊c*v^2/10^22⌋₊ else 0
    else if 5<(p.n:ℕ) ∧ p.ε≤1/4 then
      let v:=min (c/2) ((c/(10^52*E))^(1/(8:ℝ)))
      if 10^100≤v then ⌊v^3/10^22⌋₊ else 0
    else 0) → ∃I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  intro c E paid
  split at paid
  next hn =>
    dsimp only at paid
    split at paid
    next large =>
      have den:(10:ℝ)^60*c^2*E=10^60*p.ε*c^2*(1+Real.log c):=by dsimp only [E];ring
      rw [den] at paid large
      obtain ⟨D,miss⟩:=fivePrecision hn rp gp ep small η pos T tp large paid
      exact ⟨D,miss T le_rfl⟩
    next _=> omega
  next _ =>
    split at paid
    next ok =>
      dsimp only at paid
      split at paid
      next large =>
        have den:(10:ℝ)^52*E=10^52*p.ε*(1+Real.log c):=by dsimp only [E];ring
        rw [den] at paid large
        exact paddedPrecision ok.1 rp gp ep ok.2 rfl η pos T tp large paid
      next _=> omega
    next _=> omega

end
end LongTails.Proofs.SeparableLogisticNestedPair

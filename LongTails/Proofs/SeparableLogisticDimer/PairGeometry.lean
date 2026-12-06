import LongTails.Proofs.SeparableLogisticRepeatedBudget
open Real
namespace LongTails.Proofs.SeparableLogisticDimer.Pair
noncomputable section

lemma geometry {c k:ℝ}(cm:16/5≤c)(nk:23≤k):
    let b:=k*(c-1)-4
    let s:=4*k/(b+sqrt (b^2-16*c))
    4*sqrt c≤b ∧ 0<s ∧ s≤999/1000:=by
  intro b s
  have cp:0<c:=by linarith only [cm]
  have kp:0<k:=by linarith only [nk]
  have kb: (23:ℝ)*c-27≤b:=by
    dsimp only [b];nlinarith only [mul_nonneg (show 0≤k-23 by linarith only [nk]) (show 0≤c-1 by linarith only [cm])]
  have cfs:sqrt c≤c:=le_trans (Real.sqrt_le_sqrt (show c≤c^2 by nlinarith only [cm,sq_nonneg (c-1)])) (by rw [Real.sqrt_sq cp.le])
  have fit:4*sqrt c≤b:=by linarith only [cfs,cm,kb]
  have bp:0<b:=by linarith only [cm,kb]
  have disc:0≤b^2-16*c:=by nlinarith only [pow_le_pow_left₀ (mul_nonneg (by norm_num:0≤(4:ℝ)) (sqrt_nonneg c)) fit 2,Real.sq_sqrt cp.le]
  have den:0<b+sqrt (b^2-16*c):=add_pos_of_pos_of_nonneg bp (sqrt_nonneg _)
  refine ⟨fit,div_pos (by positivity) den,?_⟩
  change 4*k/(b+sqrt (b^2-16*c))≤999/1000
  rw [div_le_iff₀ den]
  let u:ℝ:=999/1000
  have up:0<u:=by norm_num [u]
  suffices target:4*k-u*b≤u*sqrt (b^2-16*c) by change 4*k≤u*(b+_);linarith only [target]
  have shift:0≤k-23:=by linarith only [nk]
  have cshift:0≤c-16/5:=by linarith only [cm]
  have disc2:(4*k-u*b)^2≤u^2*(b^2-16*c):=by
    dsimp only [b,u]
    nlinarith only [mul_nonneg cshift (sq_nonneg (k-23)),mul_nonneg cshift shift,
      cshift,shift,sq_nonneg (k-23)]
  have pos:=mul_nonneg up.le (sqrt_nonneg (b^2-16*c))
  have bound:(4*k-u*b)^2≤(u*sqrt (b^2-16*c))^2:=by rwa [mul_pow,Real.sq_sqrt disc]
  exact le_of_pow_le_pow_left₀ (by decide : 2≠0) pos bound

lemma geometrySix {c k:ℝ}(cm:6≤c)(nk:3≤k):
    let b:=k*(c-1)-4
    let s:=4*k/(b+sqrt (b^2-16*c))
    4*sqrt c≤b ∧ 0<s ∧ s≤999/1000:=by
  intro b s
  have cp:0<c:=by linarith only [cm]
  have kp:0<k:=by linarith only [nk]
  have kb: (3:ℝ)*c-7≤b:=by
    dsimp only [b];nlinarith only [mul_nonneg (show 0≤k-3 by linarith only [nk]) (show 0≤c-1 by linarith only [cm])]
  have cfs:sqrt c≤c:=le_trans (Real.sqrt_le_sqrt (show c≤c^2 by nlinarith only [cm,sq_nonneg (c-1)])) (by rw [Real.sqrt_sq cp.le])
  have fit:4*sqrt c≤b:=by nlinarith only [cm,kb,sq_nonneg (sqrt c-2),sq_sqrt cp.le]
  have bp:0<b:=by linarith only [cm,kb]
  have disc:0≤b^2-16*c:=by nlinarith only [pow_le_pow_left₀ (mul_nonneg (by norm_num:0≤(4:ℝ)) (sqrt_nonneg c)) fit 2,Real.sq_sqrt cp.le]
  have den:0<b+sqrt (b^2-16*c):=add_pos_of_pos_of_nonneg bp (sqrt_nonneg _)
  refine ⟨fit,div_pos (by positivity) den,?_⟩
  change 4*k/(b+sqrt (b^2-16*c))≤999/1000
  rw [div_le_iff₀ den]
  let u:ℝ:=999/1000
  have up:0<u:=by norm_num [u]
  suffices target:4*k-u*b≤u*sqrt (b^2-16*c) by change 4*k≤u*(b+_);linarith only [target]
  have shift:0≤k-3:=by linarith only [nk]
  have cshift:0≤c-6:=by linarith only [cm]
  have disc2:(4*k-u*b)^2≤u^2*(b^2-16*c):=by
    dsimp only [b,u]
    nlinarith only [mul_nonneg cshift (sq_nonneg (k-3)),mul_nonneg cshift shift,
      cshift,shift,sq_nonneg (k-3)]
  have pos:=mul_nonneg up.le (sqrt_nonneg (b^2-16*c))
  have bound:(4*k-u*b)^2≤(u*sqrt (b^2-16*c))^2:=by rwa [mul_pow,Real.sq_sqrt disc]
  exact le_of_pow_le_pow_left₀ (by decide : 2≠0) pos bound
end
end LongTails.Proofs.SeparableLogisticDimer.Pair

import LongTails.Proofs.SeparableLogisticHotBudget
open Real
namespace LongTails.Proofs.SeparableLogisticRepeatedRank.OneHelper

noncomputable def critical (n:ℝ):ℝ:=
  let r:=n-1
  let u:=2*(⌈sqrt n/2⌉₊:ℝ)+1
  r+(u-2)*(u+r)^2/(2*r)

lemma oneHelper {n r:ℝ}(n5:5≤n)(rr:r=n-1):
    let J:=⌈sqrt (1+r)/2⌉₊
    let u:=2*(J:ℝ)+1
    let C:=r+(u-2)*(u+r)^2/(2*r)
    2≤u ∧ u^2≤9*n ∧ 0≤C ∧ C≤50*n*sqrt n:=by
  intro J u C
  have np:0<n:=by linarith only [n5]
  have rp:0<r:=by linarith only [rr,n5]
  have id:1+r=n:=by linarith only [rr]
  have h:=sq_sqrt np.le
  have v:=sqrt_nonneg n
  have root:2≤sqrt n:=by nlinarith only [h,v,n5,sq_nonneg (sqrt n-2),mul_nonneg (by linarith only [n5]:0≤n-4) (by norm_num:0≤(1:ℝ))]
  have j:((J:ℕ):ℝ)≤sqrt n/2+1:=by dsimp only [J];rw [id];exact (Nat.ceil_lt_add_one (by positivity)).le
  have up:u≤3*sqrt n:=by dsimp only [u];linarith only [j,root]
  have u2:2≤u:=by
    have ge:=Nat.le_ceil (sqrt n/2)
    dsimp only [J,u];rw [id];linarith only [ge,root]
  have us:=pow_le_pow_left₀ (by linarith only [u2]:0≤u) up 2
  have base:sqrt n≤n:=by nlinarith only [h,root,mul_nonneg v (by linarith only [root]:0≤sqrt n-1)]
  have n4:u+r≤4*n:=by linarith only [base,up,rr]
  have sq:=pow_le_pow_left₀ (by linarith only [u2,rp]:0≤u+r) n4 2
  have mul:=mul_le_mul (show u-2≤3*sqrt n by linarith only [up]) sq (sq_nonneg _) (mul_nonneg (by norm_num) v)
  have div:(u-2)*(u+r)^2/(2*r)≤48*n*sqrt n:=by
    apply (div_le_iff₀ (by positivity)).mpr
    have comp:=mul_le_mul_of_nonneg_left (show n≤2*r by linarith only [rr,n5]) (show 0≤48*n*sqrt n by positivity)
    nlinarith only [mul,comp]
  refine ⟨u2,by nlinarith only [us,h],?_,?_⟩
  · dsimp only [C];exact add_nonneg rp.le (div_nonneg (mul_nonneg (sub_nonneg.mpr u2) (sq_nonneg _)) (by positivity))
  · dsimp only [C]
    nlinarith only [div,rr,np.le,mul_le_mul_of_nonneg_left root np.le]

lemma thresholdSize {n:ℝ} (nr:5≤n): n≤critical n ∧ critical n≤50*n*sqrt n:=by
  let r:=n-1
  let J:=⌈sqrt (1+r)/2⌉₊
  let u:=2*(J:ℝ)+1
  let C:=r+(u-2)*(u+r)^2/(2*r)
  have rp:0<r:=by dsimp only [r];linarith only [nr]
  have id:C=critical n:=by dsimp only [C,u,J,critical,r];rw [show 1+(n-1)=n by ring]
  have g:=oneHelper nr (r:=r) rfl
  change 2≤u ∧ u^2≤9*n ∧ 0≤C ∧ C≤50*n*sqrt n at g
  have j1:1≤J:=by apply Nat.ceil_pos.mpr;positivity
  have u3:3≤u:=by dsimp only [u];exact_mod_cast (show 3≤2*J+1 by omega)
  have low:1≤(u-2)*(u+r)^2/(2*r):=by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (show 1≤u-2 by linarith only [u3]) (sq_nonneg (u+r)),sq_nonneg (u+r-1),rp.le,u3]
  rw [←id]
  exact ⟨by dsimp only [C,r] at low ⊢;linarith only [low],g.2.2.2⟩

end LongTails.Proofs.SeparableLogisticRepeatedRank.OneHelper

import LongTails.Proofs.SeparableLogisticGroupWide

namespace LongTails.Proofs.SeparableLogisticGroupBudget

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticGroupRate

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (acc : (p.n:ℝ)*p.ε≤1)
    (r : ℕ) (rn : 0<r) (large : 2^30*((r:ℝ)+2)^4≤p.n) (cl : 1≤(p.R/p.γ)^2) (near : (p.R/p.γ)^2≤((r:ℝ)+2)+2)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let k:ℝ:=r+2
    let C:=k+n^2/((n-k)^2-k)
    let L:=Real.log (2/p.ε)
    let X:=L/Real.log (4/max p.ε (c-C))
    let N:=⌈16*c*n+(2^25*L)^r+(2^25*X)^(r+1)⌉₊
    0<combined p r ∧ ∀ (s : (gd p (combined p r)).Seed) (ξ : (j : ℕ) → O.Seed j),
      loss D.val (execute O (gd p (combined p r)) (fun _=>N) s ξ)≤p.ε := by
  intro n c k C L X N
  let Y:=Real.log (4*(c+1)/p.ε)
  let q:=max p.ε (c-C)
  let A:=32*(1+Y)
  let B:=2048*(1+Y/Real.log (4/q))
  let w:=1+Real.log (4*(c+1))
  have kn : 2≤k := by dsimp only [k];linarith only [Nat.cast_nonneg (α:=ℝ) r]
  change c≤k+2 at near
  change 1≤c at cl
  change 2^30*k^4≤n at large
  change n*p.ε≤1 at acc
  have nk : k≤k^4 := by nlinarith only [sq_nonneg (k^2-1),mul_le_mul_of_nonneg_right kn (by linarith only [kn] : 0≤k),kn]
  have nc : c+1≤n := by nlinarith only [near,nk,kn,large]
  have n1 : 1≤n := by linarith only [nc,cl]
  have eu : p.ε≤1 := by nlinarith only [acc,mul_le_mul_of_nonneg_right n1 hε.le]
  have y2 : Y≤2*L := by
    have cmp : 4*(c+1)/p.ε≤(2/p.ε)^2 := by
      rw [div_pow,div_le_div_iff₀ hε (sq_pos_of_pos hε)]
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right nc hε.le) hε.le,mul_le_mul_of_nonneg_right acc hε.le]
    have posc : 0<c+1 := by linarith only [cl]
    have hh:=Real.log_le_log (by positivity : 0<4*(c+1)/p.ε) cmp
    rwa [Real.log_pow,Nat.cast_ofNat] at hh
  obtain ⟨qp,qu,_,_⟩:=SeparableLogisticGroupLogs.shifts kn large hε eu near
  change 0<q at qp
  change q≤1 at qu
  have den : 0<Real.log (4/q) := Real.log_pos ((lt_div_iff₀ qp).mpr (by linarith only [qu]))
  have lp : 1/2≤L := by
    have t:=Real.log_le_log zero_lt_two (show 2≤2/p.ε from (le_div_iff₀ hε).mpr (by linarith only [eu]))
    linarith only [t,Real.log_two_gt_d9]
  have lower : 1/2≤X := by
    have cmp : 4/q≤(2/p.ε)^2 := by
      rw [div_pow,div_le_div_iff₀ qp (sq_pos_of_pos hε)]
      nlinarith only [le_max_left p.ε (c-C),mul_le_mul_of_nonneg_right eu hε.le]
    have hh:=Real.log_le_log (by positivity : 0<4/q) cmp
    rw [Real.log_pow,Nat.cast_ofNat] at hh
    apply (le_div_iff₀ den).mpr;linarith only [hh]
  have a : A≤128*L := by dsimp only [A];linarith only [lp,y2]
  have b : B≤8192*X := by
    change 2048*(1+Y/Real.log (4/q))≤_
    have h:=div_le_div_of_nonneg_right y2 den.le
    rw [mul_div_assoc] at h
    change _≤2*X at h
    linarith only [h,lower]
  have yp : 0≤Y := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [eu,cl]))
  have an : 0≤A := by dsimp only [A];positivity
  have bn : 0≤B := by dsimp only [B];positivity
  have wp : 0≤w := by dsimp only [w];linarith only [Real.log_nonneg (by linarith only [cl] : 1≤4*(c+1))]
  have r1 : (1:ℝ)≤r := by exact_mod_cast rn
  have wprice : 128*w≤4096^r := by
    have grow (j : ℕ) : (j:ℝ)+1≤(2:ℝ)^j := by
      induction j with
      | zero => norm_num
      | succ j ih => rw [pow_succ,Nat.cast_succ];nlinarith only [ih,one_le_pow₀ (n:=j) (by norm_num : (1:ℝ)≤2)]
    have z : (r:ℝ)≤2^(r-1) := by obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt rn);simpa only [Nat.succ_sub_one,Nat.cast_succ] using grow j
    have pow : (2:ℝ)^(r-1)≤4096^(r-1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have now : (4096:ℝ)^r=4096^(r-1)*4096 := by rw [←pow_succ,Nat.sub_add_cancel rn]
    have lg:=Real.log_le_sub_one_of_pos (by linarith only [cl] : 0<4*(c+1))
    change _≤k+2 at near
    dsimp only [w,k] at near ⊢
    linarith only [lg,near,r1,z,pow,now]
  have wz : 128*w≤4096^(r+1) := wprice.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have ax : 128*w*A^r≤(2^25*L)^r := by
    have c:=mul_le_mul wprice (pow_le_pow_left₀ an a r) (pow_nonneg an r) (by positivity)
    rw [←mul_pow] at c
    apply c.trans (pow_le_pow_left₀ (by positivity) _ r)
    nlinarith only [lp]
  have bx : 128*w*B^(r+1)≤(2^25*X)^(r+1) := by
    have c:=mul_le_mul wz (pow_le_pow_left₀ bn b (r+1)) (pow_nonneg bn _) (by positivity)
    rw [←mul_pow] at c;convert c using 1; ring
  obtain ⟨pos,hit⟩:=SeparableLogisticGroupWide.upper D hγ hε acc r rn large near O hO
  refine ⟨pos,fun s ξ=>?_⟩
  have z:=hit s ξ
  rw [execute_stopped p D (combined p r) O hO] at z ⊢
  refine SeparableLogisticAccuracyRange.stopped_later _ _ (Nat.ceil_le_ceil ?_) z
  change 8*(c+1)*n+128*w*(A^r+B^(r+1))≤16*c*n+(2^25*L)^r+(2^25*X)^(r+1)
  nlinarith only [ax,bx,mul_le_mul_of_nonneg_right cl (show 0≤n by linarith only [n1])]

end LongTails.Proofs.SeparableLogisticGroupBudget

import LongTails.Proofs.SeparableLogisticThreeSampleHot

namespace LongTails.Proofs.SeparableLogisticCoreDepth

lemma profile {c ε X : ℝ} (ep : 0<ε) (small : ε<1) (xp : 0<X) (xc : X≤c) (xε : X≤1/ε) {T : ℕ} (tp : 0<T)
    (price : (T:ℝ)≤X^2/Real.exp 38000) :
    let L:=Real.log (1/ε)
    let u:=X/Real.exp 18000
    let V:=2*Real.log u+Real.log L+17000
    19000≤L ∧ 10^9≤u ∧ u+1≤c ∧ 16384≤V ∧
      2*Real.log u+Real.log 16384+Real.log V+240+16384/256≤V ∧
      SeparableLogisticThreeSampleModerate.cutoff u 16384 V≤X*L/384 ∧
      6*u*(2*ε)<Real.exp (-(16384:ℝ)/256) ∧ (T:ℝ)≤u^2*16384/2^40 := by
  intro L u V
  have lp : 0<L := Real.log_pos ((one_lt_div ep).mpr small)
  have one : (1:ℝ)≤T := by exact_mod_cast tp
  have threshold : Real.exp 19000≤X := by
    apply (sq_le_sq₀ (Real.exp_pos _).le xp.le).mp
    rw [←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat,show (2:ℝ)*19000=38000 by norm_num]
    have b := (le_div_iff₀ (Real.exp_pos _)).mp (one.trans price)
    simpa only [one_mul] using b
  have large := Real.log_le_log (Real.exp_pos 19000) (threshold.trans xε)
  rw [Real.log_exp] at large
  change 19000≤L at large
  have e18 := Real.exp_pos (18000:ℝ)
  have up : 0<u := div_pos xp e18
  have enorm : Real.exp 1000≤u := by
    apply (le_div_iff₀ e18).mpr
    rwa [←Real.exp_add,show (1000:ℝ)+18000=19000 by norm_num]
  have billion : (10:ℝ)^9≤Real.exp 1000 := by
    have h := Real.exp_le_exp.mpr (by norm_num : (30:ℝ)≤1000)
    have r := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) Real.exp_one_gt_two.le 30
    rw [←Real.exp_nat_mul] at r
    norm_num only [Nat.cast_ofNat,mul_one] at r
    linarith only [r,h]
  have ub := billion.trans enorm
  have xu : u*Real.exp 18000=X := div_mul_cancel₀ _ e18.ne'
  have ebd : 2≤Real.exp 18000 := by linarith only [Real.add_one_le_exp (18000:ℝ)]
  have uc : u+1≤c := by nlinarith only [mul_le_mul_of_nonneg_left ebd up.le,xu,xc,ub]
  have u1 : 1≤u := by linarith only [ub]
  have logu := Real.log_nonneg u1
  have uX : u≤X := by nlinarith only [mul_le_mul_of_nonneg_left ebd up.le,xu,up]
  have logHi := Real.log_le_log up (uX.trans xε)
  change Real.log u≤L at logHi
  have logL := Real.log_nonneg (show 1≤L by linarith only [large])
  have vd : 16384≤V := by dsimp only [V];linarith only [logu,logL]
  have vp : 0<V := by linarith only [vd]
  have vu : V≤4*L := by dsimp only [V];linarith only [logHi,Real.log_le_sub_one_of_pos lp,large]
  have vl := Real.log_le_log vp vu
  rw [Real.log_mul (by norm_num) lp.ne'] at vl
  have ld := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16384)
  refine ⟨large,ub,uc,vd,by dsimp only [V] at vl ⊢;linarith only [vl,ld,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)],?_,?_,?_⟩
  · have form : Real.exp V=u^2*L*Real.exp 17000 := by
      dsimp only [V];rw [Real.exp_add,Real.exp_add,show (2:ℝ)*Real.log u=↑(2:ℕ)*Real.log u by norm_num,
        Real.exp_nat_mul,Real.exp_log up,Real.exp_log lp]
    have bound := Real.exp_le_exp.mpr (by norm_num : (17000:ℝ)≤18000)
    unfold SeparableLogisticThreeSampleModerate.cutoff
    rw [form,le_div_iff₀ (by norm_num : (0:ℝ)<384)]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    rw [←xu]
    nlinarith only [mul_le_mul_of_nonneg_left bound (mul_nonneg (sq_nonneg u) lp.le),
      mul_nonneg (mul_nonneg (sq_nonneg u) lp.le) e18.le]
  · have j := (le_div_iff₀ ep).mp xε
    have trans : 6*u*(2*ε)≤12/Real.exp 18000 := by
      rw [le_div_iff₀ e18];nlinarith only [j,congrArg (fun z : ℝ => z*ε) xu]
    apply trans.trans_lt
    rw [div_lt_iff₀ e18,←Real.exp_add]
    norm_num only [show -(16384:ℝ)/256+18000=17936 by norm_num]
    linarith only [Real.add_one_le_exp (17936:ℝ)]
  · have smaller : (2:ℝ)^40≤Real.exp 2000 := by
      have r:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) Real.exp_one_gt_two.le 40
      rw [←Real.exp_nat_mul] at r
      norm_num only [Nat.cast_ofNat,mul_one] at r
      have h := Real.exp_le_exp.mpr (by norm_num : (40:ℝ)≤2000)
      linarith only [r,h]
    have eq : X^2/Real.exp 38000=u^2/Real.exp 2000 := by
      rw [←xu,mul_pow,←Real.exp_nat_mul,div_eq_div_iff (Real.exp_pos _).ne' (Real.exp_pos _).ne',mul_assoc,←Real.exp_add]
      norm_num
    apply price.trans
    rw [eq,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left smaller (sq_nonneg u),
      mul_nonneg (sq_nonneg u) (Real.exp_pos (2000:ℝ)).le]

end LongTails.Proofs.SeparableLogisticCoreDepth

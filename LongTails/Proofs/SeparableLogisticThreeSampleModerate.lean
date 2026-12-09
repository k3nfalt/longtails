import LongTails.Proofs.SeparableLogisticModerateBridge

namespace LongTails.Proofs.SeparableLogisticThreeSampleModerate

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma logL {L : ℝ} (large : 16384≤L) : Real.log L ≤ L/64 := by
  have lp : 0<L := by linarith only [large]
  have z := Real.log_le_sub_one_of_pos (div_pos lp (by norm_num : (0:ℝ)<128))
  rw [Real.log_div lp.ne' (by norm_num),show (128:ℝ)=2^7 by norm_num,Real.log_pow] at z
  norm_num only [Nat.cast_ofNat] at z
  linarith only [z,large,Real.log_two_lt_d9]


noncomputable def cutoff (c D L : ℝ) := Real.exp L/(2^20*c*D)

lemma low {c D L B g U : ℝ} (hc : 10^9≤c) (hd : 16384≤D) (depth : D≤L)
    (room : 2*Real.log c+Real.log D+Real.log L+240+D/256≤L)
    (up : 0<U) (cap : U≤2*c^2*D) (norm : c*g^2=1)
    (small : B*g^2≤1 ∨ B≤16*(6+Real.log U)) :
    Real.log 9+Real.log U+2*B*g^2<L := by
  have cp : 0<c := by linarith only [hc]
  have dp : 0<D := by linarith only [hd]
  have large := hd.trans depth
  have lp : 0<L := by linarith only [large]
  have lc := Real.log_nonneg (show 1≤c by linarith only [hc])
  have lL := Real.log_nonneg (show 1≤L by linarith only [large])
  have h := Real.log_le_log up cap
  rw [Real.log_mul (by positivity) dp.ne',Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have slack : Real.log U+200≤L := by linarith only [room,h,hd,lL,Real.log_two_lt_d9]
  have nine := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)
  rcases small with small|small
  · linarith only [slack,small,nine]
  by_cases big : L≤c
  · have bound : B≤16*c := by linarith only [small,slack,big]
    nlinarith only [mul_le_mul_of_nonneg_right bound (sq_nonneg g),norm,slack,nine]
  have crude := Real.log_le_log cp (not_le.mp big).le
  have ld := Real.log_le_log dp depth
  have cheap : Real.log U≤L/8 := by linarith only [crude,ld,h,logL large,Real.log_two_lt_d9,large]
  have gsmall : g^2≤1/1024 := by nlinarith only [norm,mul_le_mul_of_nonneg_right hc (sq_nonneg g)]
  have bound : B≤3*L := by linarith only [cheap,small,large]
  have prod := mul_le_mul_of_nonneg_right bound (sq_nonneg g)
  nlinarith only [prod,mul_le_mul_of_nonneg_left gsmall lp.le,cheap,nine,large]


lemma short {p : Params} (hn : (p.n:ℕ)=3) {c D L B η g : ℝ}
    (deep : 16384≤D) (dl : D≤L) (accuracy : 2*Real.log c+Real.log D+Real.log L+240+D/256≤L) (hc : 10^9≤c)
    (hε : p.ε=Real.exp (-L)) (he : p.ε<Real.log 2) (hR : 0<p.R)
    (hg : 0<g) (norm : c*g^2=1) (hγ : p.R*g=p.γ)
    (bp : 0<B) (hη : 3*B=η*p.R^2) (small : B≤cutoff c D L) (T : ℕ)
    (ht : (T:ℝ)≤c^2*D) :
    ∃ I : Instance p,∀ t≤T,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let U := (T:ℝ)+1
  let Z := 6+Real.log U
  let b := Real.sqrt (1-g^2)
  have rn : (p.n:ℝ)=3 := by exact_mod_cast hn
  have hp : 0<p.ε := hε ▸ Real.exp_pos _
  have cp : 0<c := by linarith only [hc]
  have large := deep.trans dl
  have dp : 0<D := by linarith only [deep]
  have lp : 0<L := by linarith only [large]
  have up : 0<U := by dsimp only [U];positivity
  have u₁ : 1≤U := by dsimp only [U];linarith only [Nat.cast_nonneg T (α:=ℝ)]
  have c1 : 1≤c := by linarith only [hc]
  have cl : 1≤c^2*D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ c1) (by linarith only [deep])
  have cap : U≤2*c^2*D := by dsimp only [U];linarith only [ht,cl]
  have gsmall : g^2≤1/1000000 := by nlinarith only [norm,mul_le_mul_of_nonneg_right hc (sq_nonneg g)]
  have gr : g≤1/8 := by nlinarith only [gsmall,sq_nonneg (g-1/8)]
  have b2 : b^2=1-g^2 := Real.sq_sqrt (by linarith only [gsmall])
  have bh : 1/2≤b := by nlinarith only [b2,gsmall,Real.sqrt_nonneg (1-g^2),sq_nonneg (b-1/2)]
  have nb : g^2+b^2=1 := by linarith only [b2]
  have bgt : 0<b := by linarith only [bh]
  have gb : g≤b := by linarith only [gr,bh]
  have zp : 6≤Z := by dsimp only [Z];linarith only [Real.log_nonneg u₁]
  rw [show η=B*(p.n:ℝ)/p.R^2 by rw [rn,eq_div_iff (by positivity)];linarith only [hη]]
  by_cases low : B*g^2≤1 ∨ B≤16*Z
  · apply SeparableLogisticModerateHorizon.small (k:=2) (by decide) (by omega)
      hg bgt gb nb hR hγ bp hp he T
    have cost : 2+T*Real.exp (2*B*g^2) ≤ 3*U*Real.exp (2*B*g^2) := by
      have ez := Real.one_le_exp_iff.mpr (by positivity : 0≤2*B*g^2)
      have pos := one_le_mul_of_one_le_of_one_le u₁ ez
      have tt := mul_le_mul_of_nonneg_right (show (T:ℝ)≤U by dsimp only [U];linarith) (Real.exp_pos (2*B*g^2)).le
      linarith only [pos,tt]
    have h : 9*Real.exp (-L)*U*Real.exp (2*B*g^2)<1 := by
      apply (Real.log_lt_log_iff (by positivity) one_pos).mp
      rw [Real.log_one,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) up.ne',
        Real.log_mul (by norm_num) (by positivity),Real.log_exp,Real.log_exp]
      linarith only [SeparableLogisticThreeSampleModerate.low hc deep dl accuracy up cap norm low]
    rw [rn,hε]
    nlinarith only [h,mul_le_mul_of_nonneg_left cost (show 0≤3*Real.exp (-L) by positivity)]
  push Not at low
  have ghost := SeparableLogisticModerateScale.tail (B*2)
  have expbound : Real.exp (-(B*2/16))≤Real.exp (-Z) := Real.exp_le_exp.mpr (by linarith only [low.2,zp])
  have E : Real.exp (-Z)=(Real.exp 6)⁻¹/U := by
    dsimp only [Z];rw [Real.exp_neg,Real.exp_add,Real.exp_log up];field_simp
  have e6lo : 16≤Real.exp 6 := by
    have h := Real.add_one_le_exp (3:ℝ)
    rw [show (6:ℝ)=3+3 by norm_num,Real.exp_add]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) (by linarith only [h] : 4≤Real.exp 3) 2]
  have e6hi : Real.exp 6≤1024 := by
    rw [show (6:ℝ)=((6:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 6).trans (by norm_num)
  apply SeparableLogisticModerateHorizon.tuned (k:=2) (by decide) (by omega) hg gr bh nb hR hγ bp low.1.le hp he T
  · norm_num only [Nat.cast_ofNat]
    have le : 16*Real.exp (-Z)≤1/U := by
      rw [E,←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ up.le
      rw [←div_eq_mul_inv,div_le_one (Real.exp_pos _)];exact e6lo
    have bound := ghost.trans ((mul_le_mul_of_nonneg_left expbound (by norm_num : (0:ℝ)≤16)).trans le)
    apply (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg T (α:=ℝ))).trans
    rw [mul_one_div,div_le_one up];dsimp only [U];linarith
  · norm_num only [Nat.cast_ofNat]
    have q : 1+T*(Real.exp 6-1)≤U*Real.exp 6 := by dsimp only [U];linarith only [e6lo,Nat.cast_nonneg T (α:=ℝ)]
    have h := Real.log_le_log (by positivity [sub_nonneg.mpr (show 1≤Real.exp 6 by linarith only [e6lo])]) q
    rw [Real.log_mul up.ne' (by positivity),Real.log_exp] at h
    dsimp only [Z] at low
    linarith only [h,low.2,Real.log_nonneg u₁]
  · have gm : g^2=1/c := (eq_div_iff cp.ne').mpr (by linarith only [norm])
    have bcap := (le_div_iff₀ (show 0<2^20*c*D by positivity)).mp small
    have q : 1+T*(Real.exp 6-1)≤1025*(c^2*D) := by
      nlinarith only [mul_le_mul ht (show Real.exp 6-1≤1024 by linarith only [e6hi])
        (by linarith only [e6lo]) (mul_nonneg (sq_nonneg c) dp.le),cl]
    have cut := mul_le_mul_of_nonneg_left q (mul_nonneg bp.le (sq_nonneg g))
    have product : B*g^2*(c^2*D)=B*c*D := by rw [gm];field_simp
    have weak : 3*(1+B*g^2*(1+T*(Real.exp 6-1)))<Real.exp L := by
      have high := Real.add_one_le_exp L
      nlinarith only [cut,product,bcap,high,large]
    rw [rn,hε,Real.exp_neg]
    have eq (Y : ℝ) : 3*(Real.exp L)⁻¹*Y=(3*Y)/Real.exp L := by ring
    rw [eq,div_lt_one (Real.exp_pos _)]
    exact weak


end LongTails.Proofs.SeparableLogisticThreeSampleModerate

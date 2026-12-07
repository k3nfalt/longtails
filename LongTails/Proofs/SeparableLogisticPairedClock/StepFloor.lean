import LongTails.Proofs.SeparableLogisticNestedPair.FiveIntermediate
import LongTails.Proofs.SeparableLogisticOrthogonalDelay
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs
open SeparableLogisticExecution SeparableLogisticModerateScale
namespace LongTails.Proofs.SeparableLogisticPairedClock.Steps
noncomputable section
lemma horizonPair {p:Params}{k:ℕ}(hk:2≤k){g B:ℝ}
    (hg:0<g)(gg:g^2≤1/64)
    (hB:0<B)(hε:0<p.ε)(T:ℕ)(tp:0<T)
    (cost:((p.n:ℝ)*p.ε)*(1+B*g^2*T)≤1/4096):
    SeparableLogisticTwoTypeHorizon.hardPair p k T g B := by
  let A:=B*g^2
  let U:=(T:ℝ)+1
  let Z:=6+Real.log U
  let b:=Real.sqrt (1-g^2)
  let E:=(p.n:ℝ)*p.ε
  have Ep:0<E:=by dsimp only [E];positivity
  have ap:0<A:=mul_pos hB (sq_pos_of_pos hg)
  have T1:1≤(T:ℝ):=by exact_mod_cast tp
  have hU:0<U:=by dsimp only [U];positivity
  have hbr:b^2=1-g^2:=Real.sq_sqrt (by linarith only [gg])
  have hb:0<b:=Real.sqrt_pos.mpr (by linarith only [gg])
  have hgb:g≤b:=(sq_le_sq₀ hg.le hb.le).mp (by linarith only [gg,hbr])
  have hk2:2≤(k:ℝ):=by exact_mod_cast hk
  have hneg:1≤(k:ℝ)*(1-2*g^2):=by nlinarith only [mul_le_mul_of_nonneg_right hk2 (show 0≤1-2*g^2 by linarith only [gg]),gg]
  change E*(1+A*T)≤1/4096 at cost
  have ortho (size:Real.exp A≤3*(1+A*T)):SeparableLogisticTwoTypeHorizon.hardPair p k T g B:=by
    apply SeparableLogisticOrthogonalDelay.orthogonalPair hg hb hgb (by linarith only [hbr]) hB hε T
    change E*(1+Real.exp A+16*B*g^2*T)<1
    dsimp only [A] at cost size
    nlinarith only [mul_le_mul_of_nonneg_left size Ep.le,cost,Ep]
  by_cases low:A≤1
  · apply ortho
    nlinarith only [(Real.exp_le_exp.mpr low).trans Real.exp_one_lt_three.le,mul_nonneg ap.le (Nat.cast_nonneg T)]
  have one:1≤A:=(lt_of_not_ge low).le
  by_cases horizon:A≤Real.log U
  · apply ortho
    have e:Real.exp A≤U:=by simpa only [Real.exp_log hU] using Real.exp_le_exp.mpr horizon
    dsimp only [U] at e
    nlinarith only [e,mul_le_mul_of_nonneg_right one (Nat.cast_nonneg T),Nat.cast_nonneg (α:=ℝ) T]
  · have hX':16*Z≤B*k:=by
      have a:64*A≤B:=by dsimp only [A];nlinarith only [mul_le_mul_of_nonneg_left gg hB.le]
      dsimp only [Z];nlinarith only [le_of_not_ge horizon,a,mul_le_mul_of_nonneg_left hk2 hB.le,one]
    have hC : 0 ≤ Real.exp 6-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
    apply SeparableLogisticNestedPair.tunedPair hk hg hb hgb (by linarith only [hbr]) hneg hB hε T
    · have ht := tail (B*k)
      have hp := Real.exp_le_exp.mpr (show -(B*k/16) ≤ -Z by linarith)
      have hE : Real.exp (-Z)=(Real.exp 6)⁻¹/U := by
        dsimp only [Z]; rw [Real.exp_neg,Real.exp_add,Real.exp_log hU]; field_simp
      rw [hE] at hp
      have h16 : 16 ≤ Real.exp 6 := by
        have h := Real.add_one_le_exp (3:ℝ)
        rw [show (6:ℝ)=3+3 by norm_num,Real.exp_add]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (by linarith : 4 ≤ Real.exp 3) 2]
      have hscale : 16*((Real.exp 6)⁻¹/U) ≤ 1/U := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hU.le
        rw [← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
        exact h16
      have hshort : B*k*Real.exp (-(B*k/8)) ≤ 1/U := ht.trans
        ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans hscale)
      calc
        _ ≤ T*(1/U) := mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg T)
        _ ≤ 1 := by rw [mul_one_div,div_le_one hU]; dsimp only [U]; linarith
    · have hroom : 1+T*(Real.exp 6-1) ≤ U*Real.exp 6 := by
        dsimp only [U]; nlinarith [Real.add_one_le_exp (6:ℝ),(Nat.cast_nonneg T : 0 ≤ (T : ℝ))]
      have hh := Real.log_le_log (by positivity : 0 < 1+(T : ℝ)*(Real.exp 6-1)) hroom
      rw [Real.log_mul hU.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
      dsimp only [Z] at hX'; nlinarith only [hh,hX',mul_nonneg hB.le (Nat.cast_nonneg k)]
    · have e6:Real.exp 6≤729:=by
        have id:Real.exp 6=(Real.exp 1)^6:=by convert Real.exp_nat_mul 1 6 using 1;norm_num
        rw [id];exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 6).trans_eq (by norm_num)
      have z:1+(T:ℝ)*(Real.exp 6-1)≤730*T:=by nlinarith only [T1,mul_le_mul_of_nonneg_left e6 (Nat.cast_nonneg T)]
      have a:1+2*B*g^2≤3*A:=by dsimp only [A] at one ⊢;nlinarith only [one]
      have b:0≤1+(T:ℝ)*(Real.exp 6-1):=by linarith only [mul_nonneg (Nat.cast_nonneg T) hC]
      have bound:1+(1+2*B*g^2)*(1+(T:ℝ)*(Real.exp 6-1))≤2191*(1+A*T):=by
        nlinarith only [mul_le_mul a z b (show 0≤3*A by positivity),mul_nonneg ap.le (Nat.cast_nonneg T)]
      change E*_ < 1
      nlinarith only [mul_le_mul_of_nonneg_left bound Ep.le,cost]

lemma anyHorizon {p:Params}{k:ℕ}(hn:k+1=(p.n:ℕ))(hk:2≤k){g B:ℝ}
    (hg:0<g)(gg:g^2≤1/64)(hR:0<p.R)(hγ:p.R*g=p.γ)
    (hB:0<B)(hε:0<p.ε)(he:p.ε<Real.log 2)(T:ℕ)(tp:0<T)
    (cost:((p.n:ℝ)*p.ε)*(1+B*g^2*T)≤1/4096):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
  exact SeparableLogisticTwoTypeHorizon.realizePair (by omega) hn hg hR hγ he
    (horizonPair hk hg gg hB hε T tp cost)
end
end LongTails.Proofs.SeparableLogisticPairedClock.Steps

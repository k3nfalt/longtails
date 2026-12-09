import LongTails.Proofs.SeparableLogisticClippedCore
import LongTails.Proofs.SeparableLogisticOrthogonalDelay
import LongTails.Proofs.SeparableLogisticHotPadding

namespace LongTails.Proofs.SeparableLogisticClippedDelay

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticClippedCore

lemma cost {c L X ε B g : ℝ} (hc : 4≤c) (large : 19000≤L) (ep : 0<ε)
    (ln : Real.log (1/ε)=L) (xp : 0<X) (xc : X≤c) (cube : X^3*(ε*L)≤c)
    (norm : (c-1)*g^2=1) (bp : 0<B) (temp : 64*B≤X*L) {T : ℕ}
    (cap : (T:ℝ)≤X^2/Real.exp 38000) :
    6*ε*(1+Real.exp (B*g^2)+16*B*g^2*T)<1 := by
  have cp : 0<c := by linarith only [hc]
  have lp : 0<L := by linarith only [large]
  have e : ε=Real.exp (-L) := by rw [←ln,one_div,Real.log_inv,neg_neg,Real.exp_log ep]
  have eb : (512:ℝ)≤Real.exp 38000 := by linarith only [Real.add_one_le_exp (38000:ℝ)]
  have lc : 512*(T:ℝ)≤X^2 := by nlinarith only [(le_div_iff₀ (Real.exp_pos _)).mp cap,mul_le_mul_of_nonneg_left eb (Nat.cast_nonneg T (α:=ℝ))]
  have g2 : c*g^2≤2 := by nlinarith only [norm,mul_le_mul_of_nonneg_right hc (sq_nonneg g)]
  have p : c*(B*g^2)≤2*B := by nlinarith only [mul_le_mul_of_nonneg_right g2 bp.le]
  have bounded : B*g^2≤L/32 := by
    apply (mul_le_mul_iff_left₀ cp).mp
    nlinarith only [p,temp,mul_le_mul_of_nonneg_right xc lp.le]
  have small (r : ℝ) (lo : r≤L/32) : ε*Real.exp r≤1/100 := by
    rw [e,←Real.exp_add]
    have sid : -L+r≤ -(L/2) := by linarith only [large,lo]
    apply (Real.exp_le_exp.mpr sid).trans
    rw [Real.exp_neg,inv_eq_one_div,one_div_le_one_div (Real.exp_pos _) (by norm_num)]
    linarith only [large,Real.add_one_le_exp (L/2)]
  have e0 := small 0 (by linarith only [large])
  rw [Real.exp_zero,mul_one] at e0
  have d : 32*c*(B*g^2)≤X*L := by linarith only [p,temp]
  have qq := mul_le_mul d lc (by positivity : 0≤512*(T:ℝ)) (mul_nonneg xp.le lp.le)
  have paid : (16384:ℝ)*ε*(B*g^2)*(T:ℝ)≤1 := by
    apply (mul_le_mul_iff_left₀ cp).mp
    nlinarith only [mul_le_mul_of_nonneg_left qq ep.le,cube]
  nlinarith only [paid,e0,small _ bounded]

lemma hard {p : Params} (D : Instance p) (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε)
    (eu : p.ε<Real.log 2) (hn : 4≤(p.n:ℕ)) (η : ℝ) (hp : 0<η) (T : ℕ)
    (price : let c:=(p.R/p.γ)^2
      let L:=Real.log (1/p.ε)
      T≤⌊(size c p.ε L)^2/Real.exp 38000⌋₊) :
    ∃ I : Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  by_cases zero : T=0
  · subst T;exact ⟨D,by simpa only [Function.iterate_zero, id_eq,loss_zero] using eu⟩
  let c:=(p.R/p.γ)^2
  let L:=Real.log (1/p.ε)
  let X:=size c p.ε L
  let u:=X/Real.exp 18000
  have cp : 0<c := sq_pos_of_pos (div_pos rp gp)
  have small : p.ε<1 := eu.trans (by linarith only [Real.log_two_lt_d9])
  have cap : (T:ℝ)≤X^2/Real.exp 38000 := (Nat.cast_le.mpr price).trans (Nat.floor_le (by positivity))
  obtain ⟨lp,xp,xc,xε,cube⟩ := scale cp ep small
  obtain ⟨large,ub,uc,_,_,_,_,_⟩ := SeparableLogisticCoreDepth.profile ep small xp xc xε (Nat.pos_of_ne_zero zero) cap
  have big : 4≤c := by linarith only [ub,uc]
  have pr : 2*p.ε<Real.log 2 := by
    have e : p.ε=Real.exp (-L) := by dsimp only [L];rw [one_div,Real.log_inv,neg_neg,Real.exp_log ep]
    rw [e,Real.exp_neg,inv_eq_one_div,←div_eq_mul_one_div,div_lt_iff₀ (Real.exp_pos _)]
    nlinarith only [large,Real.add_one_le_exp L,
      mul_le_mul_of_nonneg_right (show (1/2:ℝ)≤Real.log 2 by linarith only [Real.log_two_gt_d9]) (Real.exp_pos L).le]
  by_cases cold : η*p.R^2≤X*L/64
  · let v:=c-1
    have v1 : 1≤v := by dsimp only [v];linarith only [big]
    apply SeparableLogisticVariablePadding.realize 3 (by decide) (by change 3<(p.n:ℕ);omega) rp gp ep v v1
      (by dsimp only [v,c];linarith) η hp T
    dsimp only
    intro I α al au
    let q : Params := ⟨3,2*p.ε,p.R/Real.sqrt v,p.R⟩
    let g:=1/Real.sqrt v
    let b:=Real.sqrt (1-g^2)
    let B:=α*p.R^2/3
    have vp := zero_lt_one.trans_le v1
    have root := Real.sq_sqrt vp.le
    have rz := Real.sqrt_pos.mpr vp
    have gpos : 0<g := one_div_pos.mpr rz
    have norm : (c-1)*g^2=1 := by dsimp only [g];rw [div_pow,one_pow,root];change v*(1/v)=1;field_simp
    have gb : g^2≤1/2 := by nlinarith only [norm,mul_le_mul_of_nonneg_right big (sq_nonneg g)]
    have bp : 0<b := Real.sqrt_pos.mpr (by linarith only [gb])
    have eq := Real.sq_sqrt (by linarith only [gb] : 0≤1-g^2)
    change b^2=_ at eq
    have gb' : g≤b := (sq_le_sq₀ gpos.le bp.le).mp (by linarith only [gb,eq])
    have Ap : 0<α := (half_pos hp).trans_le al
    have Bp : 0<B := by dsimp only [B];positivity
    have temp : 64*B≤X*L := by dsimp only [B];nlinarith only [cold,mul_le_mul_of_nonneg_right au (sq_nonneg p.R),mul_pos xp lp]
    have bill := cost big large ep (show Real.log (1/p.ε)=L from rfl) xp xc cube norm Bp temp cap
    obtain ⟨J,fail⟩ := SeparableLogisticOrthogonalDelay.three (p:=q) (k:=2) (by decide) rfl gpos bp gb'
      (by linarith only [eq]) rp (by dsimp only [q,g];ring) Bp (by dsimp only [q];positivity) pr T
      (by change 3*(2*p.ε)*(1+Real.exp (B*g^2)+16*B*g^2*T)<1;linarith only [bill])
    have eta : B*(q.n:ℝ)/q.R^2=α := by change α*p.R^2/3*3/p.R^2=α;field_simp
    exact ⟨J,eta ▸ fail T le_rfl⟩
  · exact SeparableLogisticHotPadding.hard rp gp ep small hn xp xc xε hp (lt_of_not_ge cold).le
      T (Nat.pos_of_ne_zero zero) cap

end LongTails.Proofs.SeparableLogisticClippedDelay

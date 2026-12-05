import LongTails.Proofs.SeparableLogisticFourContactTuning
import LongTails.Proofs.SeparableLogisticUniformExecution

namespace LongTails.Proofs.SeparableLogisticFourContactOuter

open LongTails.Setups.SeparableLogisticLossGD LongTails.Algorithms.SeparableLogisticUniformRates

lemma count {p:Params} (hn:(p.n:ℕ)=4) (ep:0<p.ε) (eu:p.ε≤1) (cl:9+1/2^32≤(p.R/p.γ)^2) (cu:(p.R/p.γ)^2≤10) :
    let L:=Real.log (2/p.ε)
    let X:=L/Real.log (4/max p.ε ((p.R/p.γ)^2-9))
    finiteCount p≤⌈2^54*(L+X^2)⌉₊ := by
  intro L X
  let c:=(p.R/p.γ)^2
  let h:=max p.ε (c-9)
  let d:=Real.log (1+1/(8*c))
  let A:=min (16*c) (max 2 (2/(4*p.ε)))
  let V:=16*c*max 4 (1/p.ε)
  let J:=⌊Real.log A/d⌋₊+1
  let K:=⌊Real.log V/d⌋₊+2
  have n4:(p.n:ℝ)=4:=by exact_mod_cast hn
  have cp:8≤c:=by change 9+1/2^32≤c at cl;linarith only [cl]
  have cpos:0<c:=by linarith only [cp]
  have hp:0<h:=ep.trans_le (le_max_left _ _)
  have hu:h≤1:=max_le eu (by change c≤10 at cu;linarith only [cu])
  have gap:1/2^32≤h:= (show 1/2^32≤c-9 by change 9+1/2^32≤c at cl;linarith only [cl]).trans (le_max_right _ _)
  have dl:1/81≤d := by
    have h:1+1/80≤1+1/(8*c):=by
      have inv:=one_div_le_one_div_of_le (by positivity : 0<8*c) (by change c≤10 at cu;linarith only [cu] : 8*c≤80)
      linarith only [inv]
    have a:=Real.log_le_log (by norm_num : (0:ℝ)<1+1/80) h
    have b:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(1+1/80:ℝ)⁻¹)
    rw [Real.log_inv] at b;norm_num at b;exact (by linarith only [b] : 1/81≤Real.log (1+1/80:ℝ)).trans a
  have dp:0<d:=by linarith only [dl]
  have base:0<Real.log (4/h):=Real.log_pos ((lt_div_iff₀ hp).mpr (by linarith only [hu]))
  have two:=Real.log_le_sub_one_of_pos zero_lt_two
  have den:Real.log (4/h)≤34 := by
    have a:=Real.log_le_log (by positivity : 0<4/h) ((div_le_iff₀ hp).mpr (by linarith only [gap]) : 4/h≤(2:ℝ)^34)
    rw [Real.log_pow] at a;change _≤34*Real.log 2 at a;linarith only [a,two]
  obtain ⟨lp,_⟩:=SeparableLogisticSingleHelperTuning.loss_logs hn ep eu
  change 1/2≤L at lp
  have xn:0≤X:=div_nonneg (by change 0≤L;linarith only [lp]) base.le
  have cost : L≤34*X := by
    have x : X*Real.log (4/h)=L:=div_mul_cancel₀ L base.ne'
    nlinarith only [x,mul_le_mul_of_nonneg_left den xn]
  have al:1≤A:=le_min (by linarith only [cp]) ((by norm_num : (1:ℝ)≤2).trans (le_max_left _ _))
  have ap:0<A:=lt_of_lt_of_le zero_lt_one al
  have ah:Real.log A≤8 := by
    have a:=Real.log_le_log ap ((min_le_left _ _).trans (by linarith only [cu] : 16*c≤(2:ℝ)^8) : A≤(2:ℝ)^8)
    rw [Real.log_pow] at a;change _≤8*Real.log 2 at a;linarith only [a,two]
  have vl:1≤V:=by dsimp only [V];nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (4:ℝ) (1/p.ε)) cpos.le,cp]
  have vh:Real.log V≤19*L := by
    have prod : max 4 (1/p.ε)*p.ε≤4 := by
      rcases le_total (4:ℝ) (1/p.ε) with h|h
      · rw [max_eq_right h,div_mul_cancel₀ _ ep.ne'];norm_num
      · rw [max_eq_left h];linarith only [eu]
    have bound : V≤(2:ℝ)^9*(2/p.ε) := by
      apply (mul_le_mul_iff_left₀ ep).mp
      dsimp only [V];field_simp
      nlinarith only [mul_le_mul_of_nonneg_left prod cpos.le,cu]
    have a:=Real.log_le_log (zero_lt_one.trans_le vl) bound
    conv_rhs at a => rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    change Real.log V≤9*Real.log 2+L at a
    linarith only [a,two,lp]
  have ju:(J:ℝ)≤650 := by
    have f:=(le_div_iff₀ dp).mp (Nat.floor_le (div_nonneg (Real.log_nonneg al) dp.le))
    dsimp only [J];push_cast
    nlinarith only [f,ah,mul_le_mul_of_nonneg_right dl (Nat.cast_nonneg (α:=ℝ) ⌊Real.log A/d⌋₊)]
  have ku:(K:ℝ)≤1600*L := by
    have f:=(le_div_iff₀ dp).mp (Nat.floor_le (div_nonneg (Real.log_nonneg vl) dp.le))
    dsimp only [K];push_cast
    nlinarith only [f,vh,lp,mul_le_mul_of_nonneg_right dl (Nat.cast_nonneg (α:=ℝ) ⌊Real.log V/d⌋₊)]
  have formula : finiteCount p=⌈16*4*c⌉₊+(⌈8*4*c⌉₊+1+J*(2*K^2))+1 := by
    unfold finiteCount;rw [n4,show (p.n:ℕ)-2=2 by omega]
  have first : ⌈16*4*c⌉₊≤640:=Nat.ceil_le.mpr (by change 16*4*c≤640;linarith only [cu])
  have second : ⌈8*4*c⌉₊≤320:=Nat.ceil_le.mpr (by change 8*4*c≤320;linarith only [cu])
  rw [formula]
  apply (Nat.cast_le (α:=ℝ)).mp;apply le_trans _ (Nat.le_ceil _)
  push_cast
  have sq:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) K) (ku.trans (mul_le_mul_of_nonneg_left cost (by norm_num))) 2
  have first' : (⌈16*4*c⌉₊:ℝ)≤640 := by exact_mod_cast first
  have second' : (⌈8*4*c⌉₊:ℝ)≤320 := by exact_mod_cast second
  nlinarith only [first',second',sq,
    mul_le_mul_of_nonneg_right ju (sq_nonneg (K:ℝ)),lp,sq_nonneg X]

end LongTails.Proofs.SeparableLogisticFourContactOuter

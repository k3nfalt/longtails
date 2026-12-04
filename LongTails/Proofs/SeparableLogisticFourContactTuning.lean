import LongTails.Algorithms.SeparableLogisticFourContactRate
import LongTails.Proofs.SeparableLogisticSingleHelperTuning

namespace LongTails.Proofs.SeparableLogisticFourContactTuning

open LongTails.Setups.SeparableLogisticLossGD LongTails.Algorithms.SeparableLogisticFourContactRate

lemma denominator {ε q m:ℝ} (ep:0<ε) (eu:ε≤1) (qn:0≤q) (qu:q≤1/2^32) (mp:0<m) (mu:m≤1/2) (me:m≤2*ε) :
    let d:=16*(q+64*(m/2^48))
    let h:=max ε q
    1<1/(16*d) ∧ 0<Real.log (4/h) ∧ Real.log (4/h)≤2*Real.log (1/(16*d)) := by
  intro d h
  have hp:0<h:=ep.trans_le (le_max_left _ _)
  have hu:h≤1:=max_le eu (by linarith only [qu])
  have pd:0<d:=by dsimp only [d];positivity
  have lt:1<1/(16*d):=(lt_div_iff₀ (by positivity)).mpr (by dsimp only [d];linarith only [qu,mu])
  have p:0<Real.log (4/h):=Real.log_pos ((lt_div_iff₀ hp).mpr (by linarith only [hu]))
  have qm:q^2≤h/2^32 := by nlinarith only [mul_le_mul_of_nonneg_right qu qn,le_max_right ε q]
  have mm:m^2≤h := by nlinarith only [mul_le_mul_of_nonneg_right mu mp.le,me,le_max_left ε q]
  have sq:(16*d)^2*4≤h := by
    dsimp only [d];nlinarith only [qm,mm,sq_nonneg (256*q-16384*(m/2^48)),hp]
  have wide : 4/h≤(1/(16*d))^2 := by
    rw [div_pow,one_pow,div_le_div_iff₀ hp (sq_pos_of_pos (by positivity))]
    linarith only [sq]
  refine ⟨lt,p,?_⟩
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (div_pos (by norm_num) hp) wide

lemma cost {p:Params} (hn:(p.n:ℕ)=4) (ep:0<p.ε) (eu:p.ε≤1) (cu:(p.R/p.γ)^2≤9+1/2^32) :
    let L:=Real.log (2/p.ε)
    let X:=L/Real.log (4/max p.ε ((p.R/p.γ)^2-9))
    count p≤⌈2^54*(L+X^2)⌉₊ := by
  intro L X
  let m:=min (1/2) ((p.n:ℝ)*p.ε/2)
  let q:=max 0 ((p.R/p.γ)^2-9)
  let d:=16*(q+64*(m/2^48))
  let h:=max p.ε q
  let K:=⌊Real.log (80/m)/Real.log (21/20)⌋₊+1
  let I:=⌊Real.log (80/m)/Real.log (1/(16*d))⌋₊+1
  have n4 : (p.n:ℝ)=4 := by exact_mod_cast hn
  have mp : 0<m := lt_min (by norm_num) (by rw [n4];positivity)
  have mu : m≤1/2 := min_le_left _ _
  have me : m≤2*p.ε := by dsimp only [m];rw [n4];exact (min_le_right _ _).trans_eq (by ring)
  have qn : 0≤q := le_max_left _ _
  have qu : q≤1/2^32 := max_le (by norm_num) (by linarith only [cu])
  have hh : h=max p.ε ((p.R/p.γ)^2-9) := by dsimp only [h,q];rw [←max_assoc,max_eq_left ep.le]
  obtain ⟨base,lp',compare⟩:=denominator ep eu qn qu mp mu me
  change 0<Real.log (4/h) at lp'
  change Real.log (4/h)≤2*Real.log (1/(16*d)) at compare
  change 1<1/(16*d) at base
  have xe : X*Real.log (4/h)=L := by rw [hh];exact div_mul_cancel₀ _ (hh ▸ lp').ne'
  obtain ⟨lp,lg⟩:=SeparableLogisticSingleHelperTuning.loss_logs hn ep eu
  change 1/2≤L at lp
  change Real.log (80/m)≤17*L at lg
  have xn : 0≤X := by change 0≤L/Real.log (4/max p.ε ((p.R/p.γ)^2-9));rw [←hh];exact div_nonneg (by linarith) lp'.le
  have num : 0≤Real.log (80/m) := Real.log_nonneg ((le_div_iff₀ mp).mpr (by linarith only [mu]))
  have kb : 1/21≤Real.log (21/20:ℝ) := by
    have h:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(21/20:ℝ)⁻¹);rw [Real.log_inv] at h;norm_num at h ⊢;linarith only [h]
  have kp : 0<Real.log (21/20:ℝ) := by linarith only [kb]
  have ku : (K:ℝ)≤360*L := by
    dsimp only [K];push_cast
    have fl:=Nat.floor_le (div_nonneg num kp.le)
    nlinarith only [(le_div_iff₀ kp).mp fl,lg,mul_le_mul_of_nonneg_right kb (Nat.cast_nonneg (α:=ℝ) ⌊Real.log (80/m)/Real.log (21/20)⌋₊),lp]
  have ip : 0<Real.log (1/(16*d)):=Real.log_pos base
  have iu : (I:ℝ)≤34*X+1 := by
    dsimp only [I];push_cast
    have fl:=Nat.floor_le (div_nonneg num ip.le)
    apply (mul_le_mul_iff_left₀ ip).mp
    nlinarith only [(le_div_iff₀ ip).mp fl,lg,xe,mul_le_mul_of_nonneg_left compare xn]
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_trans _ (Nat.le_ceil _)
  change ((1+(80*2^32+1)*max (2*(K+2)) (2*(I+1)^2):ℕ):ℝ)≤_
  push_cast
  have sq:=pow_le_pow_left₀ (by positivity : 0≤(I:ℝ)+1) (by linarith only [iu] : (I:ℝ)+1≤34*X+2) 2
  rcases le_total (2*((K:ℝ)+2)) (2*((I:ℝ)+1)^2) with v|v
  · rw [max_eq_right v];nlinarith only [sq,sq_nonneg (34*X-2),lp]
  · rw [max_eq_left v];nlinarith only [ku,lp,sq_nonneg X]

end LongTails.Proofs.SeparableLogisticFourContactTuning

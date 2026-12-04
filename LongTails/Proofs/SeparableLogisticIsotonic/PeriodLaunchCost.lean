import LongTails.Proofs.SeparableLogisticIsotonic.PeriodPriceGuards
namespace LogisticRenewal.Motif.Segments.PhysicalGuards
noncomputable section
open LogisticRenewal.Period
variable {N J:ℕ} {A b c Q target L B P ε:ℝ} (g:PhysicalGuards N J A b c Q target L B P ε)
local notation "z" => Choice.physicalScale L
local notation "kappa" => (20*Real.log P+2)
include g
lemma dimensions (cn:0≤c):
    2≤L ∧ 32≤(N:ℝ) ∧ 16≤P ∧ 1≤target ∧ 0≤kappa ∧ 0<z ∧ 0<b ∧ b≤A ∧
    1+B≤P ∧ 0≤B*N:=by
  have lm:=g.ll;have b1:=g.b1;have bp:=g.step
  have hh:=g.many;have m:=mul_le_mul_of_nonneg_left b1 (show 0≤256*L by linarith)
  have count:32≤(N:ℝ):=by linarith only [hh,m,lm]
  have time:0≤B*N:=by positivity
  have P16:16≤P:=by linarith only [g.big,count,time]
  have log:=Real.log_nonneg (show 1≤P by linarith)
  have cc:=g.axis
  refine ⟨by linarith,count,P16,by linarith only [cc,cn,Real.sqrt_nonneg (c+5),(Nat.cast_nonneg J:0≤(J:ℝ))],by linarith,Choice.scale_pos lm,zero_lt_one.trans_le b1,?_,?_,time⟩
  · rw [g.bal];nlinarith only [mul_nonneg (zero_le_one.trans b1) (sub_nonneg.mpr b1)]
  · have q:=mul_le_mul_of_nonneg_left (show (1:ℝ)≤N by linarith) (zero_le_one.trans bp)
    linarith only [g.big,count,q]
lemma launch {k:ℕ} (kn:(N:ℝ)/2≤k) (cn:0≤c) {U w e mass:ℝ}
    (axis:16+U^2≤target) (un:0≤U)
    (start:w≤128*z*L^2*b+Pack.warmth L b) (odds:e≤Pack.warmth L b)
    (_wn:0≤w) (_en:0≤e)
    (amount:mass≤z*(64*c*A)):
    8*(2/B)*(w+e)*(1+U)≤k ∧ U≤P ∧ Pack.warmth L b≤P ∧ mass≤P ∧
      20*Real.log P+1≤B*(k:ℝ)/target/2 ∧
      20*Real.log P+1≤B*((k:ℝ)-k/8)/2-mass:=by
  obtain ⟨lm,N32,P16,tp,knon,zp,bp,bA,_,tim⟩:=g.dimensions cn
  have Bp:=zero_lt_one.trans_le g.step
  have l:1≤L:=by linarith
  have root:1≤Real.sqrt b:=by simpa using Real.sqrt_le_sqrt g.b1
  have L01:=zero_le_one.trans l
  have targetRoot:=Real.sq_sqrt (zero_le_one.trans tp)
  have tr:=Real.sqrt_nonneg target
  have rootU:U≤Real.sqrt target:=by nlinarith only [axis,targetRoot,tr,un]
  have axisW:=g.warm
  have kp:(N:ℝ)*B/2≤k*B:=by nlinarith only [mul_le_mul_of_nonneg_right kn Bp.le]
  have L2:L^2≤L^4:=by nlinarith only [mul_nonneg (sq_nonneg L) (show 0≤L^2-1 by nlinarith only [sq_nonneg (L-1),l])]
  have L3:L^3≤L^4:=by nlinarith only [mul_nonneg (pow_nonneg L01 3) (sub_nonneg.mpr l)]
  let cost:=z*L^4*b*Real.sqrt b
  have cost0:0≤cost:=by dsimp [cost];positivity
  have ab:128*z*L^2*b≤128*cost:=by
    have lift:=mul_le_mul_of_nonneg_right L2 (mul_nonneg zp.le bp.le)
    have v:=mul_le_mul_of_nonneg_left root (show 0≤z*L^4*b by positivity)
    dsimp only [cost];nlinarith only [lift,v]
  have wo:Pack.warmth L b≤128*cost:=by
    unfold Pack.warmth;dsimp only [cost]
    have p:=mul_le_mul_of_nonneg_right L3 (show 0≤Size.gain L*b*Real.sqrt b by have gg:=(Size.gains lm).1;positivity)
    unfold Choice.physicalScale;nlinarith only [p,show 0≤Size.gain L*L^4*b*Real.sqrt b by have gg:=(Size.gains lm).1;positivity]
  change 2^16*(1+Real.sqrt target)*z*L^4*b*Real.sqrt b≤B*N at axisW
  have enough:65536*(1+Real.sqrt target)*cost≤B*N:=by norm_num at axisW;simpa only [cost,mul_assoc] using axisW
  have cost1:1≤cost:=by
    have z1:1≤z:=by
      unfold Choice.physicalScale Size.gain
      nlinarith only [mul_nonneg L01 (show 0≤L^2-1 by nlinarith only [sq_nonneg (L-1),l]),l]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le z1 (one_le_pow₀ l)) g.b1) root
  have Pbound:B*N≤P:=by linarith only [g.big,N32]
  have wsum:w+e≤384*cost:=by linarith only [start,odds,ab,wo]
  have Bwide:20*Real.log P+3≤B*N/256:=by
    have q:=mul_le_mul_of_nonneg_right tp (by linarith only [knon]:0≤20*Real.log P+3)
    linarith only [q,g.zero]
  have budget:=g.gain
  have shrink:mass≤ B*N/1024:=by
    have cp:c≤L:=by nlinarith only [g.cs,sq_nonneg c,cn]
    have m:=mul_le_mul_of_nonneg_right cp (mul_nonneg zp.le (bp.le.trans bA))
    nlinarith only [m,budget,amount]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [show 8*(2/B)*(w+e)*(1+U)=16*((w+e)*(1+U))/B by ring]
    apply (div_le_iff₀ Bp).mpr
    have factor:=mul_le_mul wsum (add_le_add (le_refl 1) rootU) (by linarith) (by positivity)
    nlinarith only [factor,enough,kp,mul_nonneg (by linarith only [tr]:0≤1+Real.sqrt target) cost0]
  · nlinarith only [Pbound,rootU,enough,cost1,mul_nonneg (sub_nonneg.mpr cost1) tr,tr]
  · nlinarith only [Pbound,wo,enough,mul_nonneg tr cost0,cost0]
  · linarith only [shrink,Pbound,tim]
  · apply (le_div_iff₀ (show 0<(2:ℝ) by norm_num)).mpr
    apply (le_div_iff₀ (zero_lt_one.trans_le tp)).mpr
    nlinarith only [kp,g.zero,mul_nonneg (zero_le_one.trans tp) (by linarith only [knon]:0≤20*Real.log P+2),tp]
  · nlinarith only [kp,shrink,Bwide,tim]
end
end LogisticRenewal.Motif.Segments.PhysicalGuards

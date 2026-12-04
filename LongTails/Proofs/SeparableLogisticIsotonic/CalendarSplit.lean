import LongTails.Proofs.SeparableLogisticIsotonic.CutTree
import LongTails.Proofs.SeparableLogisticIsotonic.SelectedDuration
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarSplit
noncomputable section
open CutTree CutSplit LogisticRenewal.Thermal

lemma level {q V c K:ℝ} {J:ℕ} (q1:1≤q) (c1:1≤c) (rad:64*c*q^2≤V)
    (cap:max (q^4) (c*q^2)<(2:ℝ)^(J+1)) (cost:8*((⌈c⌉₊:ℝ)+1)*((J:ℝ)+2)^2≤K) (major:3*c≤K):
    ∃a b:ℝ,1≤a ∧ 1≤b ∧ a+b=c+9 ∧ a≤c+5 ∧ b≤c+5 ∧
      W (q^4) c≤K*W V a*W V b+K*q^3:=by
  have qp:=zero_lt_one.trans_le q1
  have cp:=zero_lt_one.trans_le c1
  have q2:=one_le_pow₀ (n:=2) q1
  have q24:=pow_le_pow_right₀ q1 (by decide : 2≤4)
  obtain ⟨p,p0,pc,root⟩:=split q2 q24 c1 cap
  let a:=p+5
  let b:=c-p+4
  have a1:1≤a:=by dsimp [a];linarith only [p0]
  have b1:1≤b:=by dsimp [b];linarith only [pc]
  have V1:1≤V:=by nlinarith only [rad,mul_le_mul c1 q2 zero_le_one cp.le]
  have l:=mono (b:=V) (a:=64*c*q^4/q^2) (c:=a) (d:=a) (by positivity) (by rw [show 64*c*q^4/q^2=64*c*q^2 by field_simp];exact rad) (zero_le_one.trans a1) le_rfl
  have r:=mono (a:=6*c*q^2) (c:=b) (d:=b) (by positivity) (by nlinarith only [rad,mul_nonneg cp.le (sq_nonneg q)] : 6*c*q^2≤V) (zero_le_one.trans b1) le_rfl
  have la:1≤W V a:=Nat.one_le_cast.mpr (Balance.one V1 a1)
  have rb:1≤W V b:=Nat.one_le_cast.mpr (Balance.one V1 b1)
  have ll:W (64*c*q^4/q^2) a+1≤2*W V a:=by linarith only [la,l]
  have rr:W (6*c*q^2) b+1≤2*W V b:=by linarith only [rb,r]
  have product:=mul_le_mul ll rr (by dsimp only [W];positivity) (by linarith only [la] : 0≤2*W V a)
  have loss:=(SelectedDuration.fee_loss q1 cp.le).trans (mul_le_mul_of_nonneg_right major (pow_nonneg qp.le 3))
  refine ⟨a,b,a1,b1,by dsimp only [a,b];ring,by dsimp [a];linarith only [pc],by dsimp [b];linarith only [p0],?_⟩
  change W (q^4) c≤2*((⌈c⌉₊:ℝ)+1)*((J:ℝ)+2)^2*(W (64*c*q^4/q^2) a+1)*(W (6*c*q^2) b+1)+c*q^4/q^2+c*q^2+Real.sqrt ((c*q^4/q^2)*(c*q^4)) at root
  nlinarith only [root,loss,mul_le_mul_of_nonneg_left product (show 0≤2*((⌈c⌉₊:ℝ)+1)*((J:ℝ)+2)^2 by positivity),
    mul_le_mul_of_nonneg_right cost (mul_nonneg (zero_le_one.trans la) (zero_le_one.trans rb))]

lemma four {q C c K:ℝ} {J:ℕ} (q1:1≤q) (c1:1≤c) (cC:c+5≤C) (Kc:64*C≤K) (k1:1≤K)
    (range: max ((K*q)^4) (C*(K*q)^2)<(2:ℝ)^(J+1))
    (rootRange:max (q^8) (C*q^4)<(2:ℝ)^(J+1))
    (cost:8*((⌈C⌉₊:ℝ)+1)*((J:ℝ)+2)^2≤K)
    (long:8*K^11*q^7<W (q^8) c):
    let V:=K^3*q^2
    ∃a b d e:ℝ,1≤a ∧ 1≤b ∧ 1≤d ∧ 1≤e ∧ a+b+d+e=c+27 ∧
      W (q^8) c ≤ 8*K^3*(W V a*W V b*W V d*W V e):=by
  intro V
  have qp:=zero_lt_one.trans_le q1
  have kp:=zero_lt_one.trans_le k1
  have cp:=zero_lt_one.trans_le c1
  have C1:1≤C:=by linarith only [c1,cC]
  have C0:=zero_le_one.trans C1
  have cut (z:ℝ) (zc:z≤C):8*((⌈z⌉₊:ℝ)+1)*((J:ℝ)+2)^2≤K:=by apply le_trans _ cost;gcongr
  have three(z:ℝ)(zc:z≤C):3*z≤K:=by linarith only [zc,Kc,C0]
  have qroot:64*c*(q^2)^2≤(K*q)^4:=by
    have k4:K≤K^4:=by simpa only [pow_one] using pow_le_pow_right₀ k1 (by decide:1≤4)
    nlinarith only [mul_le_mul_of_nonneg_right (show 64*c≤K^4 by linarith only [k4,Kc,cC]) (pow_nonneg qp.le 4)]
  have cc:c≤C:=by linarith only [cC]
  have range0:max ((q^2)^4) (c*(q^2)^2)<(2:ℝ)^(J+1):=by
    rw [←pow_mul,←pow_mul];apply lt_of_le_of_lt _ rootRange;gcongr
  obtain ⟨x,y,x1,y1,xy,xu,yu,root⟩:=level (one_le_pow₀ q1) c1 qroot range0 (cut _ cc) (three _ cc)
  rw [←pow_mul,←pow_mul] at root
  change W (q^8) c≤K*W ((K*q)^4) x*W ((K*q)^4) y+K*q^6 at root
  have child(z:ℝ)(z1:1≤z)(zc:z≤C): ∃a b:ℝ,1≤a ∧ 1≤b ∧ a+b=z+9 ∧ a≤z+5 ∧ b≤z+5 ∧ W ((K*q)^4) z≤K*W V a*W V b+K*(K*q)^3:=by
    have rad:64*z*(K*q)^2≤V:=by dsimp only [V];nlinarith only [mul_le_mul_of_nonneg_right (show 64*z≤K by linarith only [zc,Kc]) (sq_nonneg (K*q))]
    exact level (one_le_mul_of_one_le_of_one_le k1 q1) z1 rad ((max_le_max_left _ (mul_le_mul_of_nonneg_right zc (sq_nonneg _))).trans_lt range) (cut _ zc) (three _ zc)
  obtain ⟨a,b,a1,b1,ab,_,_,left⟩:=child x x1 (xu.trans cC)
  obtain ⟨d,e,d1,e1,de,_,_,right⟩:=child y y1 (yu.trans cC)
  let R:=W (q^8) c
  let X:=W ((K*q)^4) x
  let Y:=W ((K*q)^4) y
  have maxxy(z:ℝ)(z1:1≤z)(zc:z≤C): W ((K*q)^4) z≤K^5*q^4:=by
    have cap:=Balance.cap (mul_nonneg (pow_nonneg (mul_pos kp qp).le 4) (zero_le_one.trans z1))
    change W ((K*q)^4) z≤_ at cap
    nlinarith only [cap,mul_le_mul_of_nonneg_left (show z≤K by linarith only [Kc,C0,zc]) (pow_nonneg (mul_pos kp qp).le 4)]
  have ux:=maxxy x x1 (xu.trans cC)
  have uy:=maxxy y y1 (yu.trans cC)
  have bound: K*q^6≤K^11*q^7:=by apply mul_le_mul _ (pow_le_pow_right₀ q1 (by decide)) (pow_nonneg qp.le 6) (pow_nonneg kp.le 11);simpa only [pow_one] using pow_le_pow_right₀ k1 (by decide:1≤11)
  have k10:=pow_le_pow_right₀ k1 (by decide:10≤11)
  have bigXY:2*K*(K*q)^3<X ∧ 2*K*(K*q)^3<Y:=by
    constructor
    · by_contra! sm
      have prod:=mul_le_mul sm uy (Nat.cast_nonneg (envelope ((K*q)^4) y)) (by positivity : 0≤2*K*(K*q)^3)
      nlinarith only [long,root,bound,mul_le_mul_of_nonneg_left prod kp.le,mul_le_mul_of_nonneg_right k10 (pow_nonneg qp.le 7),mul_nonneg (pow_nonneg kp.le 11) (pow_nonneg qp.le 7)]
    · by_contra! sm
      have prod:=mul_le_mul ux sm (Nat.cast_nonneg (envelope ((K*q)^4) y)) (by positivity:0≤K^5*q^4)
      nlinarith only [long,root,bound,mul_le_mul_of_nonneg_left prod kp.le,mul_le_mul_of_nonneg_right k10 (pow_nonneg qp.le 7),mul_nonneg (pow_nonneg kp.le 11) (pow_nonneg qp.le 7)]
  have bx:X≤2*K*(W V a*W V b):=by nlinarith only [bigXY.1,left]
  have by':Y≤2*K*(W V d*W V e):=by nlinarith only [bigXY.2,right]
  have prod:=mul_le_mul bx by' (Nat.cast_nonneg (envelope ((K*q)^4) y)) (by dsimp only [W];positivity:0≤2*K*(W V a*W V b))
  refine ⟨a,b,d,e,a1,b1,d1,e1,by linarith only [ab,de,xy],?_⟩
  change W (q^8) c≤K*X*Y+K*q^6 at root
  nlinarith only [long,root,bound,mul_le_mul_of_nonneg_left prod kp.le,mul_nonneg (pow_nonneg kp.le 11) (pow_nonneg qp.le 7)]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarSplit

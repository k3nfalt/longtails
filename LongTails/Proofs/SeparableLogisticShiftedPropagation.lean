import LongTails.Proofs.SeparableLogisticShiftedStages

namespace LongTails.Proofs.SeparableLogisticShiftedPropagation

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle SeparableLogisticMixedPerturbation
open SeparableLogisticMixedGates SeparableLogisticMixedSensitivity SeparableLogisticShiftedShape
open SeparableLogisticShiftedStages

open SeparableLogisticMixedStages (Timing orbit)
open SeparableLogisticShiftedScale (frame)

lemma sensitivity {δ r v τ D : ℝ} {P N : ℕ} (S : Scale δ r v) (T : Timing δ τ P N)
    {β κ A β' κ' A' : ℝ} (hb : |β|≤1) (hk : |κ|≤1) (hA : A∈Set.Icc (0:ℝ) (1/32))
    (hb' : |β'|≤1) (hk' : |κ'|≤1) (hA' : A'∈Set.Icc (0:ℝ) (1/32))
    (ω ω' : ℕ → Tape) (hω : ∀ j,(ω j).small τ) (hω' : ∀ j,(ω' j).small τ)
    (dp : 0≤D) (db : |β-β'|≤D) (dk : |κ-κ'|≤D) (dA : |A-A'|≤D)
    (dω : ∀ j,(ω j).distLe (ω' j) (τ*D)) (j : ℕ) (hj : j≤N) :
    let f := frame δ r β κ
    let g := frame δ r β' κ'
    let h := f.s*v+A
    let h' := g.s*v+A'
    let p := orbit f h P ω j
    let q := orbit g h' P ω' j
    |(h-p.h)-(h'-q.h)| ≤ 600*j*δ*D ∧
      |p.y-q.y| ≤ δ/4096*D ∧ |p.x-q.x| ≤ τ*D ∧ |p.h-q.h| ≤ 2*D := by
  intro f g h h' p q
  obtain ⟨C,_⟩ := S.bounds hb hk
  obtain ⟨C',_⟩ := S.bounds hb' hk'
  have dc := S.lip hb hk hb' hk' dp db dk
  have vp : 0<v := pos_of_mul_pos_right (S.normal.trans_gt (by linarith only [S.tiny])) S.pos.le
  have hfree : |h-h'| ≤ (1+δ)*D := by
    have sc : |f.s*v-g.s*v| ≤ δ*D := by
      rw [← sub_mul,abs_mul,abs_of_pos vp]
      nlinarith only [mul_le_mul_of_nonneg_right dc.schur vp.le,
        mul_le_mul_of_nonneg_left (show δ*v≤1/214 by linarith only [S.pos,S.normal]) (by positivity [S.pos] : 0≤54*δ*D),mul_nonneg S.pos.le dp]
    exact (sum_diff sc dA).trans_eq (by ring)
  have small {k : ℕ} (hk : k≤N) : (k:ℝ)*δ ≤ 1/2^20 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) S.pos.le).trans T.count
  have close {k : ℕ} (hk : k≤N) {p q : State}
      (drop : |(h-p.h)-(h'-q.h)| ≤ 600*k*δ*D) : |p.h-q.h| ≤ 2*D := by
    rw [show p.h-q.h=(h-h')-((h-p.h)-(h'-q.h)) by ring]
    apply (abs_sub ..).trans
    nlinarith only [hfree,drop,mul_le_mul_of_nonneg_right (small hk) dp,
      mul_le_mul_of_nonneg_right S.tiny dp,dp]
  have τp := mul_nonneg T.noise.le dp
  have α : |f.a|≤1 := abs_le.mpr ⟨by change -1 ≤ 1-δ;linarith only [S.tiny],by change 1-δ ≤ 1;linarith only [S.pos]⟩
  induction j with
  | zero =>
    have zero : |(h-p.h)-(h'-q.h)| ≤ 600*(0:ℕ)*δ*D := by simp [p,q,orbit]
    refine ⟨zero,?_,?_,close hj zero⟩
    · change |(0:ℝ)-0| ≤ _;simp only [sub_zero,abs_zero];positivity [S.pos]
    · simpa only [p,q,orbit,sub_zero,abs_zero] using τp
  | succ j ih =>
    have inRange : j≤N := by omega
    let u := orbit f h P ω j
    let u' := orbit g h' P ω' j
    obtain ⟨dr,dy,dx,dh⟩ := ih inRange
    have inv := (invariants S T hb hk hA ω hω j inRange).2
    have inv' := (invariants S T hb' hk' hA' ω' hω' j inRange).2
    have tl : τ≤δ/100 := by linarith only [T.small,S.pos]
    obtain ⟨_,dt,ds⟩ := reset_lip C C' dp dc inv inv' tl (hω j) (hω' j) (dω j) dx dy dh
    let t := f.pulse u (ω j).pivot₃
    let t' := g.pulse u' (ω' j).pivot₃
    change |f.s*t-g.s*t'| ≤ _ at dt
    have eqp : p.h=u.h-f.s*t := height ..
    have eqq : q.h=u'.h-g.s*t' := height ..
    have drop : |(h-p.h)-(h'-q.h)| ≤ 600*((j+1:ℕ):ℝ)*δ*D := by
      rw [eqp,eqq,show (h-(u.h-f.s*t))-(h'-(u'.h-g.s*t'))=
        ((h-u.h)-(h'-u'.h))+(f.s*t-g.s*t') by ring]
      apply (abs_add_le ..).trans
      change |(h-u.h)-(h'-u'.h)| ≤ _ at dr
      rw [Nat.cast_add_one]
      nlinarith only [dr,dt]
    refine ⟨drop,?_,x_dist f g u u' (ω j) (ω' j) (dω j) P,close hj drop⟩
    let r0 := f.reset u (ω j).pivot₃ (ω j).pivot₁
    let r1 := g.reset u' (ω' j).pivot₃ (ω' j).pivot₁
    let ρ := (f.a^2)^P
    have ρp : 0≤ρ := pow_nonneg (sq_nonneg _) _
    have drift := decay_dist f g u u' (ω j) (ω' j) (dω j) α dc.angle P
    change |(p.y-q.y)-ρ*(r0.y-r1.y)| ≤ 2*(τ*D)*(1-ρ) at drift
    have damp : |ρ*(r0.y-r1.y)| ≤ 1/2^22*(67*δ*D) := by
      rw [abs_mul,abs_of_nonneg ρp]
      exact mul_le_mul T.tail ds (abs_nonneg _) (by norm_num)
    rw [show p.y-q.y=((p.y-q.y)-ρ*(r0.y-r1.y))+ρ*(r0.y-r1.y) by ring]
    apply (abs_add_le ..).trans
    nlinarith only [drift,damp,mul_nonneg τp ρp,mul_le_mul_of_nonneg_right T.small dp,
      mul_nonneg S.pos.le dp]

end LongTails.Proofs.SeparableLogisticShiftedPropagation

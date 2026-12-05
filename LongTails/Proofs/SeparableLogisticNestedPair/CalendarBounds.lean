import LongTails.Proofs.SeparableLogisticNestedPair.FiveCalendar

namespace LongTails.Proofs.SeparableLogisticNestedPair.Model

open SeparableLogisticMixedStages (Timing)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticMixedPivots (lower)
open ExpandedClock (rank)

variable {K P J : ℕ}

structure Windows (w : Model K P J) (τ t : ℝ) : Prop where
  scale : Scale w.δ w.r w.a
  time : Timing w.δ τ P K
  fit : w.gates.Fit τ t
  kp : 0<w.Kx
  ku : w.Kx≤1/10
  bp : 0<w.b
  bk : 100*w.b≤w.Kx
  hb : |w.h|≤w.b
  helper : w.g= -2*w.Kx+25*w.b/8
  tiny : 0≤t
  heat : 65536*t ≤ w.b*lower w.δ P
  depth : (1:ℝ)/2048≤(w.q^2)^J ∧ (w.q^2)^J≤1/1024

variable {w : Model K P J} {τ t : ℝ}

lemma Windows.positive (W : Windows w τ t) : 0<lower w.δ P := by
  dsimp [lower]
  positivity [W.scale.pos,show 0<1-w.δ by linarith only [W.scale.tiny]]

lemma block_lt (k : Fin K) (s : Fin (2*P)) : blockNo k s<K*(2*P) := by
  have h := Nat.mul_le_mul_right (2*P) (show k.val+1≤K from k.isLt)
  rw [Nat.add_mul,Nat.one_mul] at h
  unfold blockNo
  have := s.isLt;omega

lemma chart_at (W : Windows w τ t) (i : ℕ) (hi : i≤K*(2*P)) : GoodChart w.b (w.after i) := by
  have qlow : 1/2≤w.q := by dsimp [q];linarith only [W.ku]
  have qu : w.q≤1 := by dsimp [q];linarith only [W.kp]
  exact (calendar qlow qu W.bp W.positive W.tiny W.heat J W.depth
    (blocksAt w.δ w.r w.a w.gates) (K*(2*P)) (blocks_good W.scale W.time w.gates W.fit W.tiny)
    ⟨0,0⟩ ⟨le_rfl,le_rfl,by dsimp [mass];linarith only [W.bp]⟩).1 i hi

lemma aux_weight (W : Windows w τ t) (k : Fin K) (s : Fin (2*P)) (j : Fin J) (plus : Bool) :
    w.b*lower w.δ P/8192≤w.weight (.aux k s j plus) ∧ w.weight (.aux k s j plus)≤5*w.b := by
  have qlow : 1/2≤w.q := by dsimp [q];linarith only [W.ku]
  have qu : w.q≤1 := by dsimp [q];linarith only [W.kp]
  have A := (calendar qlow qu W.bp W.positive W.tiny W.heat J W.depth
    (blocksAt w.δ w.r w.a w.gates) (K*(2*P)) (blocks_good W.scale W.time w.gates W.fit W.tiny)
    ⟨0,0⟩ ⟨le_rfl,le_rfl,by dsimp [mass];linarith only [W.bp]⟩).2 (blockNo k s) (block_lt k s) j j.isLt
  dsimp only at A
  rw [at_no] at A
  cases plus
  · exact ⟨A.2.2.1,A.2.2.2.1⟩
  · exact ⟨A.1,A.2.1⟩

lemma third_weight (W : Windows w τ t) (k : Fin K) :
    2/5≤w.coreWeight k .third ∧ w.coreWeight k .third≤3/5 := by
  have A := W.fit.core
  have near := (SeparableLogisticShiftedStages.invariants W.scale W.time A.1 A.2.1 A.2.2.1 w.gates.source.inputs A.2.2.2 k k.isLt.le).2
  exact ((W.scale.bounds A.1 A.2.1).1.reset_bounds near
    (by linarith only [W.time.small,W.scale.pos]) (A.2.2.2 k)).1

lemma joint_weight (W : Windows w τ t) (k : Fin K) :
    3/10≤(w.middleMass k).p ∧ (w.middleMass k).p≤7/10 ∧
    3/10≤(w.middleMass k).m ∧ (w.middleMass k).m≤7/10 := by
  have path := chart_at W (k.val*(2*P)) (Nat.mul_le_mul_right _ k.isLt.le)
  let out := w.after (k.val*(2*P))
  have op : |out.p|≤w.b := by
    rw [abs_of_nonneg path.1];have cap:=path.2.2
    change out.p+out.m≤w.b/64 at cap
    linarith only [cap,path.2.1,W.bp]
  have om : |out.m|≤w.b := by
    rw [abs_of_nonneg path.2.1];have cap:=path.2.2
    change out.p+out.m≤w.b/64 at cap
    linarith only [cap,path.1,W.bp]
  have m1 := (weightRange W.scale W.time w.gates W.fit.core k .third).1.trans (third_weight W k).2
  have lim := mul_le_mul_of_nonneg_left m1 W.bp.le
  have tb : t≤w.b := by linarith only [W.heat,lim,W.bp]
  dsimp only [middleMass]
  rw [W.helper]
  exact resetBounds W.kp W.ku W.bp.le W.bk W.hb (third_weight W k) tb out (w.gates.mid k) op om (W.fit.mid k).1 (W.fit.mid k).2

lemma all_weights (W : Windows w τ t) (p : Pivot K P J) :
    w.b*lower w.δ P/8192≤w.weight p ∧ w.weight p≤3/4 := by
  cases p with
  | core k a =>
    have u := weightRange W.scale W.time w.gates W.fit.core k a
    have b1 : w.b≤1 := by linarith only [W.bk,W.ku]
    have lm := mul_le_of_le_one_left W.positive.le b1
    exact ⟨by change _≤gateWeight _ _ _ _ _ _;linarith only [u.1,lm,W.positive],u.2.trans (by norm_num)⟩
  | aux k s j plus =>
    have u := aux_weight W k s j plus
    exact ⟨u.1,u.2.trans (by linarith only [W.bk,W.ku])⟩
  | joint k plus =>
    have a := joint_weight W k
    have lm := (weightRange W.scale W.time w.gates W.fit.core k .third).1.trans (third_weight W k).2
    have m1 := mul_le_of_le_one_right W.bp.le (lm.trans (by norm_num))
    cases plus <;> simp only [weight,Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith only [a.1,a.2.1,a.2.2.1,a.2.2.2,m1,W.bk,W.ku]

end LongTails.Proofs.SeparableLogisticNestedPair.Model

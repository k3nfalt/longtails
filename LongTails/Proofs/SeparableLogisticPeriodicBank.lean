import LongTails.Proofs.SeparableLogisticPeriodicMix

namespace LongTails.Proofs.SeparableLogisticPeriodicBank

open scoped RealInnerProductSpace
open SeparableLogisticPeriodicSchedule SeparableLogisticPeriodicResponse SeparableLogisticPeriodicExtended
open SeparableLogisticPeriodicEmbedding SeparableLogisticPeriodicMix SeparableLogisticPeriodicReplay
open LongTails.Setups.SeparableLogisticLossGD

variable {T r:ℕ} {ι κ J:Type*} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq ι] [DecidableEq κ]

structure Bank (S:Schedule T r ι κ) (J:Type*) [Fintype J] where
  x : A ι κ r→EuclideanSpace ℝ J
  U : EuclideanSpace ℝ J
  w : EuclideanSpace ℝ J
  d : A ι κ r→EuclideanSpace ℝ J
  m : A ι κ r→ℕ
  k : ℕ
  g : ℝ
  c : ℝ
  B : ℝ
  P : ℝ
  odds : Fin T→ℝ
  gp : 0<g
  cg : g^2*c=1
  cap : 16+‖U‖^2≤c
  unit : ∀i,‖x i‖≤1
  one : ∀i,⟪U,x i⟫=1
  dual : ∀i j,⟪d i,x j⟫=if i=j then 1 else 0
  bp : 1≤B
  kp : 8≤(k:ℝ)
  count : 8*(∑i,(m i:ℝ))≤k
  warm : 8*(2/B)*‖w‖*(1+‖U‖)≤k
  size : 16≤P
  um : ‖U‖≤P
  dm : ∀i,‖d i‖≤P
  labels : (Fintype.card (Key (A ι κ r)):ℝ)≤P
  time : (T:ℝ)≤P
  mass : (∑s,S.a s)≤P
  hot : ∀t,base (fun i=>⟪w,x i⟫) S.a S.row (fun i j=>⟪x i,x j⟫) t (S.row t)=odds t
  cold : ∀t i,i≠S.row t → 20*Real.log P+2≤base (fun i=>⟪w,x i⟫) S.a S.row (fun i j=>⟪x i,x j⟫) t i
  dose : ∀t,B*m (S.row t)*Real.sigmoid (-(odds t))=S.a t
  anchor : 20*Real.log P+1≤B*((∑i,(m i:ℝ))+k+1)*g^2/2
  helper : 20*Real.log P+1≤B*((k:ℝ)-(∑i,(m i:ℝ)))/2-(∑s,S.a s)

variable {S:Schedule T r ι κ} (Q:Bank S J)

noncomputable def σ := 1/Q.P^12
noncomputable def original (i j:A ι κ r) := ⟪Q.x i,Q.x j⟫
noncomputable def logits (i:A ι κ r) := ⟪Q.w,Q.x i⟫
noncomputable def raw (v:Controller T r ι κ) := G S (original Q) (σ Q) v
noncomputable def scores (v:Controller T r ι κ) := bias S (logits Q) (σ Q) v
noncomputable def H (v:Controller T r ι κ) := K (fun i=>(Q.m i:ℝ)) Q.B Q.k Q.g (raw Q v) (scores Q v)

lemma delta_bound (v w:Controller T r ι κ) (i j:Key (A ι κ r)) :
    |H Q v i j-H Q w i j|≤(5*Q.P*σ Q)*‖v-w‖ := by
  have pp:0<Q.P:=lt_of_lt_of_le (by norm_num) Q.size
  have sp:0<σ Q:=by unfold σ;positivity
  have md:∑i,(Q.m i:ℝ)≤Q.k:=by linarith only [Q.count,Finset.sum_nonneg (s:=Finset.univ) (fun i _=>(Nat.cast_nonneg (Q.m i):0≤(Q.m i:ℝ)))]
  have eff:=effects S (original Q) (logits Q) sp.le pp.le Q.mass v w
  have est:=SeparableLogisticPeriodicContinuity.all_diff (g:=Q.g) (fun i=>(Q.m i:ℝ)) Q.bp (by linarith only [Q.kp] : 2≤(Q.k:ℝ)) (fun _=>by positivity) md
    (raw Q v) (raw Q w) (scores Q v) (scores Q w) eff.2.1 eff.1 (by positivity) (by positivity) i j
  apply est.trans
  nlinarith only [mul_le_mul_of_nonneg_right (show 1+2*Q.P+2≤5*Q.P by linarith only [Q.size]) (mul_nonneg sp.le (norm_nonneg (v-w)))]

lemma positive (v:Controller T r ι κ) (hv:box v) : Matrix.PosSemidef (fun i j:Option (A ι κ r)=>H Q v (some i) (some j)-Q.g^2) := by
  have pp:0<Q.P:=lt_of_lt_of_le (by norm_num) Q.size
  have sp:0<σ Q:=by unfold σ;positivity
  have small:=SeparableLogisticPeriodicContinuity.scales Q.size
  have vn:‖v‖≤1:=(pi_norm_le_iff_of_nonneg zero_le_one).mpr hv
  have base0:=baseline S (original Q) (logits Q) (σ Q)
  have labels:(Fintype.card (Option (A ι κ r)):ℝ)≤Q.P := by
    have c:=Q.labels
    simp only [Key,Fintype.card_option,Nat.cast_add,Nat.cast_one] at c ⊢
    linarith
  have grow:4*(1+Q.P)*(1+‖Q.U‖)≤16*Q.P^2 := by
    nlinarith only [Q.um,Q.size,mul_le_mul_of_nonneg_left Q.um pp.le,
      mul_nonneg (show 0≤Q.P-1 by linarith only [Q.size]) (show 0≤Q.P-1 by linarith only [Q.size])]
  apply reserve (fun i=>(Q.m i:ℝ)) (lt_of_lt_of_le (by norm_num) Q.bp) Q.kp (fun _=>by positivity) Q.count Q.x Q.d Q.unit Q.U Q.w Q.one
    Q.cap Q.cg Q.warm pp.le Q.dm Q.dual (fun i j:Option _=>H Q v (some i) (some j)) ?_ (e:=5*Q.P*σ Q) (by positivity) ?_ ?_
  · rintro (_|i) (_|j) <;> first | rfl | exact symm S (original Q) (σ Q) v (fun i j=>real_inner_comm _ _) _ _
  · intro i j
    have sub:=delta_bound Q v 0 (some i) (some j)
    simp only [sub_zero] at sub
    have stop:=sub.trans (mul_le_mul_of_nonneg_left vn (show 0≤5*Q.P*σ Q by positivity))
    simp only [H,K,full,raw,scores,base0.1,base0.2,mul_one] at stop
    exact stop
  · exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) labels 2) (by positivity))
      (pow_le_pow_left₀ (by positivity) grow 2) (sq_nonneg _) (by positivity)).trans small.2.2.2.2.2.1

lemma bounded (v:Controller T r ι κ) (hv:box v) : ∀i j,|H Q v i j|≤1 := by
  apply SeparableLogisticPeriodicExtended.bounded _ (positive Q v hv)
  · rintro (_|i)
    · rfl
    · change raw Q v i i≤1
      rw [raw,diag,original,real_inner_self_eq_norm_sq]
      nlinarith only [mul_self_le_mul_self (norm_nonneg _) (Q.unit i)]
  · have hh:=mul_le_mul_of_nonneg_left Q.cap (sq_nonneg Q.g)
    nlinarith only [hh,Q.cg,mul_nonneg (sq_nonneg Q.g) (sq_nonneg ‖Q.U‖),sq_nonneg Q.g]

end LongTails.Proofs.SeparableLogisticPeriodicBank

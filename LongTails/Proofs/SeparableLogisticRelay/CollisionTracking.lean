import LongTails.Proofs.SeparableLogisticRelay.CollisionFar
import LongTails.Proofs.SeparableLogisticRelay.CollisionWarm
import LongTails.Proofs.SeparableLogisticRelay.CollisionTail
namespace LogisticUniformCollision
namespace Replay
lemma nearScore {f:Frame} {B u:ℝ} {p q:State} (C:Coeff f) (b:0<B) (up:0≤u) (a:Close u p q)
    (dd:|f.d|≤1) :
    |p.X f B/B-q.X f B/B|≤2*u ∧ |p.Z f B/B-q.Z f B/B|≤11*u ∧
    |p.S f B/B-q.S f B/B|≤13*u := by
  have h:=motion a C up
  have x (w:State):w.X f B/B= -w.second f:=by dsimp [State.X];field_simp
  have v (w:State):w.Z f B/B=(w.add f 2 1 1).third f:=by dsimp [State.Z];field_simp
  have xx : |p.X f B/B-q.X f B/B|≤2*u := by rw [x,x,neg_sub_neg,abs_sub_comm];exact h.1
  have vv : |p.Z f B/B-q.Z f B/B|≤11*u :=by rw [v,v];exact h.2.2
  refine ⟨xx,vv,?_⟩
  have eq : p.S f B/B-q.S f B/B=(p.Z f B/B-q.Z f B/B)+f.d*(p.X f B/B-q.X f B/B) :=by unfold State.S;ring
  rw [eq]
  have m:=abs_add_le (p.Z f B/B-q.Z f B/B) (f.d*(p.X f B/B-q.X f B/B))
  rw [abs_mul] at m
  have d:=mul_le_mul_of_nonneg_right dd (abs_nonneg (p.X f B/B-q.X f B/B))
  linarith only [d,m,xx,vv]
lemma earlyStep {B m u:ℝ} {f:Frame} {t:ℕ} (C:Coeff f) (U:Region (State.nominal f t)) (b:0<B) (mp:0≤m)
    (tiny:2*m≤1/1000) (th:|f.θ-3/4|≤1/1000) (δ:f.δ∈Set.Icc (0:ℝ) (1/100000)) (k:f.k=4)
    (s:f.s∈Set.Icc (0:ℝ) (1/100000)) (ux:(State.nominal f t).X f B/B≤ -(2*m))
    (uz:(State.nominal f t).Z f B/B≤ -(2*m)) (dd:|f.d|≤1)
    (up:0≤u) (a:Close u (run B f t) (State.nominal f t)) (bound:11*(u+33*Real.exp (-(B*m)))≤m)
    (tail:Real.exp (-(B*m))<1/1000) :
    danger B f t<1/1000 := by
  have ne:=Real.exp_pos (-(B*m))
  have q:=nearScore C b up a dd
  have xor:(run B f t).X f B/B≤ -m :=by linarith only [(abs_le.mp q.1).2,ux,bound,up,ne]
  have xp : atX B f t≤Real.exp (-(B*m)):=by
    have ht: m≤(run B f t).second f :=by
      have eq:(run B f t).X f B/B= -(run B f t).second f:=by dsimp [State.X];field_simp
      linarith only [eq,xor]
    have p:=binary (B:=B) (y:=0) b.le (Or.inl ⟨rfl,ht⟩)
    change Real.sigmoid (-(B*(run B f t).second f))≤_
    simpa only [sub_zero,abs_of_nonneg (Real.sigmoid_pos _).le] using p
  have p:=hardPeriod U C b mp tiny th δ k s ux uz a up bound 3 (by norm_num)
  have a3 := motion p C (by positivity)
  have w3 : loc (State.nominal f t) f (idx 3 11) 0 0=(State.nominal f t).add f 2 1 1 :=by
    change (State.nominal f t).add f 2 (1+0) (1-0)=(State.nominal f t).add f 2 1 1;simp
  have eq:(State.nominal f t).Z f B/B=((State.nominal f t).add f 2 1 1).third f :=by dsimp [State.Z];field_simp
  rw [w3] at a3
  have lo:(orbit B f (run B f t) 3).third f≤ -m:=by
    norm_num only [Nat.cast_ofNat] at a3
    nlinarith only [(abs_le.mp a3.2.1).2,uz,eq,ne,up,bound]
  have dp : atD B f t≤Real.exp (-(B*m)):=by
    have p:=binary (B:=B) (y:=1) b.le (Or.inr ⟨rfl,lo⟩)
    change 1-Real.sigmoid (-(B*(orbit B f (run B f t) 3).third f))≤_
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sigmoid_lt_one _).le)] at p;linarith only [p]
  exact max_lt (xp.trans_lt tail) (dp.trans_lt tail)
end Replay
end LogisticUniformCollision

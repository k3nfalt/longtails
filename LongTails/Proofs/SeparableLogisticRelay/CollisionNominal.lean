import LongTails.Proofs.SeparableLogisticRelay.CollisionMap
namespace LogisticUniformCollision
namespace Model
noncomputable def u (r e:ℝ):ℝ:= -(1-r)/8+3*e*r
noncomputable def v (r e:ℝ):ℝ:= -(3/32)*(1-r)+(105/4)*e*r
lemma location {w:State} {r e:ℝ} (ls:w.lam=(2/19)*r-1/8) (es:w.E= -3*((1/152)+e)*r) :
    w.lam-w.E=u r e ∧ -(3/4)*(w.lam+1/4)-(35/4)*w.E=v r e := by
  rw [ls,es];unfold u v;constructor <;> ring
lemma approx {w:State} {f:Frame} {B r e t:ℝ} (bp:0<B) (T:0≤t)
    (ls:w.lam=(2/19)*r-1/8) (es:w.E= -3*((1/152)+e)*r)
    (δ:f.δ∈Set.Icc (0:ℝ) t) (θ:|f.θ-3/4|≤t) (k:f.k=4)
    (ll:|w.lam|≤1) (eb:|w.E|≤1) (h:|w.h+f.s|≤t) (K:|f.K|≤9) (b:|f.b|≤1) :
    |w.X f B/B-u r e|≤t ∧ |w.Z f B/B-v r e|≤40*t := by
  have af: |f.a-1|≤t := by dsimp [Frame.a];rw [show 1-f.δ-1= -f.δ by ring,abs_neg,abs_of_nonneg δ.1];exact δ.2
  have aa:=mul_le_mul af ll (abs_nonneg _) T
  rw [←abs_mul,mul_one] at aa
  obtain ⟨a,c⟩:=location ls es
  have uq:w.X f B/B=f.a*w.lam-w.E := by dsimp [State.X,State.second];field_simp;ring
  have vq:w.Z f B/B=(w.h+f.s)-f.b*(w.lam+1-f.θ)-f.K*(w.E-3*f.δ) := by
    dsimp [State.Z,State.third,State.add];rw [k];field_simp;ring
  have r1 : |f.b-3/4|≤5*t := by
    let v:=abs_add_le (f.θ-3/4) (4*f.δ)
    have Eq:f.b-3/4=f.θ-3/4+4*f.δ := by dsimp [Frame.b];rw [k];ring
    rw [Eq];rw [abs_mul,abs_of_nonneg δ.1,abs_of_nonneg (by norm_num : (0:ℝ)≤4)] at v
    linarith only [θ,δ.2,v]
  have r2: |f.K-35/4|≤t := by
    rw [show f.K-35/4=f.θ-3/4 by dsimp [Frame.K];rw [k];ring];exact θ
  have r3: |w.lam+1/4|≤2 := (abs_add_le ..).trans (by rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/4)];linarith only [ll])
  have g1:=mul_le_mul r1 r3 (abs_nonneg _) (by linarith only [T] : 0≤5*t)
  have g2:=mul_le_mul r2 eb (abs_nonneg _) T
  have g3:=mul_le_mul b θ (abs_nonneg _) zero_le_one
  have g4:=mul_le_mul K δ.2 δ.1 (by norm_num : (0:ℝ)≤9)
  rw [←abs_mul] at g1 g2 g3
  rw [←abs_of_nonneg δ.1,←abs_mul] at g4
  have z1:=abs_le.mp g1;have z2:=abs_le.mp g2;have z3:=abs_le.mp g3;have z4:=abs_le.mp g4
  have ht:=abs_le.mp h
  rw [uq,vq,←a,←c]
  constructor
  · simpa only [show f.a*w.lam-w.E-(w.lam-w.E)=(f.a-1)*w.lam by ring] using aa
  · rw [abs_le];constructor <;> nlinarith only [z1.1,z1.2,z2.1,z2.2,z3.1,z3.2,z4.1,z4.2,ht.1,ht.2,T]
end Model
end LogisticUniformCollision

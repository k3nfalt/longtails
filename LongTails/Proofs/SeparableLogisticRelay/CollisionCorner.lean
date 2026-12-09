import LongTails.Proofs.SeparableLogisticRelay.CollisionSweepBounds
namespace LogisticUniformCollision
namespace Replay
lemma localize {p:State} {f:Frame} {B η x d:ℝ} (_P:Region p) (_C:Coeff f)
    (s:Sweep B f p x d) (b:0<B) (d0:3/5≤f.d) (_d1:f.d≤1)
    (h:η≤1/1000000) (noise:100*Real.exp (-B/1000)≤η)
    (h1:Real.sigmoid (p.X f B)≤1/2) (x0:0≤x)
    (h3:Real.sigmoid (B*(orbit B f p 3).third f)≤1/2) (south: -(B*η)≤p.S f B) :
    -(4/1000000:ℝ)≤p.X f B/B ∧ p.X f B/B≤0 ∧ -(1/1000000:ℝ)≤p.Z f B/B ∧ p.Z f B/B≤1/1000000 := by
  let u:=p.X f B/B;let v:=p.Z f B/B
  have dp:0≤f.d:=by linarith only [d0]
  have up:u≤0:=div_nonpos_of_nonpos_of_nonneg (half h1) b.le
  have ez:=(abs_le.mp s.first).1
  have dn:v+f.d*x≤η := by
    apply (mul_le_mul_iff_left₀ b).mp
    rw [add_mul,show v*B=p.Z f B by dsimp [v];field_simp]
    nlinarith only [ez,half h3,mul_le_mul_of_nonneg_left noise b.le]
  have sl : -η≤v+f.d*u := by
    dsimp [u,v];rw [mul_div_assoc',←add_div,le_div_iff₀ b]
    simpa only [State.S,neg_mul,mul_comm B η] using south
  have vl : -η≤v := by linarith only [sl,mul_nonpos_of_nonneg_of_nonpos dp up]
  have vu : v≤η := by linarith only [dn,mul_nonneg dp x0]
  change _≤u ∧ u≤0 ∧ _≤v ∧ v≤_
  refine ⟨?_,up,by linarith only [h,vl],by linarith only [h,vu]⟩
  nlinarith only [sl,vu,h,mul_le_mul_of_nonpos_right d0 up]
lemma center {w:State} {f:Frame} {B:ℝ} (P:Region w) (b:0<B) (k:f.k=4)
    (t:|f.θ-3/4|≤1/1000000) (δ:f.δ∈Set.Icc (0:ℝ) (1/1000000))
    (s:f.s∈Set.Icc (0:ℝ) (1/1000000)) (h:w.h≤1/1000000)
    (ux : -(4/1000000:ℝ)≤w.X f B/B ∧ w.X f B/B≤0)
    (vx : -(1/1000000:ℝ)≤w.Z f B/B ∧ w.Z f B/B≤1/1000000) :
    -(20/1000:ℝ)≤w.lam ∧ w.lam≤ -(19/1000:ℝ) ∧
      -(20/1000:ℝ)≤w.E ∧ w.E≤ -(19/1000:ℝ) := by
  have ab:f.a=1-f.δ:=rfl
  have beta : |f.b-3/4|≤5/1000000 := by
    have y:=abs_add_le (f.θ-3/4) (4*f.δ)
    rw [show f.b-3/4=f.θ-3/4+4*f.δ by dsimp [Frame.b];rw [k];ring]
    rw [abs_mul,abs_of_nonneg δ.1,abs_of_pos (by norm_num : (0:ℝ)<4)] at y
    linarith only [δ.2,t,y]
  have kapp : |f.K-35/4|≤1/1000000 := by rw [show f.K-35/4=f.θ-3/4 by dsimp [Frame.K];rw [k];ring];exact t
  have regionL:|w.lam|≤1 := by rw [abs_le];constructor <;> linarith only [P.xl,P.xu]
  have regionE:|w.E|≤1 := by rw [abs_le];constructor <;> linarith only [P.el,P.eu]
  have tq:=abs_le.mp t
  have absB:|f.b|≤1:=by rw [abs_le];constructor <;> linarith only [(abs_le.mp beta).1,(abs_le.mp beta).2]
  have absK:|f.K|≤9:=by rw [abs_le];constructor <;> linarith only [(abs_le.mp kapp).1,(abs_le.mp kapp).2]
  have bnd:|w.lam+1/4|≤1 := by rw [abs_le];constructor <;> linarith only [P.xl,P.xu]
  have g1:=mul_le_mul beta bnd (abs_nonneg _) (by norm_num)
  have g2:=mul_le_mul kapp regionE (abs_nonneg _) (by norm_num)
  have g3:=mul_le_mul absB t (abs_nonneg _) zero_le_one
  have g4:=mul_le_mul absK δ.2 δ.1 (by norm_num)
  have g5:=mul_le_mul δ.2 regionL (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at g1 g2 g3
  rw [←abs_of_nonneg δ.1,←abs_mul] at g4 g5
  have u : w.X f B/B=(1-f.δ)*w.lam-w.E := by dsimp [State.X,State.second,Frame.a];field_simp;ring
  have v : w.Z f B/B=(w.h+f.s)-f.b*(w.lam+1-f.θ)-f.K*(w.E-3*f.δ) := by dsimp [State.Z,State.third,State.add];rw[k];field_simp;ring
  rw [u] at ux;rw [v] at vx
  obtain ⟨a1,a2⟩:=abs_le.mp g1;obtain ⟨b1,b2⟩:=abs_le.mp g2;obtain ⟨c1,c2⟩:=abs_le.mp g3
  obtain ⟨d1,d2⟩:=abs_le.mp g4;obtain ⟨e1,e2⟩:=abs_le.mp g5
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [a1,a2,b1,b2,c1,c2,d1,d2,e1,e2,ux.1,ux.2,vx.1,vx.2,P.hl,h,s.1,s.2]
end Replay
end LogisticUniformCollision

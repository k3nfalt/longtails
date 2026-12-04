import LongTails.Proofs.SeparableLogisticRelay.CollisionSweepBounds
namespace LogisticUniformCollision
namespace Replay
lemma stiffness {f:Frame} (k:f.k=4) (δ:f.δ∈Set.Icc (0:ℝ) (1/100000))
    (s:f.s∈Set.Icc (0:ℝ) f.δ) (th:f.θ∈Set.Icc (74/100:ℝ) (3/4)) :
    0≤f.z-f.d^2 ∧ f.z-f.d^2≤51*f.δ ∧ (3/5:ℝ)≤f.d ∧ f.d≤1 ∧ (8:ℝ)≤f.K := by
  have a:f.a∈Set.Icc (99/100:ℝ) 1 := by dsimp [Frame.a];constructor <;> linarith only [δ.1,δ.2]
  have aa:1-f.a^2=(1+f.a)*f.δ := by unfold Frame.a;ring
  have pos:0≤1-f.a^2:=by rw [aa];exact mul_nonneg (by linarith only [a.1]) δ.1
  have up:1-f.a^2≤2*f.δ:=by rw [aa];exact mul_le_mul_of_nonneg_right (by linarith only [a.2]) δ.1
  have sq:(f.θ+4)^2≤25 := by nlinarith only [mul_nonneg (by linarith only [th.2] : 0≤5-(f.θ+4)) (by linarith only [th.1] : 0≤5+(f.θ+4))]
  have st: f.z-f.d^2=f.s+(1-f.a^2)*(f.θ+4)^2 := by rw [←k];exact f.algebra.2.2
  rw [st];refine ⟨add_nonneg s.1 (mul_nonneg pos (sq_nonneg _)),?_,?_,?_,?_⟩
  · have z:=mul_le_mul up sq (sq_nonneg _) (mul_nonneg (by norm_num) δ.1)
    nlinarith only [z,s.2]
  · have z:=mul_le_mul a.1 th.1 (by norm_num) (by linarith only [a.1])
    dsimp only [Frame.d];rw [k];nlinarith only [z,δ.2]
  · have z:=mul_le_mul a.2 th.2 (by linarith only [th.1]) zero_le_one
    dsimp only [Frame.d];rw [k];nlinarith only [z,δ.1]
  · dsimp [Frame.K];rw [k];linarith only [th.1]
lemma charge {q:State} {f:Frame} {B x z:ℝ} (real:Sweep B f q x z)
    (b:0<B) (k:f.k=4) (δ:f.δ∈Set.Icc (0:ℝ) (1/100000))
    (s:f.s∈Set.Icc (0:ℝ) f.δ) (th:f.θ∈Set.Icc (74/100:ℝ) (3/4))
    (noise:440*Real.exp (-B/1000)≤f.δ/1000) (weak:z∈Set.Icc (0:ℝ) (1/1000)) :
    (q.S f B + State.C f B+f.d*State.A f B) - B*f.δ/10 ≤(orbit B f q 11).S f B ∧
    q.S f B + 60*B*f.δ ≤(orbit B f q 11).S f B := by
  obtain ⟨sl,su,dl,du,Kl⟩:=stiffness k δ s th
  have drift:=(abs_le.mp (drift_transfer real (by linarith only [dl]) du b.le)).1
  have zs:=mul_le_mul su weak.2 weak.1 (mul_nonneg (by norm_num) δ.1)
  have loss:=mul_le_mul_of_nonneg_left zs b.le
  have ghost:=mul_le_mul_of_nonneg_left noise b.le
  have up:(q.S f B+State.C f B+f.d*State.A f B)-B*f.δ/10≤(orbit B f q 11).S f B:=by
    nlinarith only [drift,loss,ghost,mul_nonneg b.le δ.1]
  refine ⟨up,?_⟩
  have a:f.a∈Set.Icc (0:ℝ) 1 := by dsimp [Frame.a];constructor <;> linarith only [δ.1,δ.2]
  have pos:0≤(f.θ+4)*(1+f.a):=mul_nonneg (by linarith only [th.1]) (by linarith only [a.1])
  have bound:(f.θ+4)*(1+f.a)≤10:=by
    nlinarith only [mul_le_mul (show f.θ+4≤5 by linarith only [th.2]) (show 1+f.a≤2 by linarith only [a.2]) (by linarith only [a.1]) (by norm_num : (0:ℝ)≤5)]
  have l:=mul_le_mul_of_nonpos_right bound (by linarith only [th.2] : 4*f.θ-3≤0)
  have mid:65≤(f.θ+f.k)*(1+f.a)*(4*f.θ-3)+4*(f.k-1)*(f.K+f.d):=by
    rw [k];nlinarith only [l,th.1,Kl,dl]
  have growth:=State.drift f B
  have term:=mul_le_mul_of_nonneg_left mid δ.1
  have mg:=mul_le_mul_of_nonneg_left (show 65*f.δ≤4*f.s+f.δ*((f.θ+f.k)*(1+f.a)*(4*f.θ-3)+4*(f.k-1)*(f.K+f.d)) by nlinarith only [term,s.1]) b.le
  nlinarith only [mg,growth,up,mul_nonneg b.le δ.1]
end Replay
end LogisticUniformCollision

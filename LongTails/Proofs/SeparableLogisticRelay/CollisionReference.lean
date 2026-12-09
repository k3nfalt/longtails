import LongTails.Proofs.SeparableLogisticRelay.CollisionParameters
namespace LogisticUniformCollision
namespace Param
lemma locbounds {J j:ℕ} {c e B:ℝ} (n:10^27≤V J) (cp:10^24*V J≤c) (ep:|e|≤μ)
    (b:0<B) (ratio:r j J≤1+μ) :
    let f:=frame (V J) c e
    let w:=State.nominal f j
    Region w ∧
    |w.X f B/B-Model.u (r j J) e|≤μ/1000 ∧
    |w.Z f B/B-Model.v (r j J) e|≤μ/20 ∧
    (-(126/1000:ℝ)≤w.lam ∧ w.lam≤ -(19/1000:ℝ) ∧ -(20/1000:ℝ)≤w.E ∧ w.E≤0) := by
  intro f w
  let N:=V J;let a:=r j J
  change a≤1+μ at ratio
  have np:0<N:=by dsimp only [N];linarith only [n]
  obtain ⟨δp,δu,δl,θ,θu,sp,sd,sn,k,C⟩:=main n cp ep
  obtain ⟨ls,es,hs⟩:=position (c:=c) (e:=e) np j
  change w.lam=2/19*a-1/8 at ls
  change w.E= -3*(1/152+e)*a at es
  change w.h=V j*f.s at hs
  have jp : 0≤V j:=by dsimp [V];positivity
  have ar : 0≤a := div_nonneg jp np.le
  have ja : V j=a*N:=by dsimp [a,r,N];field_simp
  have μp : 0≤μ:=by dsimp [μ];positivity
  have ev:=abs_le.mp ep
  have ee : 0≤1/152+e:=by dsimp only [μ] at ev;linarith only [ev.1]
  have fit : (1/152+e)*a≤(1/152+μ)*(1+μ):= mul_le_mul (by linarith only [ev.2]) ratio ar (by positivity)
  have lb : -(126/1000:ℝ)≤w.lam ∧ w.lam≤ -(19/1000:ℝ) :=by
    dsimp only [μ] at ratio
    constructor <;> linarith only [ls,ar,ratio]
  have eb : -(20/1000:ℝ)≤w.E ∧ w.E≤0 :=by
    dsimp only [μ] at fit
    constructor <;> nlinarith only [fit,es,mul_nonneg ee ar]
  have a2 : a≤2:=by dsimp only [μ] at ratio;linarith only [ratio]
  have hm : w.h+f.s≤μ/10000 :=by
    have v:=mul_le_mul_of_nonneg_right a2 np.le
    rw [←ja,two_mul] at v
    have v2:=mul_le_mul_of_nonneg_right v sp.le
    nlinarith only [v2,sn,sp,hs]
  have hp : 0≤w.h := hs ▸ mul_nonneg jp sp.le
  have reg : Region w:=by
    refine ⟨by linarith only [lb.1],by linarith only [lb.2],by linarith only [eb.1],by linarith only [eb.2],hp,?_⟩
    dsimp only [μ] at hm;linarith only [hm,sp]
  have size : 1/N≤μ/1000:=by
    rw [div_le_iff₀ np];dsimp only [μ];dsimp only [N] at *;linarith only [n]
  have t0:0≤μ/1000 := by positivity
  have sol:=Model.approx b t0 ls es ⟨δp.le,δu.trans size⟩ (θu.trans size) k
    (abs_le.mpr ⟨by linarith only [lb.1],by linarith only [lb.2]⟩)
    (abs_le.mpr ⟨by linarith only [eb.1],by linarith only [eb.2]⟩)
    (by rw [abs_of_nonneg (add_nonneg hp sp.le)];linarith only [hm,μp]) (by rw [abs_of_nonneg C.kk.1];exact C.kk.2)
    (by rw [abs_of_nonneg (by linarith only [C.bb.1])];linarith only [C.bb.2])
  exact ⟨reg,sol.1,by linarith only [sol.2,μp],lb.1,lb.2,eb⟩
end Param
end LogisticUniformCollision

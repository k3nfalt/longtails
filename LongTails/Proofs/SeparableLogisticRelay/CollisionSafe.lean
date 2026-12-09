import LongTails.Proofs.SeparableLogisticRelay.CollisionReady
import LongTails.Proofs.SeparableLogisticRelay.CollisionTracking
open LogisticUniformCollision.Replay
namespace LogisticUniformCollision
namespace Param
def geo (B m:ℝ) (f:Frame) (j:ℕ) : Prop := let w:=State.nominal f j; Region w ∧ w.X f B/B≤ -(2*m) ∧ w.Z f B/B≤ -(2*m)
lemma track {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ) {N:ℕ} (limit:N≤rounds B+1)
    (way:∀ j<N,geo B m (frame (V (rounds B)) c e) j) :
    let f:=frame (V (rounds B)) c e
    ∀ j≤N,Close (3*(time j:ℝ)*Real.exp (-(B*m))) (run B f j) (State.nominal f j) := by
  intro f
  obtain ⟨C,E,_,_,_,_⟩:=setup large cp ep
  have top:=E N limit
  exact warm C.coef C.bp (by norm_num [m,μ]) (by norm_num [m,μ])
    (by linarith only [C.fine]) ⟨C.delta.1,by linarith only [C.delta.2]⟩ C.order
    ⟨C.scale.1,by linarith only [C.scale.2,C.delta.2]⟩ _ (top.trans (by norm_num [m,μ])) way
lemma safe {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ) {t:ℕ} (limit:t≤rounds B)
    (way:∀ j≤t,geo B m (frame (V (rounds B)) c e) j) :
    danger B (frame (V (rounds B)) c e) t<1/1000 := by
  obtain ⟨C,E,_,dl,du,_⟩:=setup large cp ep
  have p:=track large cp ep (N:=t) (by omega) (fun j h=>way j h.le) t le_rfl
  have g:=way t le_rfl
  have small:=E (t+1) (by omega)
  have eq:(time (t+1):ℝ)=(time t:ℝ)+11:=by exact_mod_cast (by dsimp only [time];omega : time (t+1)=time t+11)
  rw [eq] at small
  have h:=error large
  have soft:Real.exp (-(B*m))<1/1000:=by
    have bound:=mul_le_mul_of_nonneg_right (show 1≤B by linarith only [large]) (Real.exp_pos (-(B*m))).le
    change B*Real.exp (-(B*m))≤1/10^22 at h
    linarith only [bound,h]
  exact earlyStep C.coef g.1 C.bp (by norm_num [m,μ]) (by norm_num [m,μ])
    (by linarith only [C.fine]) ⟨C.delta.1,by linarith only [C.delta.2]⟩ C.order
    ⟨C.scale.1,by linarith only [C.scale.2,C.delta.2]⟩ g.2.1 g.2.2
    (abs_le.mpr ⟨by linarith only [dl],du⟩) (by positivity) p
    (by dsimp only [m,μ] at small ⊢;nlinarith only [small]) soft
lemma referenceSafe {J j:ℕ} {c e B:ℝ} (n:10^27≤V J) (cp:10^24*V J≤c) (ep:|e|≤μ)
    (b:0<B) (ratio:r j J≤1+μ) (U:Model.u (r j J) e≤ -μ) (Z:Model.v (r j J) e≤ -μ) :
    geo B m (frame (V J) c e) j := by
  obtain ⟨reg,x,z,_⟩:=locbounds n cp ep b ratio
  refine ⟨reg,?_,?_⟩ <;> dsimp only [m,μ] at * <;> linarith only [(abs_le.mp x).2,(abs_le.mp z).2,U,Z]
lemma safeFar {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ) :
    let J:=rounds B; let f:=frame (V J) c e
    ∀ j≤shell J,geo B m f j := by
  intro J f j h
  obtain ⟨_,_,n,_,_,sj,all,far,_⟩:=counts large
  change shell J≤J at sj
  change ∀ j≤J+1,r j J≤1+μ at all
  obtain ⟨C,_,_,_,_,cv⟩:=setup large cp ep
  have np:0<V J:=by linarith only [n]
  have r0:0≤r j J:=div_nonneg (by dsimp [V];positivity) np.le
  have z:=Model.far (by norm_num [μ]) ep r0 (far j h)
  exact referenceSafe n cv ep C.bp (all j (by omega)) (by dsimp only [μ] at *;linarith only [z.1]) (by dsimp only [μ] at *;linarith only [z.2])
lemma safeLow {B c:ℝ} (large:10^50≤B) (cp:10^25*B≤c) :
    let J:=rounds B; let f:=frame (V J) c (-μ)
    ∀ j≤J+1,geo B m f j := by
  intro J f j h
  have ep:|-μ|≤μ:=by norm_num [μ]
  obtain ⟨_,_,n,_,_,_,all,_,_⟩:=counts large
  obtain ⟨C,_,_,_,_,cv⟩:=setup large cp ep
  have np:0<V J:=by linarith only [n]
  have r0:0≤r j J:=div_nonneg (by dsimp [V];positivity) np.le
  have z:=Model.early (by norm_num [μ]) (by norm_num [μ]) r0 (all j h)
  exact referenceSafe n cv ep C.bp (all j h) z.1 z.2
end Param
end LogisticUniformCollision

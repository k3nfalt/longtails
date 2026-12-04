import LongTails.Proofs.SeparableLogisticRelay.CollisionStart
import LongTails.Proofs.SeparableLogisticRelay.CollisionBarrier
namespace LogisticUniformCollision
namespace Param
open Replay
lemma prior {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ) {t:ℕ} (le:t≤rounds B)
    (start:shell (rounds B)≤t) :
    let J:=rounds B;let f:=frame (V J) c e
    (∀ j<t,danger B f j≤1/1000) → Region (run B f t) ∧ -(B*η)≤(run B f t).S f B ∧
     (State.nominal f t).S f B-B*μ-((t:ℝ)-(shell J:ℝ))*(B*f.δ/10)≤(run B f t).S f B :=by
  intro J f guards
  obtain ⟨C,_,h,_,_,_⟩:=setup large cp ep
  obtain ⟨u,beg,err⟩:=initial large cp ep
  exact history C start u beg err (fun j _ gt=>h j (by omega)) (fun j _ gt=>guards j gt)
lemma hardEnd {B c:ℝ} (large:10^50≤B) (cp:10^25*B≤c) :
    let J:=rounds B;let f:=frame (V J) c μ
    ∃ j≤J,1/1000≤danger B f j :=by
  intro J f
  by_contra! all
  have ep:|μ|≤μ:=by norm_num [μ]
  obtain ⟨C,_,_,_,_,cv⟩:=setup large cp ep
  obtain ⟨_,_,n,_,cap,sj,_,_,_⟩:=counts large
  change shell J≤J at sj
  have P:=prior large cp ep le_rfl sj (fun j jh=>(all j jh.le).le)
  have ceiling:=ceiling large cp ep f rfl J P.1 (all J le_rfl).le
  have last:=last large cp
  change 25*B*μ≤(State.nominal f J).S f B at last
  have np:0<V J:=by linarith only [n]
  have d : V J*f.δ=1/152+μ :=by dsimp [f,frame];field_simp
  have e : ((J:ℝ)-(shell J:ℝ))*f.δ≤3*μ:=by
    rw [Nat.cast_sub sj] at cap
    have z:=mul_le_mul_of_nonneg_right cap C.delta.1
    change ((J:ℝ)-(shell J:ℝ))*f.δ≤251*μ*V J*f.δ at z
    dsimp only [μ] at *;nlinarith only [z,d]
  have w:=mul_le_mul_of_nonneg_left e C.bp.le
  have positive:0<B*μ:= by dsimp [μ];positivity [C.bp]
  nlinarith only [P.2.2,last,w,ceiling,positive]
lemma firstPush {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ) {t:ℕ} (le:t≤rounds B) :
    let J:=rounds B;let f:=frame (V J) c e
    (∀ j<t,danger B f j<1/1000) → danger B f t=1/1000 → B/3000≤(run B f (t+1)).X f B :=by
  intro J f before eq
  have at0:shell J≤t :=by
    by_contra! bad
    have far:=safeFar large cp ep
    exact (safe large cp ep le (fun j hj=>far j (hj.trans bad.le))).ne eq
  have P:=prior large cp ep le at0 (fun j hj=>(before j hj).le)
  obtain ⟨C,_,h,_,_,_⟩:=setup large cp ep
  exact (stateStep C eq.le P.1 (h t (by omega)) P.2.1).2.2.2.1 eq
lemma late {B c:ℝ} (large:10^50≤B) (cp:10^25*B≤c) {t:ℕ} (le:t≤rounds B) :
    let f:=frame (V (rounds B)) c (-μ)
    danger B f t<1/1000 ∧ (run B f (t+1)).X f B≤ -8 :=by
  intro f
  have ep:|-μ|≤μ:=by norm_num [μ]
  obtain ⟨C,E,_,dl,du,_⟩:=setup large cp ep
  have way:=safeLow large cp
  have lim:=Nat.succ_le_succ le
  have fit:=track large cp ep lim (fun j hj=>way j (by omega)) (t+1) le_rfl
  have q:=nearScore C.coef C.bp (by positivity) fit (abs_le.mpr ⟨by linarith only [dl],du⟩)
  have st:=(way (t+1) lim).2.1
  have sm:=E (t+1) lim
  refine ⟨safe large cp ep le (fun j hj=>way j (by omega)),?_⟩
  let err:=3*(time (t+1):ℝ)*Real.exp (-(B*m))
  have diff:(run B f (t+1)).X f B/B-(State.nominal f (t+1)).X f B/B≤2*err:=(abs_le.mp q.1).2
  change (State.nominal f (t+1)).X f B/B≤ -(2*m) at st
  change 11*err≤μ/10000 at sm
  have cut:(run B f (t+1)).X f B/B≤ -m:=by dsimp only [m,μ] at st sm ⊢;linarith only [diff,st,sm]
  have g:=(div_le_iff₀ C.bp).mp cut
  dsimp only [m,μ] at g
  linarith only [g,large]
end Param
end LogisticUniformCollision

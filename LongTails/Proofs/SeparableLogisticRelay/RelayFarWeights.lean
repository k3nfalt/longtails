import LongTails.Proofs.SeparableLogisticRelay.CollisionCounts
namespace LogisticUniformCollision
namespace Replay
lemma farDanger {B m u:ℝ} {f:Frame} {t:ℕ} (C:Coeff f) (U:Region (State.nominal f t)) (b:0<B) (mp:0≤m)
    (tiny:2*m≤1/1000) (th:|f.θ-3/4|≤1/1000) (δ:f.δ∈Set.Icc (0:ℝ) (1/100000)) (k:f.k=4)
    (s:f.s∈Set.Icc (0:ℝ) (1/100000)) (ux:(State.nominal f t).X f B/B≤ -(2*m))
    (uz:(State.nominal f t).Z f B/B≤ -(2*m)) (dd:|f.d|≤1)
    (up:0≤u) (a:Close u (run B f t) (State.nominal f t)) (bound:11*(u+33*Real.exp (-(B*m)))≤m)
    (_tail:Real.exp (-(B*m))<1/1000) :
    danger B f t≤Real.exp (-(B*m)) := by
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
  exact max_le xp dp
end Replay
namespace Param
open Replay
lemma tail_far {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ) {t:ℕ} (limit:t≤rounds B)
    (way:∀ j≤t,geo B m (frame (V (rounds B)) c e) j) :
    danger B (frame (V (rounds B)) c e) t≤Real.exp (-(B*m)) := by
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
  exact farDanger C.coef g.1 C.bp (by norm_num [m,μ]) (by norm_num [m,μ])
    (by linarith only [C.fine]) ⟨C.delta.1,by linarith only [C.delta.2]⟩ C.order
    ⟨C.scale.1,by linarith only [C.scale.2,C.delta.2]⟩ g.2.1 g.2.2
    (abs_le.mpr ⟨by linarith only [dl],du⟩) (by positivity) p
    (by dsimp only [m,μ] at small ⊢;nlinarith only [small]) soft
end Param
end LogisticUniformCollision

import LongTails.Proofs.SeparableLogisticRelay.CollisionExit
namespace LogisticUniformCollision
namespace Param
open Replay
lemma sign_live {f:Frame} {q:State} {k:Kind} (s:signs f k q):∃ i,Replay.margin q f i≤0 :=by
  cases k with
  | second=>exact ⟨0,by change q.first≤0;linarith only [s.1]⟩
  | third=>exact ⟨1,by change q.second f≤0;linarith only [s.2]⟩
  | full=>exact ⟨1,by change q.second f≤0;linarith only [s.2.1]⟩
  | first=>exact ⟨0,by change q.first≤0;linarith only [s.1]⟩
lemma in_region {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ)
    {t:ℕ} (le:t≤rounds B) :
    let J:=rounds B;let f:=frame (V J) c e
    (∀j<t,danger B f j≤1/1000) → Region (run B f t) :=by
  intro J f guard
  by_cases early:t<shell (rounds B)
  · obtain ⟨C,E,h,_,_,cv⟩:=setup large cp ep
    obtain ⟨_,_,n,_,_,_,R,_,_⟩:=counts large
    have way:=safeFar large cp ep
    have fit:=track large cp ep (N:=t) (by omega) (fun j jh=>way j (by omega)) t le_rfl
    obtain ⟨_,_,_,thick⟩:=locbounds n cv ep C.bp (R t (by omega))
    have small:=E t (by omega)
    have h1:=abs_le.mp fit.x;have h2:=abs_le.mp fit.e
    have hs:=height f B (State.start f) (time t) C.scale.1
    have hi:0≤(run B f t).h:= (show 0≤(State.start f).h by change 0≤f.s/2;positivity [C.scale.1]).trans hs.1
    have hh:=h t (by omega)
    change -(126/1000:ℝ)≤(State.nominal f t).lam ∧ _ at thick
    let a:=3*(time t:ℝ)*Real.exp (-(B*m))
    change -a≤(run B f t).lam-(State.nominal f t).lam ∧ _ at h1
    change -a≤(run B f t).E-(State.nominal f t).E ∧ _ at h2
    change 11*a≤μ/10000 at small
    refine ⟨?_,?_,?_,?_,hi,?_⟩ <;> dsimp only [μ] at small <;> linarith only [thick.1,thick.2.1,thick.2.2.1,thick.2.2.2,h1.1,h1.2,h2.1,h2.2,small,hh,C.scale.1]
  · exact (prior large cp ep le (by omega) guard).1
lemma sweepLive {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ)
    {t:ℕ} (le:t≤rounds B) :
    let J:=rounds B;let f:=frame (V J) c e
    (∀j≤t,danger B f j≤1/1000) → ∀ i:Fin 11,∃ l,Replay.margin (orbit B f (run B f t) i) f l≤0 :=by
  intro J f guard i
  obtain ⟨C,_,_,_,_,_⟩:=setup large cp ep
  have U:=in_region large cp ep le (fun j h=>guard j h.le)
  obtain ⟨xp,zp,X,Z,_,_⟩:=edges B f t
  have xg:=And.intro xp ((le_max_left ..).trans (guard t le_rfl))
  have zg:=And.intro zp ((le_max_right ..).trans (guard t le_rfl))
  have ex:=Real.exp_pos (-B/1000)
  have sm:33*Real.exp (-B/1000)≤1/1000:=by linarith only [C.ghost,C.delta.2,ex]
  have th:|f.θ-3/4|≤1/1000:=by linarith only [C.fine]
  have δ:f.δ∈Set.Icc (0:ℝ) (1/100000):=⟨C.delta.1,by linarith only [C.delta.2]⟩
  have s:f.s∈Set.Icc (0:ℝ) (1/100000):=⟨C.scale.1,by linarith only [C.scale.2,C.delta.2]⟩
  by_cases eq:i=0
  · subst i;exact sign_live (initialSigns C.coef U)
  · have cl:=runs U C.coef (K:=11) le_rfl C.bp.le th δ C.order s xg zg X (fun _=>Z) sm i (by omega)
    have bound:3*(i:ℝ)*Real.exp (-B/1000)≤1/1000:=by
      have n:(i:ℝ)≤11:=by exact_mod_cast i.isLt.le
      nlinarith only [sm,mul_le_mul_of_nonneg_right n ex.le]
    exact sign_live (localSigns U C.coef i eq cl bound th δ C.order s xg zg)
end Param
end LogisticUniformCollision

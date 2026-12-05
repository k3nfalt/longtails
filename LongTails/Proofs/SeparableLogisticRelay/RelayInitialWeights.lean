import LongTails.Proofs.SeparableLogisticRelay.CollisionCounts
namespace LogisticUniformCollision.Param
open Replay Set
lemma old_binary {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ)
    {j:ℕ} (jJ:j≤rounds B) (safe:∀t≤j,danger B (frame (V (rounds B)) c e) t≤1/1000)
    (t:Fin 11) (i:Fin 3):
    let f:=frame (V (rounds B)) c e;let w:=run B f j
    let u:=weights B f (orbit B f w t.val) i
    let y:=prescribed (kind t) 0 0 i
    |u-y|≤Real.exp (-B/1000)+atX B f j+atD B f j:=by
  intro f w u y
  obtain ⟨C,_,_,_,_,_⟩:=setup large cp ep
  obtain ⟨xp,zp,X,Z,sx,sz⟩:=edges B f j
  have xg:=And.intro xp ((le_max_left ..).trans (safe j le_rfl))
  have zg:=And.intro zp ((le_max_right ..).trans (safe j le_rfl))
  have pos:=Real.exp_pos (-B/1000)
  have sm:33*Real.exp (-B/1000)≤1/1000:=by linarith only [C.ghost,C.delta.2,pos]
  have U:=in_region large cp ep jJ (fun t tj=>safe t tj.le)
  have d:f.δ∈Icc (0:ℝ) (1/100000):=⟨C.delta.1,by linarith only [C.delta.2]⟩
  have s:f.s∈Icc (0:ℝ) (1/100000):=⟨C.scale.1,by linarith only [C.scale.2,C.delta.2]⟩
  have th:|f.θ-3/4|≤1/1000:=by linarith only [C.fine]
  let x:=atX B f j;let z:=atD B f j
  have A:=runs U C.coef (K:=11) le_rfl C.bp.le th d C.order s xg zg X (fun _=>Z) sm t.val (by omega)
  have wsign:signs f (kind t) (orbit B f w t.val):=by
    by_cases h:t=0
    · subst t;change signs f .second w;exact initialSigns C.coef U
    · have n:(t.val:ℝ)≤11:=by exact_mod_cast (show t.val≤11 by omega)
      have b:3*(t.val:ℝ)*Real.exp (-B/1000)≤1/1000:=by nlinarith only [sm,mul_le_mul_of_nonneg_right n pos.le]
      exact localSigns U C.coef t h A b th d C.order s xg zg
  have xx (hh:kind t=.second):weights B f (orbit B f w t.val) 1=x:=by obtain rfl:=secondIndex t hh;exact X
  have zz (hh:kind t=.third):weights B f (orbit B f w t.val) 2=1-z:=by obtain rfl:=thirdIndex t hh;exact Z
  have H:=approximate C.bp.le wsign xx zz i
  have diff:|prescribed (kind t) x z i-y|≤x+z:=by
    have x0:0≤x:=xp;have z0:0≤z:=zp
    dsimp only [y]
    cases kt:kind t <;> fin_cases i <;> simp [prescribed,abs_of_nonneg x0,abs_of_nonneg z0] <;> linarith only [x0,z0]
  exact (abs_sub_le u (prescribed (kind t) x z i) y).trans (by linarith only [H,diff])
end LogisticUniformCollision.Param

import LongTails.Proofs.SeparableLogisticRelay.CollisionRaw
namespace LogisticUniformCollision
namespace Param
open Replay
lemma old {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ) {j:ℕ} (le:j≤rounds B):
    let f:=frame (V (rounds B)) c e;let w:=run B f j
    (∀ t≤j,danger B f t≤1/1000) → w.S f B≤1 ∧ w.S f B+1/32≤(run B f (j+1)).S f B :=by
  intro f w safe
  obtain ⟨C,_,_,dl,du,cv⟩:=setup large cp ep
  obtain ⟨_,vn,n,_,_,_,_,_,_⟩:=counts large
  obtain ⟨dp,_,lo,_,_,_,_,_,_,_⟩:=main n cv ep
  have dd:(1/200:ℝ)≤9*B*f.δ:=lo.trans (mul_le_mul_of_nonneg_right vn dp.le)
  have U:=in_region large cp ep le (fun t tj=>safe t tj.le)
  obtain ⟨xp,zp,X,Z,sx,sz⟩:=edges B f j
  have xg:=And.intro xp ((le_max_left ..).trans (safe j le_rfl))
  have zg:=And.intro zp ((le_max_right ..).trans (safe j le_rfl))
  have pos:=Real.exp_pos (-B/1000)
  have sm:33*Real.exp (-B/1000)≤1/1000:=by linarith only [C.ghost,C.delta.2,pos]
  have sp:=sweep U C.coef C.bp.le (by linarith only [C.fine]) ⟨C.delta.1,by linarith only [C.delta.2]⟩ C.order
    ⟨C.scale.1,by linarith only [C.scale.2,C.delta.2]⟩ xg zg X Z sm
  have top:=error large
  have het:=Real.exp_le_exp.mpr (show -B/1000≤ -(B*(μ/4)) by dsimp only [μ];linarith only [C.bp])
  have soft:=mul_le_mul_of_nonneg_left het C.bp.le
  have n1:=half (sx ▸ (by linarith only [xg.2]:atX B f j≤1/2))
  have n2:=half (sz ▸ (by linarith only [zg.2]:atD B f j≤1/2))
  have d:0≤f.d:=by linarith only [dl]
  have xy:=mul_nonneg (mul_nonneg C.bp.le d) xp
  have xz:=mul_nonpos_of_nonneg_of_nonpos d n1
  constructor
  · dsimp only [State.S,w];nlinarith only [(abs_le.mp sp.first).1,n2,xy,xz,top,soft]
  · have pay:=charge sp C.bp C.order ⟨C.delta.1,by linarith only [C.delta.2]⟩ C.scale C.phase C.ghost zg
    rw [run_succ];dsimp only [w];nlinarith only [dd,pay.2]
lemma separated {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ):
    let J:=rounds B;let f:=frame (V J) c e
    (∀j≤J,danger B f j≤1/1000) → ∀ j≤J, (run B f j).S f B+((J:ℝ)-(j:ℝ))/32≤1 :=by
  intro J f safe j jJ
  have inc (k:ℕ) (l:j≤k) (kJ:k≤J) : (run B f j).S f B+((k:ℝ)-(j:ℝ))/32≤(run B f k).S f B:=by
    induction k,l using Nat.le_induction with
    | base=>simp
    | succ k h ih=>
      have paid:=(old large cp ep (j:=k) (by omega) (fun i hi=>safe i (by omega))).2
      have prev:=ih (by omega)
      rw [Nat.cast_succ];linarith only [paid,prev]
  exact (inc J jJ le_rfl).trans (old large cp ep (j:=J) le_rfl safe).1
lemma damp_start {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ):
    let J:=rounds B;let f:=frame (V J) c e;let a:=shell J
    (run B f a).X f B≤ -Real.log B+2 ∧ (run B f a).Z f B≤ -Real.log B+2 :=by
  intro J f a
  obtain ⟨C,E,_,dl,du,_⟩:=setup large cp ep
  obtain ⟨_,_,_,_,_,l,_,_,_⟩:=counts large
  change a≤J at l
  have way:=safeFar large cp ep
  have fit:=track large cp ep (N:=a) (by omega) (fun j jn=>way j jn.le) a le_rfl
  let z:=3*(time a:ℝ)*Real.exp (-(B*m))
  have zh:0≤z:=by dsimp only [z];positivity
  have sm:=E a (by omega)
  change 11*z≤μ/10000 at sm
  have q:=nearScore C.coef C.bp zh fit (abs_le.mpr ⟨by linarith only [dl],du⟩)
  have ge:=way a le_rfl
  have nx:(run B f a).X f B/B≤ -m:=by
    have x:(run B f a).X f B/B-(State.nominal f a).X f B/B≤2*z:=(abs_le.mp q.1).2
    have n:(State.nominal f a).X f B/B≤ -(2*m):=ge.2.1
    dsimp only [m,μ] at sm n ⊢;linarith only [x,n,sm]
  have nz:(run B f a).Z f B/B≤ -m:=by
    have x:(run B f a).Z f B/B-(State.nominal f a).Z f B/B≤11*z:=(abs_le.mp q.2.1).2
    have n:(State.nominal f a).Z f B/B≤ -(2*m):=ge.2.2
    dsimp only [m,μ] at sm n ⊢;linarith only [x,n,sm]
  have o:=error large
  have hh:Real.log B-B*m≤0:=by
    rw [←Real.exp_le_one_iff,sub_eq_add_neg,Real.exp_add,Real.exp_log C.bp]
    change B*Real.exp (-(B*(μ/4)))≤1;linarith only [o]
  constructor <;> nlinarith only [(div_le_iff₀ C.bp).mp nx,(div_le_iff₀ C.bp).mp nz,hh]
lemma damp_window {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ) (lg:150≤Real.log B):
    let J:=rounds B;let f:=frame (V J) c e
    (∀ t≤J,danger B f t≤1/1000) → ∀ j,shell J≤j → j≤J → 100*(Real.log B+11)≤(J:ℝ)-(j:ℝ) →
      B*atX B f j≤8 ∧ B*atD B f j≤2^20 := by
  intro J f safe j ja jJ count
  let ok:=fun i=> (run B f i).X f B≤ -Real.log B+2 ∧ (run B f i).Z f B≤ -Real.log B+2
  have se (i:ℕ) (ij:i≤j) : (run B f i).S f B≤ -3*Real.log B-30:=by
    have d:=separated large cp ep safe i (ij.trans jJ)
    have a:(i:ℝ)≤j:=by exact_mod_cast ij
    linarith only [d,a,count,lg]
  have tr (i:ℕ) (l : shell J ≤ i) (ij:i≤j):ok i:=by
    induction i,l using Nat.le_induction with
    | base=>exact damp_start large cp ep
    | succ i h ih=>
      have p:=ih (Nat.le_of_succ_le ij)
      have u:=dampingStep large cp ep lg (j:=i) (by omega) (fun k kk=>safe k (by omega)) p.1 p.2 (se i (by omega))
      exact ⟨u.1,u.2.1⟩
  have p:=tr j ja le_rfl
  exact (dampingStep large cp ep lg jJ (fun k kk=>safe k (kk.trans jJ)) p.1 p.2 (se j le_rfl)).2.2
end Param
end LogisticUniformCollision

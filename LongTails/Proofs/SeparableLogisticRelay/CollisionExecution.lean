import LongTails.Proofs.SeparableLogisticRelay.CollisionGeometry
import LongTails.Proofs.SeparableLogisticThreeSamplePhysical
namespace LogisticUniformCollision
namespace Physical
open Replay Param LongTails.Proofs
open SeparableLogisticMixedWalk SeparableLogisticMixedRows SeparableLogisticMixedData SeparableLogisticExecution
open SeparableLogisticTrajectory LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace
def zero:State:=⟨0,0,0⟩
lemma first (B:ℝ) (f:Frame):realStep B f zero=State.start f :=by
  simp [realStep,weights,zero,State.first,State.second,State.third,State.add,State.start,Real.sigmoid_def]
  ring; simp
lemma compatible (f:Frame) (w:State) : scores (lift f) (Param.point f w)=Replay.margin w f := by
  funext i;fin_cases i
  · rfl
  · exact (read f w).1
  · exact (read f w).2
lemma rec (f:Frame) (w:State) (B:ℝ):Replay.margin (realStep B f w) f=exactStep (lift f) B (Replay.margin w f) :=by
  rw [←compatible,realStep,conjugate]
  funext i;rw [scores_add];rw [compatible]
  have eq (j:Fin 3):amounts (weights B f w 0) (weights B f w 1) (weights B f w 2) j=sigmoidAt B (Replay.margin w f) j:=by fin_cases j <;> rfl
  simp only [eq,exactStep]
lemma observed {p:Params} (hn:(p.n:ℕ)=3) (f:Frame) (B η:ℝ) (R:0<p.R) (h:3*B=η*p.R^2)
    (m:0≤(lift f).m) (s:0≤f.s) (j:ℕ) (i:Fin 3):
    let D:=observations hn (lift f)
    ⟪((step D η)^[j] 0),signed D (ind hn i)⟫=B*Replay.margin (orbit B f zero j) f i :=by
  intro D
  let e:=ind hn;let x:=fun i:Fin p.n=>embed hn (row (lift f) (e.symm i))
  let X:=fun (j:ℕ) (i:Fin 3)=>⟪SeparableLogisticTrajectory.point x B j,x (e i)⟫
  have rn:(p.n:ℝ)=3:=by exact_mod_cast hn
  have eq:η=B*(p.n:ℝ)/p.R^2:=by rw [rn,eq_div_iff (by positivity)];linarith only [h]
  have G (i j:Fin 3):⟪x (e i),x (e j)⟫=gram (lift f) i j:=by dsimp only [x];rw [e.symm_apply_apply,e.symm_apply_apply,LinearIsometry.inner_map_map,row_gram (lift f) m s]
  have stepX (j:ℕ):X (j+1)=exactStep (lift f) B (X j):=by
    funext i;change ⟪SeparableLogisticTrajectory.point x B j+_,x (e i)⟫=_
    rw [inner_add_left,sum_inner];simp only [real_inner_smul_left]
    rw [←e.sum_comp (fun a=>Real.sigmoid (-(B*⟪SeparableLogisticTrajectory.point x B j,x a⟫))*⟪x a,x (e i)⟫)]
    simp only [G];rfl
  have tr (j:ℕ):X j=Replay.margin (orbit B f zero j) f:=by
    induction j with
    | zero=>funext i;fin_cases i <;> simp [X,SeparableLogisticTrajectory.point,orbit,zero,Replay.margin,State.first,State.second,State.third]
    | succ j ih=>rw [stepX,ih,←rec];unfold orbit;rw [Function.iterate_succ_apply']
  rw [eq,SeparableLogisticNormalization.path_scaled D x R.ne' (signed_data hn (lift f)),SeparableLogisticNormalization.score_scaled D x R.ne' (signed_data hn (lift f)) B]
  exact congrArg (fun u:ℝ=>B*u) (congrFun (tr j) i)
lemma misses {p:Params} (hn:(p.n:ℕ)=3) (f:Frame) (B η:ℝ) (bp:0≤B) (R:0<p.R) (h:3*B=η*p.R^2)
    (m:0≤(lift f).m) (s:0≤f.s) (T:ℕ) (small:p.ε<1/6)
    (live:∀ t≤T,∃ i,Replay.margin (orbit B f zero t) f i≤0):
    let D:=observations hn (lift f)
    ∀ j≤T,p.ε<loss D ((stoppedStep D η)^[j] 0) :=by
  intro D
  have rn:(p.n:ℝ)=3:=by exact_mod_cast hn
  have fail (j:ℕ) (jt:j≤T):p.ε<loss D ((step D η)^[j] 0):=by
    obtain ⟨i,mi⟩:=live j jt
    have q:=SeparableLogisticActiveData.row_loss D ((step D η)^[j] 0) (ind hn i)
    rw [rn,observed hn f B η R h m s j i] at q
    have pos:=mul_nonpos_of_nonneg_of_nonpos bp mi
    have sig:Real.sigmoid 0≤Real.sigmoid (-(B*Replay.margin (orbit B f zero j) f i)):=Real.sigmoid_monotone (by linarith only [pos])
    rw [Real.sigmoid_zero] at sig
    linarith only [sig,q,small]
  intro j jt;rw [stopped_of_miss D η j (fun i it=>fail i (by omega))];exact fail j jt
end Physical
end LogisticUniformCollision

import LongTails.Proofs.SeparableLogisticRelay.RelayMarkedHistory
namespace LogisticUniformCollision.Warm
open Replay Param Set LongTails.Proofs.SeparableLogisticPlanarShooting
lemma word {B:ℝ} (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w)
    (ok:ℝ→Prop) (S:span (fun v=>((w v).X (f v) B+8)/16) ok)
    (T:ℕ) (adr:ℕ→Bool)
    (band:∀j<T,∀v,ok v→Corridor B (f v) (orbit B (f v) (w v) (3*j))):
    let p:=fun i v=>orbit B (f v) (w v) (3*i)
    let X:=fun i v=>(p i v).X (f v) B
    span (fun v=>(X T v+8)/16) (fun v=>ok v ∧ ∀i<T,|X i v|≤8 ∧
      r B (f v) (p i v) 0 1∈Icc (if adr i then 55/100 else 14/100:ℝ) (if adr i then 86/100 else 37/100)):=by
  intro p X
  let P:=fun j v=>ok v ∧ ∀i<j,|X i v|≤8 ∧ r B (f v) (p i v) 0 1∈Icc (if adr i then 55/100 else 14/100:ℝ) (if adr i then 86/100 else 37/100)
  have go (j:ℕ) (le:j≤T):span (fun v=>(X j v+8)/16) (P j):=by
    induction j with
    | zero=>
      obtain ⟨a,b,ab,e,h⟩:=S
      refine ⟨a,b,ab,e,?_⟩;intro v ev
      exact ⟨⟨(h v ev).1,fun i hi=>by omega⟩,(h v ev).2⟩
    | succ j ih=>
      have jt:j<T:=by omega
      have g:=choose f (p j) CF (iter f CF B w CW _) (P j) (fun v h=>band j jt v h.1) (ih jt.le) (adr j)
      have step (v:ℝ):p (j+1) v=orbit B (f v) (p j v) 3:=by dsimp only [p];rw [show 3*(j+1)=3*j+3 by omega,orbit_add]
      obtain ⟨a,b,ab,e,h⟩:=g
      have eq:(fun v=>(X (j+1) v+8)/16)=(fun v=>((orbit B (f v) (p j v) 3).X (f v) B+8)/16):=by funext v;dsimp only [X];rw [step]
      rw [eq];refine ⟨a,b,ab,e,?_⟩
      intro v ev;obtain ⟨⟨⟨o,raw⟩,ht⟩,out⟩:=h v ev
      refine ⟨⟨o.1,?_⟩,out⟩
      intro i li;by_cases e:i=j
      · subst i;exact ⟨raw,ht⟩
      · exact o.2 i (by omega)
  exact go T le_rfl
end LogisticUniformCollision.Warm

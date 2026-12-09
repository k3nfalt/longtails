import LongTails.Proofs.SeparableLogisticNominalScores
import LongTails.Proofs.SeparableLogisticShiftedCalibration

namespace LongTails.Proofs.SeparableLogisticCorrectedTrace

open SeparableLogisticMixedStages (Timing)
open SeparableLogisticMixedPivots (Gate mass lower)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticShiftedScale (frame base)
open SeparableLogisticShiftedOutput SeparableLogisticShiftedStages SeparableLogisticShiftedShooting
open SeparableLogisticShiftedCalibration (gateLog inverse)
open SeparableLogisticNominalScores (Action matrix amount schedule)
open SeparableLogisticClippedResidual (error residual)

structure Matched {J K P : ℕ} (word : Fin J→Fin 3→Action K P) (loc : Fin K×Gate P→Fin J×Fin 3)
    (w : Trace K P) (e : Fin J→Fin 3→ℝ) (δ r v τ B d ξ : ℝ) : Prop where
  box : w.inside τ
  start : let f := frame δ r w.β w.κ
          w.state δ r v K=f.advance ⟨0,0,0⟩ (8*v-1/2) (7*v) v
  small : ∀ s a,|e s a|≤ξ
  gate : ∀ j : Fin K,∀ G : Gate P,
    Real.sigmoid (-(B*(gateLog (w.inputs j) G+error (matrix δ r w) e (loc (j,G)).1 (loc (j,G)).2)))=
      amount δ r v w (.pivot j G)
  tail : ∀ s a,e s a=match (word s a).sign with
      | none => 0
      | some hot => residual B d hot ((schedule δ r v word loc).score w s a+error (matrix δ r w) e s a)

lemma exists_matched {δ r v τ B d ξ : ℝ} {K P J : ℕ} (S : Scale δ r v) (T : Timing δ τ P K)
    (word : Fin J→Fin 3→Action K P) (loc : Fin K×Gate P→Fin J×Fin 3) (bp : 0<B) (xi : 0<ξ)
    (small : 24*(J:ℝ)*ξ≤τ) (tu : τ≤1) (logit : -Real.log (lower δ P)≤B*τ/2)
    (heat : 8192≤B*τ) (box : Real.exp (-(B*d))≤ξ)
    (lip : B*Real.exp (-(B*d))*(768*(J:ℝ)+1)≤ξ/2) :
    ∃ w e,Matched word loc w e δ r v τ B d ξ := by
  let A := schedule δ r v word loc
  obtain ⟨x,hx,fix⟩ := SeparableLogisticCoupledBox.fixed S T A
    (SeparableLogisticNominalScores.regular S T word loc) bp xi (by positivity) small tu logit heat box lip
  let y (i : Cell K P) := x (.inl i)
  let w := tape y
  let e := SeparableLogisticCoupledBox.errors x
  let f := frame δ r w.β w.κ
  let q := w.state δ r v K
  have hy : y∈Set.Icc (lo K P τ) (hi K P τ) := ⟨fun i => hx.1 (.inl i),fun i => hx.2 (.inl i)⟩
  have Q := inside T.noise.le y hy
  have C := (S.bounds Q.1 Q.2.1).1
  have vp : 0<v := pos_of_mul_pos_right (S.normal.trans_gt (by linarith only [S.tiny])) S.pos.le
  have mpos : 0<f.m := S.pos.trans_le C.m_range.1
  have s0 : -q.x/(v*δ^2)=w.β := congrFun fix (.inl (.inl 0))
  have s1 : -q.y/(f.m*v*δ)=w.κ := congrFun fix (.inl (.inl 1))
  have s2 : f.s*v+w.A-q.h=w.A := congrFun fix (.inl (.inl 2))
  have B0 := (div_eq_iff (by positivity [S.pos] : v*δ^2≠0)).mp s0
  have B1 := (div_eq_iff (by positivity [S.pos] : f.m*v*δ≠0)).mp s1
  refine ⟨w,e,Q,?_,fun s a => abs_le.mpr ⟨hx.1 (.inr (s,a)),hx.2 (.inr (s,a))⟩,?_,?_⟩
  · change q=f.advance ⟨0,0,0⟩ (8*v-1/2) (7*v) v
    obtain ⟨e₁,e₂,e₃⟩ := f.junction v
    ext
    · rw [e₁];change q.x=(8-7*(1-δ)-(base δ+δ^2*w.β))*v-1/2
      nlinarith only [B0,S.offset]
    · rw [e₂];change q.y=f.m*(7-(7+δ*w.κ))*v
      nlinarith only [B1]
    · rw [e₃];linarith only [s2]
  · intro j G
    let E := error (matrix δ r w) e (loc (j,G)).1 (loc (j,G)).2
    have raw := congrFun fix (.inl (.inr (j,G)))
    change w.nextLogit δ r v B j G-E=y (.inr (j,G)) at raw
    have g : gateLog (w.inputs j) G=y (.inr (j,G)) := by
      cases G with
      | third => simp [gateLog,w,tape,fill,SeparableLogisticShiftedShooting.read]
      | initial => simp [gateLog,w,tape,fill,SeparableLogisticShiftedShooting.read]
      | pair i b => cases b <;> simp [gateLog,w,tape,fill,SeparableLogisticShiftedShooting.read]
    have eq : gateLog (w.inputs j) G+E=w.nextLogit δ r v B j G := by linarith only [g,raw]
    have inv := (invariants S T Q.1 Q.2.1 Q.2.2.1 w.inputs Q.2.2.2 j j.isLt.le).2
    have range := SeparableLogisticMixedPivots.range T C inv (Q.2.2.2 j) G
    have mp : 0<lower δ P := by dsimp only [lower];positivity [S.pos,show 0<1-δ by linarith only [S.tiny]]
    change Real.sigmoid (-(B*(gateLog (w.inputs j) G+E)))=_
    rw [eq]
    exact inverse bp ⟨mp.trans_le range.1,range.2.trans_lt (by norm_num)⟩
  · intro s a
    exact (congrFun fix (.inr (s,a))).symm

end LongTails.Proofs.SeparableLogisticCorrectedTrace

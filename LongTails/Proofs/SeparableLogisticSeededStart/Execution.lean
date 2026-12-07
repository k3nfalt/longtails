import LongTails.Proofs.SeparableLogisticSeededStart.Data
import LongTails.Proofs.SeparableLogisticSeededStart.Tail
import LongTails.Proofs.SeparableLogisticRepeatedHorizon

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticReversePath
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticSeededStart
set_option maxHeartbeats 1500000 in
lemma stoppedTrace {p:Params} {r m T:ℕ} {c σ s M a B δ d err:ℝ} {θ:Fin r→ℝ} {x:Fin r→Point p}
    (K:Kit x θ c σ s m M) (v:(Fin r ⊕ (Fin m × Option Bool)) ≃ Fin p.n)
    (rp:0 < p.R)(gp:0 < p.γ)(price:‖K.V‖=p.R/p.γ)(sz:∀i,‖x i‖=1)(ml:0 < m)
    (ap:0 ≤ a)(am:a ≤ 1)(bp:0 ≤ B)(sl:9/10 ≤ s)(su:s ≤ 1)(sp:256 ≤ σ)
    (eq:M=(m:ℝ)*((T:ℝ)+1))(mu:M ≤ m*σ/8)(Mmin:10 ≤ M)(reserve:1/2048 ≤ M*(1/(64*σ)))
    (ss:s=1-((r:ℝ)-1)*a)(gram:∀i j,⟪x i,x j⟫=column a i j)(zn:∀i,0 ≤ θ i)
    {cal:List (Fin r)} {u:Fin r→ℝ} (tr:trace a B δ err cal u θ)
    (dust:(T:ℝ)*(p.n:ℝ)*Real.exp (-(B*(1/(16*σ)))) ≤ d)(db:d ≤ 1/(16*σ))
    (e:ℕ→ℝ) (e0:d ≤ e 0)
    (es:∀t<cal.length,(3*(m:ℝ))*Real.exp (-(B*(1/(64*σ))))+(1+(r:ℝ)*B)*e t+err ≤ e (t+1))
    (room:∀t ≤ cal.length,(∑i,|u i|)+((cal.length:ℝ)-t)*(2*Real.log (2/δ)/B)+(r:ℝ)*e t ≤ 1/32768)
    (tiny:3*(m:ℝ)*cal.length*Real.exp (-(B*(1/(64*σ)))) ≤ min (1/(64*σ)) (1/(32768*(r:ℝ))))
    (acc:(p.n:ℝ)*p.ε < 1/2) (tailAcc:∀t<cal.length,(p.n:ℝ)*p.ε < δ/2-B*e t):
    ∃D:Instance p,∀t ≤ cal.length,p.ε < loss D.val ((stoppedStep D.val (B*(p.n:ℝ)/p.R^2))^[t] 0) := by
  classical
  let X:=rows K
  let tag:=tagOf v
  let P:=point (X ∘ tag) B
  have onto:Function.Surjective tag:=covers ml v
  obtain ⟨D,actual⟩:=actualData K tag onto rp gp sz price
  have sz' (i):‖X i‖ ≤ 1:=by
    cases i with
    | inl i => exact (sz i).le
    | inr k => cases k with | none => exact K.unit.le | some b => exact K.bounded b
  have bound (i j):|⟪X i,X j⟫| ≤ 1:=(abs_real_inner_le_norm ..).trans (by simpa using mul_le_mul (sz' i) (sz' j) (norm_nonneg _) zero_le_one)
  have ss':s=1-((Fintype.card (Fin r):ℝ)-1)*a:=by simpa using ss
  obtain ⟨start,cold,early⟩:=burnEnd K T tag onto bp (by exact_mod_cast ml : 1 ≤ (m:ℝ)) sl sp eq mu ss' gram sz' zn
    (counted v) (by simpa using dust) db
  let y:=fun j:Fin m × Option Bool=>X (.inr j.2)
  let P':=fun t:ℕ=>P (T+1+t)
  have card:(Fintype.card (Fin m × Option Bool):ℝ)=3*(m:ℝ):=by simp;ring
  have pair (j i):-(1/M) ≤ ⟪y j,x i⟫:=by
    cases eqj:j.2 with
    | none => simp only [y,eqj,X,rows,K.clean];linarith only [one_div_nonneg.mpr (by linarith only [Mmin] : 0 ≤ M)]
    | some b => simp only [y,eqj,X,rows,K.cross];rw [←neg_div];apply div_le_div_of_nonneg_right _ (by linarith only [Mmin]);linarith only [su,zn i]
  have step (t:ℕ) (_:t<cal.length) : P' (t+1)=P' t+(∑i,Real.sigmoid (-(B*⟪P' t,x i⟫)) • x i)+
      (∑j,Real.sigmoid (-(B*⟪P' t,y j⟫)) • y j) := by
    change P (T+1+t)+(∑i,Real.sigmoid (-(B*⟪P' t,X (tag i)⟫)) • X (tag i))=_
    rw [sumTag v (fun j=>Real.sigmoid (-(B*⟪P' t,X j⟫)) • X j)]
    exact (add_assoc ..).symm
  have hit:=afterBurn x y (P (T+1)) s M ap am ss' sl Mmin reserve gram pair
    (fun j i=>bound (.inr j.2) (.inl i)) (fun j i=>(abs_le.mp (bound (.inr j.2) (.inr i.2))).1) bp tr start
    (fun j=>cold j.2) e e0 (by simpa only [card,Fintype.card_fin] using es)
    (by simpa only [Fintype.card_fin] using room) (by simpa only [card,Fintype.card_fin] using tiny) P' (by simp [P']) step
  refine ⟨D,?_⟩
  intro t tm
  have miss (v:ℕ) (vm:v≤t) : p.ε<loss D.val ((LongTails.Proofs.SeparableLogisticExecution.step D.val (B*(p.n:ℝ)/p.R^2))^[v] 0) := by
    have pos : ∃i,(p.n:ℝ)*p.ε<Real.sigmoid (-(B*⟪P v,X (tag i)⟫)) := by
      by_cases v0:v<(T+1)
      · obtain ⟨i,fire⟩:=early v v0
        exact ⟨i,acc.trans_le fire⟩
      · let j:=v-(T+1)
        have vj : (T+1)+j=v := by dsimp [j];omega
        have time : j<cal.length := by dsimp [j];omega
        obtain ⟨i,fi⟩:=hit j time
        obtain ⟨i',eq⟩:=onto (.inl i)
        refine ⟨i',?_⟩
        rw [eq,←vj]
        exact (tailAcc j time).trans_le fi
    obtain ⟨i,row⟩:=pos
    have hval:=LongTails.Proofs.SeparableLogisticActiveData.row_loss D.val ((B/p.R) • P v) i
    rw [score_scaled D.val (X ∘ tag) rp.ne' actual B (P v) i] at hval
    rw [path_scaled D.val (X ∘ tag) rp.ne' actual]
    apply lt_of_lt_of_le _ hval
    rw [lt_div_iff₀ (by exact_mod_cast p.n.pos:0<(p.n:ℝ))]
    simpa only [mul_comm,Function.comp_apply] using row
  rw [stopped_of_miss D.val _ t (fun j h=>miss j h.le)]
  exact miss t le_rfl

end LongTails.Proofs.SeparableLogisticSeededStart

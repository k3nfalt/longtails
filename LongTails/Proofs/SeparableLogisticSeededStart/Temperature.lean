import LongTails.Proofs.SeparableLogisticSparseCycle.Temperature
import LongTails.Proofs.SeparableLogisticSeededStart.Execution
import LongTails.Proofs.SeparableLogisticAlternatingStart.Temperature

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticSimplexWitness
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticPairedClock.Steps
namespace LongTails.Proofs.SeparableLogisticSeededStart

set_option maxHeartbeats 1200000 in
lemma allSteps {p:Params} {r m:ℕ} (ml:0 < m)(rr:2 ≤ r)(N:(p.n:ℕ)=r+3*m)
    (rp:0 < p.R)(gp:0 < p.γ) {s a c σ Q:ℝ}(price:(p.R/p.γ)^2=c)
    (ha:0 < a)(au:a ≤ 1)(ss:s=1-((r:ℝ)-1)*a)(sl:9/10 ≤ s)(su:s ≤ 1)
    (se:σ=c-(r:ℝ)/s)(sp:256 ≤ σ)(room:1024*(r:ℝ) ≤ m*σ)
    (qp:1024 ≤ Q)(aff:4 ≤ a*Q)(nq:1024*(p.n:ℝ) ≤ Q)(sq:64*σ ≤ Q)
    (ep:0 < p.ε)(eu:p.ε < Real.log 2)(risk:(p.n:ℝ)*p.ε*Q^12 ≤ 1)
    (cal:List (Fin r))(tq:(cal.length:ℝ)+4 ≤ Q)(u:Fin r→ℝ)(un:∀i,0 ≤ u i)
    (us:(∑i,u i) ≤ 1/131072)(ready:above a (2*(1/Q^2)) cal u)(B:ℝ)(bp:0 < B):
    ∃I:Instance p,∀j ≤ cal.length,p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
  have sumcol(i:Fin r):∑j,column a i j=s:=by
    have symm(j:Fin r):column a i j=column a j i:=by simp [column,eq_comm]
    have id:=LongTails.Proofs.SeparableLogisticHelper.gram_sum a (fun _:Fin r=>(1:ℝ)) i
    simp only [one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at id
    simp_rw [symm];rw [id,ss];ring
  have net:LongTails.Proofs.SeparableLogisticObtuse.Network (column a : Fin r→Fin r→ℝ) a s:=by
    refine ⟨fun i j=>by simp [column,eq_comm],fun i=>by simp [column],sumcol,?_,?_,by linarith only [sl],ha.le⟩
    · intro i j ne;simp [column,ne]
    · intro i j;by_cases eq:j=i
      · simp [column,eq]
      · simp [column,eq,abs_of_pos ha,au]
  have pv (l:List (Fin r))(v:Fin r→ℝ)(q:ℝ)(ok:above a q l v):LongTails.Proofs.SeparableLogisticObtuse.pivots (column a) q l v:=by
    induction l generalizing v with
    | nil => trivial
    | cons i l ih => exact ⟨ok.1,ih _ ok.2⟩
  exact LongTails.Proofs.SeparableLogisticSparseCycle.allSteps ml rr N rp gp price (column a) net ha au sl su se sp room qp aff nq sq ep eu risk cal tq u un us (pv _ _ _ ready) B bp

end LongTails.Proofs.SeparableLogisticSeededStart

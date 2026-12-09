import LongTails.Proofs.SeparableLogisticRelay.CollisionExecution
import LongTails.Proofs.SeparableLogisticRelay.RelayBalanced
namespace LogisticUniformCollision.Balanced
open Replay Real Set
lemma active_pair {B:ℝ} {f:Frame} {w:State} (a:0≤f.a) (A:ℝ) (cap:U f w B≤A):
    ∃i:Fin 3,1/(1+A)≤weights B f w i:=by
  have up:0<U f w B:=Real.exp_pos _
  have ap:0<A:=up.trans_le cap
  have site (s:ℝ) (neg:s≤0):1/(1+A)≤R (U f w B) s:=by
    apply one_div_le_one_div_of_le (by positivity)
    have prod:=mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr neg) up.le
    linarith only [prod,cap]
  by_cases raw:u f w B≤0
  · exact ⟨0,by rw [(pair f w B).1];exact site _ raw⟩
  · refine ⟨1,?_⟩;rw [(pair f w B).2];exact site _ (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a) (le_of_not_ge raw))
end LogisticUniformCollision.Balanced
namespace LogisticUniformCollision.Physical
open Replay Param LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs LongTails.Proofs.SeparableLogisticMixedData
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticMixedRows
lemma pulse_misses {p:Params} (hn:(p.n:ℕ)=3) (f:Frame) (B η:ℝ) (R:0<p.R) (h:3*B=η*p.R^2)
    (m:0≤(lift f).m) (s:0≤f.s) (k:ℕ) (live:∀ j≤k,∃i,3*p.ε<weights B f (orbit B f zero j) i):
    let D:=observations hn (lift f)
    ∀ j≤k,p.ε<loss D ((stoppedStep D η)^[j] 0):=by
  intro D
  have n:(p.n:ℝ)=3:=by exact_mod_cast hn
  have fail (j:ℕ) (t:j≤k):p.ε<loss D ((step D η)^[j] 0):=by
    obtain ⟨i,q⟩:=live j t
    have cost:=SeparableLogisticActiveData.row_loss D ((step D η)^[j] 0) (ind hn i)
    rw [n,observed hn f B η R h m s j i] at cost
    have sp:=SeparableLogisticActiveData.sigmoid_le_loss (B*Replay.margin (orbit B f zero j) f i)
    have eq:weights B f (orbit B f zero j) i=Real.sigmoid (-(B*Replay.margin (orbit B f zero j) f i)):=by fin_cases i <;> rfl
    rw [eq] at q;linarith only [cost,q,sp]
  intro j hj;rw [stopped_of_miss D η j (fun i hi=>fail i (by omega))]
  exact fail j hj
end LogisticUniformCollision.Physical

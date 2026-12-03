import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticAccuracyRange

open LongTails.Proofs.SeparableLogisticBudget

open MeasureTheory
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTuning

namespace OracleTemplate.SeparableLogisticLossGD

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  if Real.log 2 ≤ p.ε then 0 else if p.R^2 ≤ 2*p.γ^2 then 1
  else if Real.log 2-p.ε ≤ 1/32 then ⌈1024*(p.R/p.γ)^2*(Real.log 2-p.ε)⌉₊
  else if 7*p.R ≤ 10*p.γ ∧ (p.n : ℝ)*p.ε < Real.log 2 then ⌈4*(p.n : ℝ)*(1-2*(p.γ/p.R)^2)⌉₊+6 else
    let c := (p.R/p.γ)^2
    let L := Real.log (16*c*max (p.n : ℝ) (1/p.ε))
    let J := ⌊max (16*(p.n : ℝ)*c) (128*c^2)⌋₊+1
    let K := ⌊L/Real.log (1+1/(8*c))⌋₊+2
    let S := ⌈16*(p.n : ℝ)*c⌉₊+(⌊L/Real.log (1+1/(256*c))⌋₊+2)^(⌊8*c⌋₊+1)+1
    min S (min (1+2*J*K^((p.n : ℕ)-2)) ⌈2144*c*min (max (p.n : ℝ) (1/Real.sqrt p.ε)) (Real.log (2/p.ε)/p.ε)⌉₊)

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  refine ⟨algorithm,?_,?_⟩
  · intro p hp D O hO
    change Params at p
    change Instance p at D
    apply Filter.Eventually.of_forall
    intro s
    change loss D.val (execute O (gd p (rate p)) (fun _ => budget p (0 : Fin 1)) s.1 s.2) ≤ p.ε
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled D hp.2.1
    have ha := accuracy D hp.1 hp.2.1
    dsimp only at ha
    rw [finite_formula hR hp.2.1 hp.1,sparse_formula] at ha
    apply (congrArg (loss D.val) (execute_stopped p D (rate p) O hO
      (budget p (0 : Fin 1)) s.1 s.2)).le.trans
    exact ha
  · intro p hp
    obtain ⟨D⟩ := hp.2.2
    exact ⟨rate p,positive_rate D hp.1 hp.2.1,rfl⟩

end OracleTemplate.SeparableLogisticLossGD

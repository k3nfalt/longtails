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
  if p.R^2 ≤ 2*p.γ^2 then 1
  else if Real.log 2-p.ε ≤ 1/32 then ⌈1024*(p.R/p.γ)^2*(Real.log 2-p.ε)⌉₊
  else if 7*p.R ≤ 10*p.γ then
    let β := 1-2*(p.γ/p.R)^2
    ⌈2^24*β*min (p.n : ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε)⌉₊+6 else
    let c := (p.R/p.γ)^2
    let H := 1/Real.sqrt p.ε
    let L := Real.log (16*c*max (p.n : ℝ) (1/p.ε))
    let W := 9*c*Real.log (260*c*L) ≤ Real.log (p.n : ℝ)
    let M := min (if W then (p.n : ℝ) else max (p.n : ℝ) H) (Real.log (2/p.ε)/p.ε)
    let B := ⌈2144*c*M⌉₊
    let J := ⌊max (16*(p.n : ℝ)*c) (128*c^2)⌋₊+1
    let K := ⌊L/Real.log (1+1/(8*c))⌋₊+2
    let S := ⌈16*(p.n : ℝ)*c⌉₊+(⌊L/Real.log (1+1/(256*c))⌋₊+2)^(⌊8*c⌋₊+1)+1
    min B (min (1+2*J*K^((p.n : ℕ)-2)) S)

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  refine ⟨algorithm,?_,?_⟩
  · intro p hp D O hO
    change Params at p
    change Instance p at D
    apply Filter.Eventually.of_forall
    intro s
    change loss D.val (execute O (gd p (rate p)) (fun _ => budget p (0 : Fin 1)) s.1 s.2) ≤ p.ε
    obtain ⟨⟨hε,hγ,_⟩,he⟩ := hp
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled D hγ
    have ha := accuracy D hε hγ
    dsimp only at ha
    rw [ite_eq_right (not_le.mpr he),finite_formula hR hγ hε,sparse_formula] at ha
    apply (congrArg (loss D.val) (execute_stopped p D (rate p) O hO
      (budget p (0 : Fin 1)) s.1 s.2)).le.trans
    apply LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ _ ha
    unfold budget
    dsimp only
    split
    · exact le_rfl
    next h =>
      split
      · exact le_rfl
      next _ =>
        split
        · exact le_rfl
        next _ =>
          have hsq : 1 ≤ (p.R/p.γ)^2 := by
            rw [div_pow,le_div_iff₀ (sq_pos_of_pos hγ)]
            nlinarith only [lt_of_not_ge h,sq_nonneg p.γ]
          have hu := LongTails.Proofs.SeparableLogisticAccuracyRange.profile_budget
            (H := 1/Real.sqrt p.ε) (ε := p.ε) hsq (show 1 ≤ (p.n : ℝ) by exact_mod_cast p.n.pos)
            (count (p.γ/(2*p.R)) (min (1/2) ((p.n : ℝ)*p.ε/2)) p.n p.n)
          rw [sparse_formula,finite_formula hR hγ hε] at hu
          exact hu
  · intro p hp
    obtain ⟨⟨hε,hγ,⟨D⟩⟩,_⟩ := hp
    exact ⟨rate p,positive_rate D hε hγ,rfl⟩

end OracleTemplate.SeparableLogisticLossGD

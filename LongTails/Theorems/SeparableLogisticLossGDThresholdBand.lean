import LongTails.Theorems.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticBinomialGroupFormula

open MeasureTheory
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace OracleTemplate.SeparableLogisticLossGDThresholdBand

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p i =>
  let n : ℝ := p.n
  let c := (p.R/p.γ)^2
  let r := ⌊c⌋₊-3
  let k : ℝ := r+2
  let C := k+n^2/((n-k)^2-k)
  let Y := Real.log (4*(c+1)/p.ε)
  let X := Y/Real.log (4/max p.ε (c-C))
  if 6<c ∧ 2^30*k^4≤n ∧ n*p.ε<Real.log 2 ∧ c≤C+1/(128*n) then
    ⌈8*(c+1)*n+8*(1+Real.log (4*(c+1)))*
      (((⌊3*Y⌋₊+1+r).choose r:ℝ)+((⌊15*X⌋₊+1+r+1).choose (r+1):ℝ))⌉₊
  else OracleTemplate.SeparableLogisticLossGD.budget p i

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  classical
  obtain ⟨mk,good,allowed⟩:=OracleTemplate.SeparableLogisticLossGD.result
  let band : Params → Prop := fun p =>
    6<(p.R/p.γ)^2 ∧ 2^30*(((⌊(p.R/p.γ)^2⌋₊-3:ℕ):ℝ)+2)^4≤(p.n:ℝ) ∧ (p.n:ℝ)*p.ε<Real.log 2 ∧
      (p.R/p.γ)^2≤(((⌊(p.R/p.γ)^2⌋₊-3:ℕ):ℝ)+2)+(p.n:ℝ)^2/(((p.n:ℝ)-(((⌊(p.R/p.γ)^2⌋₊-3:ℕ):ℝ)+2))^2-
        (((⌊(p.R/p.γ)^2⌋₊-3:ℕ):ℝ)+2))+1/(128*(p.n:ℝ))
  let η : Params → ℝ := fun p =>
    LongTails.Algorithms.SeparableLogisticBinomialGroupRate.rate p (⌊(p.R/p.γ)^2⌋₊-3)
  have inner (p : Params) (hp : spec.valid p) (h : band p) (D : Instance p)
      (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
      0<η p ∧ ∀ (s : (gd p (η p)).Seed) (ξ : (j : ℕ) → O.Seed j),
        loss D.val (execute O (gd p (η p)) (budget p) s ξ)≤p.ε := by
    obtain ⟨cp,large,acc,near⟩:=h
    have r3 : 0<⌊(p.R/p.γ)^2⌋₊-3 := by
      have : 6≤⌊(p.R/p.γ)^2⌋₊ := (Nat.le_floor_iff (by linarith only [cp])).mpr (by norm_num;linarith only [cp])
      omega
    have hb : budget p=fun _=>_ := funext fun i=>ite_eq_left (⟨cp,large,acc,near⟩ : _ ∧ _ ∧ _ ∧ _)
    rw [hb]
    exact LongTails.Proofs.SeparableLogisticBinomialGroupFormula.upper D hp.1.2.1 hp.1.1
      (acc.le.trans (by linarith only [Real.log_le_sub_one_of_pos zero_lt_two]))
      (⌊(p.R/p.γ)^2⌋₊-3) r3 large near O hO
  refine ⟨fun p=>if band p then gd p (η p) else mk p,?_,?_⟩
  · intro p hp D O hO
    by_cases h : band p
    · have key : ∀ A : Algorithm (Point p) (Point p × Bool) (Point p) 1,A=gd p (η p) →
          spec.successful p D (fun seed : A.Seed × ((k : ℕ) → O.Seed k)=>
            execute O A (budget p) seed.1 seed.2)
            ⟨(A.law : Measure _).prod (O.law : Measure _),inferInstance⟩ := by
        rintro _ rfl
        apply Filter.Eventually.of_forall
        intro s
        exact (inner p hp h D O hO).2 s.1 s.2
      exact key _ (ite_eq_left h)
    · have hb : budget p=OracleTemplate.SeparableLogisticLossGD.budget p := funext fun i=>ite_eq_right h
      have key : ∀ A : Algorithm (Point p) (Point p × Bool) (Point p) 1,A=mk p →
          spec.successful p D (fun seed : A.Seed × ((k : ℕ) → O.Seed k)=>
            execute O A (budget p) seed.1 seed.2)
            ⟨(A.law : Measure _).prod (O.law : Measure _),inferInstance⟩ := by
        rintro _ rfl
        rw [hb]
        exact good p hp D O hO
      exact key _ (ite_eq_right h)
  · intro p hp
    by_cases h : band p
    · obtain ⟨D⟩:=hp.1.2.2
      have key : ∀ A : Algorithm (Point p) (Point p × Bool) (Point p) 1,A=gd p (η p) →
          spec.allowedAlgorithm p A := by
        rintro _ rfl
        exact ⟨η p,(inner p hp h D (LongTails.Proofs.SeparableLogisticLowerExecution.exactOracle D)
          (fun _ _ _=>rfl)).1,rfl⟩
      exact key _ (ite_eq_left h)
    · have key : ∀ A : Algorithm (Point p) (Point p × Bool) (Point p) 1,A=mk p →
          spec.allowedAlgorithm p A := by
        rintro _ rfl
        exact allowed p hp
      exact key _ (ite_eq_right h)

end OracleTemplate.SeparableLogisticLossGDThresholdBand

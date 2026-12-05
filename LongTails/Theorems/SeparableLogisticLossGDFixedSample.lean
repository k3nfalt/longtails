import LongTails.Theorems.SeparableLogisticLossGDBinomialRank
import LongTails.Proofs.SeparableLogisticThreeReach

open MeasureTheory
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace OracleTemplate.SeparableLogisticLossGDFixedSample

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p i =>
  let n : ℝ := p.n
  let g := p.γ/(2*p.R)
  let m := min (1/2) (n*p.ε/2)
  let U := 2*n/g^2
  let K := ⌊Real.log (U/m)/Real.log (1+g^2/2)⌋₊+1
  let J := ⌊Real.log (U/max (n/2) (U*m))/Real.log (1+g^2/2)⌋₊+1
  let L := ⌊2*(48*(1/g^2))*(4+20*Real.log (1/(g*m/4)))*(Real.log (1+1/g^2*U/(g*m/4))+1)+
    (4+8*(1/g^2)*Real.log (1/(g*m/4)))⌋₊+2
  let N := ⌈U⌉₊+1+J*(2*(p.n:ℕ)*(L*(K+1)^((p.n:ℕ)-4)))
  if 4≤(p.n:ℕ) then min N (OracleTemplate.SeparableLogisticLossGDBinomialRank.budget p i)
  else OracleTemplate.SeparableLogisticLossGDBinomialRank.budget p i

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  classical
  obtain ⟨mk,good,allowed⟩:=OracleTemplate.SeparableLogisticLossGDBinomialRank.result
  let Bo : Params → ℕ := fun p=>OracleTemplate.SeparableLogisticLossGDBinomialRank.budget p (0:Fin 1)
  let Nf : Params → ℕ := fun p=>
    LongTails.Algorithms.SeparableLogisticFixedSample.count (p.γ/(2*p.R))
      (min (1/2) ((p.n:ℝ)*p.ε/2)) p.n p.n
  let η : Params → ℝ := fun p=>
    LongTails.Algorithms.SeparableLogisticFixedSample.scale (p.γ/(2*p.R))
      (min (1/2) ((p.n:ℝ)*p.ε/2)) p.n (Nf p)*(p.n:ℝ)/p.R^2
  let band : Params → Prop := fun p => 4≤(p.n:ℕ)
  let use : Params → Prop := fun p => band p ∧ Nf p<Bo p
  have one (i : Fin 1) : i=0 := Subsingleton.elim _ _
  have inner (p : Params) (hp : spec.valid p) (h : band p) (D : Instance p)
      (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
      0<η p ∧ ∀ (s : (gd p (η p)).Seed) (ξ : (j : ℕ) → O.Seed j),
        loss D.val (execute O (gd p (η p)) (fun _=>Nf p) s ξ)≤p.ε := by
    have hR := (LongTails.Proofs.SeparableLogisticNormalization.rows_scaled D hp.1.2.1).1
    have hN : 0<(p.n:ℝ) := by exact_mod_cast p.n.pos
    have hm : 0<min (1/2) ((p.n:ℝ)*p.ε/2) := lt_min (by norm_num) (by have := hp.1.1;positivity)
    constructor
    · apply div_pos _ (sq_pos_of_pos hR);apply mul_pos _ hN
      exact (div_pos (by norm_num) hm).trans_le (le_max_left _ _)
    · intro s ξ
      obtain ⟨j,hj,hh⟩ := LongTails.Proofs.SeparableLogisticThreeReach.reaches D hp.1.2.1 hp.1.1 h
      rw [execute_stopped p D _ O hO]
      exact stopped_reaches _ _ hj.le hh
  have mine (p : Params) (h : use p) : budget p=fun _=>Nf p := funext fun i=>by
    rw [one i]
    exact (ite_eq_left h.1).trans (min_eq_left h.2.le)
  have theirs (p : Params) (h : ¬use p) :
      budget p=OracleTemplate.SeparableLogisticLossGDBinomialRank.budget p :=
    funext fun i=>by
      rw [one i]
      by_cases b : band p
      · exact (ite_eq_left b).trans (min_eq_right (not_lt.mp fun lt=>h ⟨b,lt⟩))
      · exact ite_eq_right b
  refine ⟨fun p=>if use p then gd p (η p) else mk p,?_,?_⟩
  · intro p hp D O hO
    by_cases h : use p
    · have key : ∀ A : Algorithm (Point p) (Point p × Bool) (Point p) 1,A=gd p (η p) →
          spec.successful p D (fun seed : A.Seed × ((k : ℕ) → O.Seed k)=>
            execute O A (budget p) seed.1 seed.2)
            ⟨(A.law : Measure _).prod (O.law : Measure _),inferInstance⟩ := by
        rintro _ rfl
        apply Filter.Eventually.of_forall
        intro s
        rw [mine p h]
        exact (inner p hp h.1 D O hO).2 s.1 s.2
      exact key _ (ite_eq_left h)
    · have key : ∀ A : Algorithm (Point p) (Point p × Bool) (Point p) 1,A=mk p →
          spec.successful p D (fun seed : A.Seed × ((k : ℕ) → O.Seed k)=>
            execute O A (budget p) seed.1 seed.2)
            ⟨(A.law : Measure _).prod (O.law : Measure _),inferInstance⟩ := by
        rintro _ rfl
        rw [theirs p h]
        exact good p hp D O hO
      exact key _ (ite_eq_right h)
  · intro p hp
    by_cases h : use p
    · obtain ⟨D⟩:=hp.1.2.2
      have key : ∀ A : Algorithm (Point p) (Point p × Bool) (Point p) 1,A=gd p (η p) →
          spec.allowedAlgorithm p A := by
        rintro _ rfl
        exact ⟨η p,(inner p hp h.1 D (LongTails.Proofs.SeparableLogisticLowerExecution.exactOracle D)
          (fun _ _ _=>rfl)).1,rfl⟩
      exact key _ (ite_eq_left h)
    · have key : ∀ A : Algorithm (Point p) (Point p × Bool) (Point p) 1,A=mk p →
          spec.allowedAlgorithm p A := by
        rintro _ rfl
        exact allowed p hp
      exact key _ (ite_eq_right h)

end OracleTemplate.SeparableLogisticLossGDFixedSample

import LongTails.Theorems.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticBinomialGroupFormula
import LongTails.Proofs.SeparableLogisticLevelFormula

open MeasureTheory
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace OracleTemplate.SeparableLogisticLossGDBinomialRank

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p i =>
  let n : ℝ := p.n
  let c := (p.R/p.γ)^2
  let r := ⌊c⌋₊-3
  let k : ℝ := r+2
  let C := k+n^2/((n-k)^2-k)
  let Y := Real.log (4*(c+1)/p.ε)
  let w := Real.log (4*(c+1))
  let N : ℕ :=
    if 2^30*k^4≤n ∧ c≤C+1/(128*n) then
      let X := Y/Real.log (4/max p.ε (c-C))
      ⌈8*(c+1)*n+8*(1+w)*
        (((⌊3*Y⌋₊+1+r).choose r:ℝ)+((⌊15*X⌋₊+1+r+1).choose (r+1):ℝ))⌉₊
    else
      let s := if c≤k+1+1/256 then r-1 else r
      let X := Y/Real.log (4/max p.ε (c-((s:ℝ)+4)))
      ⌈8*(c+1)*n+8*(1+w)*
        ((1+3*Y)*((⌊2*Y⌋₊+⌊11*X⌋₊+s+3).choose s:ℝ)+
          ((11*X+5)*(11*X+1)+2+3*Y)*((⌊11*X⌋₊+1+s).choose s:ℝ))⌉₊
  if 6<c ∧ n*p.ε<Real.log 2 ∧ (2^30*k^4≤n ∨ c≤k+1+1/256) then
    min N (OracleTemplate.SeparableLogisticLossGD.budget p i)
  else OracleTemplate.SeparableLogisticLossGD.budget p i

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  classical
  obtain ⟨mk,good,allowed⟩:=OracleTemplate.SeparableLogisticLossGD.result
  let Bo : Params → ℕ := fun p=>OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)
  let Nf : Params → ℕ := fun p=>
  let n : ℝ := p.n
    let c := (p.R/p.γ)^2
    let r := ⌊c⌋₊-3
    let k : ℝ := r+2
    let C := k+n^2/((n-k)^2-k)
    let Y := Real.log (4*(c+1)/p.ε)
    let w := Real.log (4*(c+1))
    let N : ℕ :=
      if 2^30*k^4≤n ∧ c≤C+1/(128*n) then
        let X := Y/Real.log (4/max p.ε (c-C))
        ⌈8*(c+1)*n+8*(1+w)*
          (((⌊3*Y⌋₊+1+r).choose r:ℝ)+((⌊15*X⌋₊+1+r+1).choose (r+1):ℝ))⌉₊
      else
        let s := if c≤k+1+1/256 then r-1 else r
        let X := Y/Real.log (4/max p.ε (c-((s:ℝ)+4)))
        ⌈8*(c+1)*n+8*(1+w)*
          ((1+3*Y)*((⌊2*Y⌋₊+⌊11*X⌋₊+s+3).choose s:ℝ)+
            ((11*X+5)*(11*X+1)+2+3*Y)*((⌊11*X⌋₊+1+s).choose s:ℝ))⌉₊
    N
  let R : Params → ℕ := fun p=>⌊(p.R/p.γ)^2⌋₊-3
  let band : Params → Prop := fun p =>
    6<(p.R/p.γ)^2 ∧ (p.n:ℝ)*p.ε<Real.log 2 ∧
      (2^30*((R p:ℝ)+2)^4≤(p.n:ℝ) ∨ (p.R/p.γ)^2≤((R p:ℝ)+2)+1+1/256)
  let near : Params → Prop := fun p => 2^30*((R p:ℝ)+2)^4≤(p.n:ℝ) ∧
    (p.R/p.γ)^2≤((R p:ℝ)+2)+(p.n:ℝ)^2/(((p.n:ℝ)-((R p:ℝ)+2))^2-((R p:ℝ)+2))+1/(128*(p.n:ℝ))
  let edge : Params → Prop := fun p => (p.R/p.γ)^2≤((R p:ℝ)+2)+1+1/256
  let use : Params → Prop := fun p => band p ∧ Nf p<Bo p
  let η : Params → ℝ := fun p =>
    if near p then LongTails.Algorithms.SeparableLogisticBinomialGroupRate.rate p (R p)
    else LongTails.Algorithms.SeparableLogisticLevelRate.rate p (if edge p then R p-1 else R p)
  have one (i : Fin 1) : i=0 := Subsingleton.elim _ _
  have inner (p : Params) (hp : spec.valid p) (h : band p) (D : Instance p)
      (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
      0<η p ∧ ∀ (s : (gd p (η p)).Seed) (ξ : (j : ℕ) → O.Seed j),
        loss D.val (execute O (gd p (η p)) (fun _=>Nf p) s ξ)≤p.ε := by
    obtain ⟨cp,acc,_⟩:=h
    have fl : 6≤⌊(p.R/p.γ)^2⌋₊ :=
      (Nat.le_floor_iff (by linarith only [cp])).mpr (by norm_num;linarith only [cp])
    have r3 : 3≤R p := by dsimp only [R];omega
    have top : (p.R/p.γ)^2≤(R p:ℝ)+4 := by
      have hi:=Nat.lt_floor_add_one ((p.R/p.γ)^2)
      have e : ((R p:ℕ):ℝ)=(⌊(p.R/p.γ)^2⌋₊:ℝ)-3 := by
        dsimp only [R];rw [Nat.cast_sub (by omega)];norm_num
      linarith only [hi,e]
    have acc' : (p.n:ℝ)*p.ε≤1 :=
      acc.le.trans (by linarith only [Real.log_le_sub_one_of_pos zero_lt_two])
    by_cases nr : near p
    · have h:=LongTails.Proofs.SeparableLogisticBinomialGroupFormula.upper D hp.1.2.1 hp.1.1 acc'
        (R p) (by omega) nr.1 nr.2 O hO
      have hη : η p=LongTails.Algorithms.SeparableLogisticBinomialGroupRate.rate p (R p) := ite_eq_left nr
      have hN : Nf p=_ := ite_eq_left nr
      rw [hη,hN]
      exact h
    · by_cases ed : edge p
      · have e : ((R p-1:ℕ):ℝ)=(R p:ℝ)-1 := by rw [Nat.cast_sub (by omega)];norm_num
        have h:=LongTails.Proofs.SeparableLogisticLevelFormula.upper D hp.1.2.1 hp.1.1 acc'
          (R p-1) (by rw [e];dsimp only [edge] at ed;linarith only [ed]) O hO
        have hη : η p=LongTails.Algorithms.SeparableLogisticLevelRate.rate p (R p-1) := by
          dsimp only [η];rw [ite_eq_right nr,ite_eq_left ed]
        have hN : Nf p=_ := ite_eq_right nr
        rw [hη,hN]
        have ed' : (p.R/p.γ)^2≤((⌊(p.R/p.γ)^2⌋₊-3:ℕ):ℝ)+2+1+1/256 := ed
        simp only [ite_eq_left ed']
        exact h
      · have h:=LongTails.Proofs.SeparableLogisticLevelFormula.upper D hp.1.2.1 hp.1.1 acc'
          (R p) (by linarith only [top]) O hO
        have hη : η p=LongTails.Algorithms.SeparableLogisticLevelRate.rate p (R p) := by
          dsimp only [η];rw [ite_eq_right nr,ite_eq_right ed]
        have hN : Nf p=_ := ite_eq_right nr
        rw [hη,hN]
        have ed' : ¬(p.R/p.γ)^2≤((⌊(p.R/p.γ)^2⌋₊-3:ℕ):ℝ)+2+1+1/256 := ed
        simp only [ite_eq_right ed']
        exact h
  have mine (p : Params) (h : use p) : budget p=fun _=>Nf p := funext fun i=>by
    rw [one i]
    exact (ite_eq_left h.1).trans (min_eq_left h.2.le)
  have theirs (p : Params) (h : ¬use p) : budget p=OracleTemplate.SeparableLogisticLossGD.budget p :=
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

end OracleTemplate.SeparableLogisticLossGDBinomialRank

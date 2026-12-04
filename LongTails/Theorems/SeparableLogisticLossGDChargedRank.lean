import LongTails.Theorems.SeparableLogisticLossGDBinomialRank
import LongTails.Proofs.SeparableLogisticChargedLevelFormula

open MeasureTheory
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace OracleTemplate.SeparableLogisticLossGDChargedRank

open Classical in
noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p i =>
  let n : ℝ := p.n
  let c := (p.R/p.γ)^2
  let r := ⌊c⌋₊-3
  let s := if c≤(r:ℝ)+3+1/256 then r-1 else r
  let Y := Real.log (4*(c+1)/p.ε)
  let w := Real.log (4*(c+1))
  let X := Y/Real.log (4/max p.ε (c-((s:ℝ)+4)))
  let K := ⌊Y/Real.log 2⌋₊+1
  let j : ℕ := max 2 (Nat.findGreatest (fun j : ℕ=>((j:ℝ)/2)^(2^(j+1))≤2*(K:ℝ)/((j:ℝ)*((s:ℝ)+1))) K)
  let Z := ((j:ℝ)/2)^(2^(j+1))
  let R := max (max 2 Z) (2*(K:ℝ)/((j:ℝ)*((s:ℝ)+1)))
  let α := 1+2/((j:ℝ)*(R-1))
  let N : ℕ := ⌈8*(c+1)*n+8*(1+w)*
    ((1+3*Y)*(3*α^K*Z)*(∑ i∈Finset.range (s+1),R^(s-i)*((⌊11*X⌋₊+1+i).choose i:ℝ))+
      ((11*X+5)*(11*X+1)+2+3*Y)*((⌊11*X⌋₊+1+s).choose s:ℝ))⌉₊
  if 6<c ∧ n*p.ε<Real.log 2 then
    min N (OracleTemplate.SeparableLogisticLossGDBinomialRank.budget p i)
  else OracleTemplate.SeparableLogisticLossGDBinomialRank.budget p i

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  classical
  obtain ⟨mk,good,allowed⟩:=OracleTemplate.SeparableLogisticLossGDBinomialRank.result
  let Bo : Params → ℕ := fun p=>OracleTemplate.SeparableLogisticLossGDBinomialRank.budget p (0:Fin 1)
  let S : Params → ℕ := fun p=>
    if (p.R/p.γ)^2≤((⌊(p.R/p.γ)^2⌋₊-3:ℕ):ℝ)+3+1/256 then ⌊(p.R/p.γ)^2⌋₊-3-1 else ⌊(p.R/p.γ)^2⌋₊-3
  let Nf : Params → ℕ := fun p=>
    let n : ℝ := p.n
    let c := (p.R/p.γ)^2
    let s := S p
    let Y := Real.log (4*(c+1)/p.ε)
    let w := Real.log (4*(c+1))
    let X := Y/Real.log (4/max p.ε (c-((s:ℝ)+4)))
    let K := ⌊Y/Real.log 2⌋₊+1
    let j : ℕ := max 2 (Nat.findGreatest (fun j : ℕ=>((j:ℝ)/2)^(2^(j+1))≤2*(K:ℝ)/((j:ℝ)*((s:ℝ)+1))) K)
    let Z := ((j:ℝ)/2)^(2^(j+1))
    let R := max (max 2 Z) (2*(K:ℝ)/((j:ℝ)*((s:ℝ)+1)))
    let α := 1+2/((j:ℝ)*(R-1))
    ⌈8*(c+1)*n+8*(1+w)*
      ((1+3*Y)*(3*α^K*Z)*(∑ i∈Finset.range (s+1),R^(s-i)*((⌊11*X⌋₊+1+i).choose i:ℝ))+
        ((11*X+5)*(11*X+1)+2+3*Y)*((⌊11*X⌋₊+1+s).choose s:ℝ))⌉₊
  let band : Params → Prop := fun p => 6<(p.R/p.γ)^2 ∧ (p.n:ℝ)*p.ε<Real.log 2
  let use : Params → Prop := fun p => band p ∧ Nf p<Bo p
  let η : Params → ℝ := fun p => LongTails.Algorithms.SeparableLogisticChargedLevelRate.rate p (S p)
  have one (i : Fin 1) : i=0 := Subsingleton.elim _ _
  have inner (p : Params) (hp : spec.valid p) (h : band p) (D : Instance p)
      (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
      0<η p ∧ ∀ (s : (gd p (η p)).Seed) (ξ : (j : ℕ) → O.Seed j),
        loss D.val (execute O (gd p (η p)) (fun _=>Nf p) s ξ)≤p.ε := by
    obtain ⟨cp,acc⟩:=h
    have fl : 6≤⌊(p.R/p.γ)^2⌋₊ :=
      (Nat.le_floor_iff (by linarith only [cp])).mpr (by norm_num;linarith only [cp])
    have e : ((⌊(p.R/p.γ)^2⌋₊-3:ℕ):ℝ)=(⌊(p.R/p.γ)^2⌋₊:ℝ)-3 := by
      rw [Nat.cast_sub (by omega)];norm_num
    have hi:=Nat.lt_floor_add_one ((p.R/p.γ)^2)
    have lo:=Nat.floor_le (sq_nonneg (p.R/p.γ))
    have acc' : (p.n:ℝ)*p.ε≤1 :=
      acc.le.trans (by linarith only [Real.log_le_sub_one_of_pos zero_lt_two])
    have near : (p.R/p.γ)^2≤(S p:ℝ)+4+1/256 := by
      by_cases ed : (p.R/p.γ)^2≤((⌊(p.R/p.γ)^2⌋₊-3:ℕ):ℝ)+3+1/256
      · have hs : S p=⌊(p.R/p.γ)^2⌋₊-3-1 := ite_eq_left ed
        have e1 : ((⌊(p.R/p.γ)^2⌋₊-3-1:ℕ):ℝ)=(⌊(p.R/p.γ)^2⌋₊:ℝ)-4 := by
          rw [Nat.cast_sub (by omega),e];norm_num;ring
        rw [hs,e1];rw [e] at ed;linarith only [ed]
      · have hs : S p=⌊(p.R/p.γ)^2⌋₊-3 := ite_eq_right ed
        rw [hs,e];linarith only [hi]
    have low : (S p:ℝ)+3≤(p.R/p.γ)^2 := by
      have le : (S p:ℝ)≤((⌊(p.R/p.γ)^2⌋₊-3:ℕ):ℝ) := by
        dsimp only [S];split_ifs
        · exact_mod_cast Nat.sub_le _ _
        · exact le_rfl
      rw [e] at le;linarith only [le,lo]
    exact LongTails.Proofs.SeparableLogisticChargedLevelFormula.upper D hp.1.2.1 hp.1.1 acc'
      (S p) near low (by linarith only [cp]) O hO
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

end OracleTemplate.SeparableLogisticLossGDChargedRank

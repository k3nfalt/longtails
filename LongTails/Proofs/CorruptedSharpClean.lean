import LongTails.Proofs.CorruptedSharpTesting
import LongTails.Setups.HighDimensionalCorruptedSharpConvex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open OracleTemplate MeasureTheory
open LongTails.Setups.CorruptedSharpConvex
open LongTails.Proofs.CorruptedSharpTranscript LongTails.Proofs.CorruptedSharpTesting

namespace LongTails.Proofs.CorruptedSharpClean

open SharpChainLowerBound SharpChainInstance SharpChainMargins SharpChainSharpness
open SharpChainGeometry FiniteSumNondualLowerAveraging

noncomputable section

variable (p : Params)

def Failure (A : Algorithm (Space p.d) (Space p.d) (Space p.d)) (n : ℕ) : Prop :=
  ∃ (f : Space p.d → ℝ) (O : Oracle (Space p.d) (Space p.d)), spec.admissible p f O ∧
    ¬spec.successful p f (fun w : A.Seed × ((t : ℕ) → O.Seed t) => execute O A (fun _ => n) w.1 w.2)
      ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩

def clean {N : ℕ} (a c : ℝ) (π : Fin (N+1) ↪ Fin p.d) : Oracle (Space p.d) (Space p.d) where
  answer _ q _ := hardGrad p.toParams a c π q.2

lemma clean_admissible {N : ℕ} (a c : ℝ) (π : Fin (N+1) ↪ Fin p.d) (ha : 0 < a)
    (ha' : a ≤ 1/2) (hc : 0 < c) (hD : 0 < p.D) (hL : 3*c = p.L) (hμ : c*(a/16) = p.μ) :
    spec.admissible p (hardFun p.toParams a c π) (clean p a c π) := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hard_admissible p.toParams a c π hc ha ha' hD hL hμ
  refine ⟨h₁,h₂,h₃,h₄,fun h hr => ?_⟩
  have hs := hardFun_subgradient p.toParams a c π hc.le ha.le (by nlinarith) hD
  induction hr with
  | nil => simp [faults]
  | @snoc h hr q s ih =>
    obtain ⟨j,x⟩ := q
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simpa [faults_append,charge,clean,show Supports _ x _ from hs x] using ih

lemma clean_failure (hp : LongTails.Setups.HighDimensionalCorruptedSharpConvex.spec.valid p)
    (N : ℕ) (hN : N ≤ ⌊(p.L/p.μ)^2 * (1+Real.log (p.μ*p.D/p.ε))/4608⌋₊)
    (A : Algorithm (Space p.d) (Space p.d) (Space p.d)) : Failure p A N := by
  classical
  obtain ⟨a,c,Dc,ha,ha',hc,hL,hμ,hθ,hDc,hd,hs,hgood⟩ := calibrate p.toParams hp N hN
  obtain ⟨_,_,hD,hε,_,_⟩ := hp
  let full := fun (π : Fin (N+1) ↪ Fin p.d) (u : Space p.d) => c • (answer a p.D π u).2
  let part := fun (π : Fin (N+1) ↪ Fin p.d) (t : ℕ) (u : Space p.d) => c • (partialAnswer a p.D π t u).2
  have hpart : ∀ π ρ : Fin (N+1) ↪ Fin p.d, ∀ t, (∀ j : Fin (N+1), j.val ≤ t → π j = ρ j) →
      part π t = part ρ t := by
    intro π ρ t h
    funext u
    simp only [part,partialAnswer_prefix a p.D u π ρ t h]
  let P : ProbabilityMeasure (A.Seed × (ℕ → Unit)) :=
    ⟨(A.law : Measure _).prod (Measure.dirac (fun _ : ℕ => ())),inferInstance⟩
  let cost := fun (w : CoordinateWords p.d N) (ω : A.Seed × (ℕ → Unit)) =>
    let π := coordinateEmbedding w
    hardFun p.toParams a c π (execute (clean p a c π) A (fun _ => N) ω.1 ω.2)
  have hit (π : Fin (N+1) ↪ Fin p.d) (ω : A.Seed × (ℕ → Unit)) :
      execute (clean p a c π) A (fun _ => N) ω.1 ω.2 =
        A.output ((fun s => A.update s (full π ((A.query s).2-p.x0)))^[N] (A.initial ω.1)) := by
    rw [execute_eq_of_answer_eq (clean p a c π) (hardGrad p.toParams a c π) (fun _ _ _ => rfl)]
    exact execute_iterate _ A N ω.1
  have hdN : N+1 ≤ p.d := by
    have hh : ((N+1 : ℕ) : ℝ) ≤ p.d := by linarith only [hd,hDc]
    exact_mod_cast hh
  have : Nonempty (CoordinateWords p.d N) := Fintype.card_pos_iff.mp
    (FiniteSumNondualLowerBound.coordinateWords_card_pos _ _ hdN)
  obtain ⟨w,hw⟩ := finite_risk P cost hε (by
    intro ω
    have hh := SharpChainHiding.execution_average (8*p.D) (threshold a p.D N) Dc p.ε
      (by positivity) hθ hDc hd hs hε.le full part hpart
      (fun π t u ht hu => by simp only [full,part,answer_eq_partial a p.D π ha ha' hD t ht.le u hu])
      (fun π s => hardFun p.toParams a c π (A.output s)) (fun π s => hardFun_nonneg _ _ _ _ hc.le ha.le _)
      (fun s => (A.query s).2-p.x0) (fun s => A.output s-p.x0) A.update
      (fun π s => hgood π (A.output s-p.x0)) (A.initial ω.1)
    simp only [cost,hit]
    nlinarith only [hh,mul_nonneg hε.le (Nat.cast_nonneg (Fintype.card (CoordinateWords p.d N)))])
  let π := coordinateEmbedding w
  refine ⟨_,_,clean_admissible p a c π ha ha' hc hD hL hμ,?_⟩
  rintro ⟨z,hz,g,hg,hdom,hint⟩
  apply hw
  refine ⟨g,hg,?_,hint⟩
  have hv := isMinOn_univ_iff.mp hz (p.x0+hardTarget a p.D π)
  rw [hardFun_target p.toParams a c π ha.le ha' hD] at hv
  have hz0 := le_antisymm hv (hardFun_nonneg p.toParams a c π hc.le ha.le z)
  change ∀ᵐ ω ∂(P : Measure _), cost w ω - hardFun p.toParams a c π z ≤ g ω at hdom
  simpa only [hz0,sub_zero] using hdom

end

end LongTails.Proofs.CorruptedSharpClean

import LongTails.Setups.MultiObjectiveStationarity
import LongTails.Proofs.MultiObjectiveStationarity

open MeasureTheory

namespace LongTails.Theorems.MultiObjectiveStationarity

open LongTails.Setups.MultiObjectiveStationarity
open LongTails.Algorithms.MultiObjectiveStationarity
open LongTails.Proofs.MultiObjectiveStationarity
open OracleTemplate

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  max 1 ⌈2 * p.L * p.Δ / p.ε ^ 2⌉₊

theorem result :
    Convergence LongTails.Setups.MultiObjectiveStationarity.spec budget := by
  apply convergence_of_public_budget (S := spec) (fun p => budget p 0)
  refine ⟨fun p => weightedGdBest p.L p.Δ p.x0 (uniformWeights p.m), ?_, fun _ _ => trivial⟩
  intro p hp F O hO
  rcases hp with ⟨hL, hΔ, hε⟩
  rcases hO with ⟨hconv, ⟨lower, hlower, hgap⟩, ho⟩
  have hg : ∀ i x, HasGradientAt (F i) (gradient (F i) x) x :=
    fun i x => (hconv i).2.1 x
  have hlip : ∀ i x y, ‖gradient (F i) x - gradient (F i) y‖ ≤ p.L * ‖x - y‖ :=
    fun i x y => (hconv i).2.2 x y
  let w := uniformWeights p.m
  have hw0 : ∀ i, 0 ≤ w i := fun i => uniformWeights_nonneg p.m i
  have hw1 : (∑ i : Fin p.m, w i) = 1 := by
    simp [w]
  let K := max 1 ⌈2 * p.L * p.Δ / p.ε ^ 2⌉₊
  let A := weightedGdBest p.L p.Δ p.x0 w
  let g := fun x : p.E => fun i : Fin p.m => gradient (F i) x
  let Odet := gradientOracle F
  let xbar := execute Odet A (fun _ => K)
  have hans : ∀ (history : List ((Fin 1 × p.E) × (Fin p.m → p.E))) x
      (seed : O.Seed history.length), O.answer history (0, x) seed = g x := by
    intro history x seed
    simpa [g] using ho history (0, x) seed
  have hdet : ∀ seed : A.Seed × ((k : ℕ) → O.Seed k),
      execute O A (fun _ => K) seed.1 seed.2 = xbar := by
    intro seed
    let response : ℕ → (Fin 1 × p.E) → (Fin p.m → p.E) := fun _ q => g q.2
    have hO' := execute_indexed_of_answer O A K seed.1 seed.2 response
      (fun history q => by
        obtain ⟨i, x⟩ := q
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simpa [response] using hans history x (seed.2 history.length))
    have hG' := execute_indexed_of_answer Odet A K () (fun _ : ℕ => ()) response
      (fun _ _ => rfl)
    change execute O A (fun _ => K) seed.1 seed.2 = execute Odet A (fun _ => K)
    rw [hO', hG']
    simp [A, weightedGdBest]
  have hacc : ‖mix w (fun i => gradient (F i) xbar)‖ ^ 2 ≤ p.ε ^ 2 :=
    weightedBest_accuracy F w p.x0 p.L p.Δ p.ε hL hε hw0 hw1 hg hlip lower hlower hgap
  have hsmall : ‖mix w (fun i => gradient (F i) xbar)‖ ≤ p.ε := by
    have hx : ‖mix w (fun i => gradient (F i) xbar)‖ ^ 2 ≤ p.ε ^ 2 := hacc
    have hn : 0 ≤ ‖mix w (fun i => gradient (F i) xbar)‖ := norm_nonneg _
    have he : 0 ≤ p.ε := hε.le
    nlinarith
  obtain ⟨wstar, hwstar0, hwstar1, hwstar_min⟩ :=
    simplex_attained (m := p.m) (fun i => gradient (F i) xbar)
  change spec.successful p F
    (fun seed : A.Seed × ((k : ℕ) → O.Seed k) =>
      execute O A (fun _ => K) seed.1 seed.2) _
  rw [show (fun seed : A.Seed × ((k : ℕ) → O.Seed k) =>
      execute O A (fun _ => K) seed.1 seed.2) = fun _ => xbar from funext hdet]
  refine ⟨measurable_const, wstar, hwstar0, hwstar1, ?_⟩
  filter_upwards with ω
  exact (hwstar_min w hw0 hw1).trans hsmall

end LongTails.Theorems.MultiObjectiveStationarity

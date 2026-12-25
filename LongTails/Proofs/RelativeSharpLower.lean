import LongTails.Proofs.RelativeSharpHardness
import LongTails.Proofs.RelativeSharpSimulation
import LongTails.Proofs.RelativeSharpBudget
import LongTails.Proofs.Execution

open OracleTemplate MeasureTheory

namespace LongTails.Proofs.RelativeSharpLower

open RelativeSharpFacet RelativeSharpChain RelativeSharpInstance RelativeSharpExposure
  RelativeSharpSimulation RelativeSharpHardness RelativeSharpBudget EscapeChainFamily
  LongTails.Setups.RelativeSharp

set_option maxHeartbeats 800000 in
lemma impossible (p : Params) (hp : LongTails.Setups.RelativeSharpHighDimensional.spec.valid p)
    (A : Algorithm (spec.Query p) (spec.Reply p) (spec.Output p)) (k : ℕ)
    (hk : k ≤ ⌊Real.log (p.D / p.ε) / (1024 * (p.μ / p.L - p.α) ^ 2)⌋₊) :
    ∃ (f : spec.Instance p) (O : Oracle (spec.Query p) (spec.Reply p)),
      spec.admissible p f O ∧ ¬ spec.successful p f
        (fun w : A.Seed × ((i : ℕ) → O.Seed i) => execute O A (fun _ => k) w.1 w.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  obtain ⟨⟨hm, hml, hD, he, hα, ha⟩, hs, heD, hd⟩ := hp
  have hL := hm.trans_le hml
  let β := p.μ / p.L - p.α
  have hβ : 0 < β := sub_pos.mpr ha
  have hμ : (p.α + β) * p.L = p.μ := by unfold β; rw [add_sub_cancel, div_mul_cancel₀ _ hL.ne']
  let T : Tuning p.α β := tune hα hβ (by unfold β; linarith)
  obtain ⟨b, hnb, hb, hw⟩ := width hD he hβ hd hk
  have ht := terminal T hD he heD ((Nat.le_floor_iff (div_nonneg
    (Real.log_nonneg ((one_le_div he).mpr (by linarith))) (by positivity))).mp hk)
  let q := fun s => (A.query s).2 - p.x0
  let y := fun s => A.output s - p.x0
  let g := fun θ x => p.L • oracle T (axes hnb θ) p.D k x
  let c := fun θ x => label (active T (axes hnb θ) p.D k x)
  let l := fun θ s => ‖y s - target (axes hnb θ) (16 * β) p.D k‖
  let state := fun θ (s : A.State) => (fun a => A.update a (g θ (q a)))^[k] s
  let P : ProbabilityMeasure (A.Seed × (ℕ → Unit)) :=
    ⟨(A.law : Measure _).prod (Measure.dirac (fun _ : ℕ => ())), inferInstance⟩
  let risk := fun θ (w : A.Seed × (ℕ → Unit)) => l θ (state θ (A.initial w.1))
  have hav (w : A.Seed × (ℕ → Unit)) :
      2 * p.ε * Fintype.card (Hid (k + 1) b) ≤ ∑ θ, risk θ w := by
    exact RelativeSharpTree.tree q y A.update (simulate T hnb p.L p.D) (A.initial w.1)
      hnb hb hD (show 0 < tol β p.ε p.D by unfold tol; positivity) he hw
      (predictable T hnb p.L p.D) g c (coupling T hnb hb hD he heD ht p.L)
      l (fun _ _ => norm_nonneg _) (fun θ s => barrier T hnb hb hD he ht θ (y s))
  obtain ⟨θ, hbad⟩ := RelativeSharpHiding.failure P risk he hav
  have F := frameOf hnb hb θ
  refine ⟨hard p T (axes hnb θ) k, answers p T (axes hnb θ) k,
    admissible p T F hL hD hμ, ?_⟩
  let X := fun w : A.Seed × (ℕ → Unit) =>
    execute (answers p T (axes hnb θ) k) A (fun _ => k) w.1 w.2
  have heq : (fun w => Metric.infDist (X w)
      {z | IsMinOn (hard p T (axes hnb θ) k) Set.univ z}) = risk θ := by
    funext w
    rw [loss p T F hL hD hμ]
    unfold X
    have hrun := execute_eq_of_answer_eq (answers p T (axes hnb θ) k)
      (response p T (axes hnb θ) k) (fun _ _ _ => rfl) A k w.1 w.2
    exact congrArg (fun x => ‖x - p.x0 - target (axes hnb θ) (16 * β) p.D k‖)
      (hrun.trans (execute_iterate (response p T (axes hnb θ) k) A k w.1))
  intro h
  apply hbad
  rw [← heq]
  exact h

end LongTails.Proofs.RelativeSharpLower

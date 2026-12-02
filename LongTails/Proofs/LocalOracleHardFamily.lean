import LongTails.Proofs.LocalOraclePrefix
import LongTails.Proofs.FullGeneralizedSmoothZeroQuery
import LongTails.Proofs.FullGeneralizedSmoothParameters

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory OracleTemplate Set

namespace LongTails.Proofs.LocalOracleHardFamily

open Setups
open LocalGeneralizedSmoothConvex (Space Reply atPoint)
open GeneralizedSmoothConvexFull (Params)
open LocalOraclePrefix

abbrev Failure (p : Params) (N : ℕ) (A : Algorithm (Space p.d) (Reply p.d) (Space p.d)) : Prop :=
  ∃ (f : Space p.d → ℝ) (O : Oracle (Space p.d) (Reply p.d)),
    LocalGeneralizedSmoothConvex.spec.admissible p f O ∧
    ¬ LocalGeneralizedSmoothConvex.spec.successful p f
      (fun w : A.Seed × ((k : ℕ) → O.Seed k) => execute O A (fun _ => N) w.1 w.2)
      ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩

lemma family (p : Params) (N : ℕ) (A : Algorithm (Space p.d) (Reply p.d) (Space p.d))
    (B θ gap : ℝ) (hB : 0 < B) (hθ : 0 < θ) (hε : 0 < p.ε) (hgap : 2*p.ε < gap)
    (hd : ((N+1 : ℕ) : ℝ) + 2*((N+1 : ℕ) : ℝ)^2*(B^2/θ^2) ≤ p.d / 16)
    (f : (Fin (N+1) ↪ Fin p.d) → Space p.d → ℝ)
    (truncated : (Fin (N+1) ↪ Fin p.d) → ℕ → Space p.d → ℝ)
    (z : (Fin (N+1) ↪ Fin p.d) → Space p.d)
    (hmin : ∀ π, IsMinOn (f π) univ (z π))
    (hadm : ∀ π, LocalGeneralizedSmoothConvex.spec.admissible p
      (fun x : Space p.d => f π (x-p.x0)) (oracle (fun x : Space p.d => f π (x-p.x0))))
    (hp : ∀ π ρ r, (∀ i, i.val ≤ r → π i = ρ i) → truncated π r = truncated ρ r)
    (he : ∀ π r x, r < N → (‖x‖ < B → ∀ i, r ≤ i.val → |x (π i)| ≤ θ) → truncated π r x = f π x)
    (hnear : ∀ π x, |x (π (Fin.last N))| ≤ θ → gap ≤ f π x - f π (z π))
    (hfar : ∀ π x, B ≤ ‖x‖ → gap ≤ f π x - f π (z π)) : Failure p N A := by
  classical
  let m : ℝ := N+1
  let D := 2*m^2*((2*B)^2/(θ/2)^2)
  have hm : 0 < m := by dsimp [m]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hDs : D + (N+1 : ℕ) ≤ p.d := by
    dsimp [D,m]
    push_cast at hd ⊢
    rw [show (2*B)^2/(θ/2)^2 = 16*(B^2/θ^2) by field_simp; ring]
    nlinarith only [hd, (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  let query := fun s => (A.query s).2-p.x0
  let output := fun s => A.output s-p.x0
  let P : ProbabilityMeasure (A.Seed × (ℕ → Unit)) :=
    ⟨(A.law : Measure _).prod ((oracle (fun _ : Space p.d => (0:ℝ))).law : Measure _), inferInstance⟩
  have hsize : 2*((N+1 : ℕ):ℝ)^2*((2*B)^2/(θ/2)^2) ≤ D := by simp [D,m]
  obtain ⟨π, hbad⟩ := LocalOraclePrefix.exists_failure (2*B) (θ/2) D gap p.ε
    (by positivity) (by positivity) hD (by linarith) hDs hsize hgap
    (fun π r x => atPoint (truncated π r) x) (fun π x => atPoint (f π) x)
    (fun π x => f π x-f π (z π))
    (fun π ρ r x h => congrArg (fun v => atPoint v x) (hp π ρ r h))
    (fun π r x hr hx => local_eq π r hB hθ (fun y => he π r y hr) x hx)
    (fun π x => sub_nonneg.mpr (hmin π (mem_univ x)))
    (fun π x hx => hnear π x (by linarith)) (fun π x hx => hfar π x (by linarith))
    query output A.update (fun w : A.Seed × (ℕ → Unit) => A.initial w.1) P
  refine ⟨_, _, hadm π, ?_⟩
  rintro ⟨u, hu, hi, hmean⟩
  have heq : f π (u-p.x0) = f π (z π) := by
    apply le_antisymm _ (hmin π (mem_univ _))
    have hh := hu (mem_univ (p.x0+z π))
    change f π (u-p.x0) ≤ f π (p.x0+z π-p.x0) at hh
    simpa only [add_sub_cancel_left] using hh
  apply hbad
  exact ⟨by simpa only [heq, translated_execute, query, output, P] using hi,
    by simpa only [heq, translated_execute, query, output, P] using hmean⟩

lemma zero (p : Params) (hp : GeneralizedSmoothConvexFull.spec.valid p)
    (A : Algorithm (Space p.d) (Reply p.d) (Space p.d)) : Failure p 0 A := by
  classical
  let B : Algorithm (Space p.d) (Space p.d) (Space p.d) :=
    { Seed := A.Seed, law := A.law, State := A.State, initial := A.initial,
      query := A.query, update := fun s _ => s, output := A.output }
  let u : Space p.d := PiLp.single 2 ⟨0, FullGeneralizedSmoothParameters.dimension_pos p hp⟩ p.R
  have hu : ‖u‖ = p.R := by simp [u, Real.norm_of_nonneg hp.2.2.1.le]
  by_contra h
  unfold Failure at h
  push Not at h
  have hs (v : Space p.d) (hv : ‖v‖ ≤ p.R) := h _ _ (admissible p hp _ _
    (FullGeneralizedSmoothZeroQuery.admissible p hp v hv))
  have good (v : Space p.d) (hv : ‖v‖ ≤ p.R) := FullGeneralizedSmoothZeroQuery.zero_success p hp v B (hs v hv)
  obtain ⟨hip,hep⟩ := good u hu.le
  obtain ⟨him,hem⟩ := good (-u) ((norm_neg u).le.trans hu.le)
  let P : Measure (A.Seed × (ℕ → Unit)) := (A.law : Measure A.Seed).prod (Measure.dirac (fun _ : ℕ => ()))
  let Q := fun (v : Space p.d) (w : A.Seed × (ℕ → Unit)) =>
    FullGeneralizedSmoothZeroQuery.quadratic p.L0 v (A.output (A.initial w.1)-p.x0)
  have hip' : Integrable (Q u) P := hip
  have him' : Integrable (Q (-u)) P := him
  have hpair (w : A.Seed × (ℕ → Unit)) : p.L0*p.R^2 ≤ Q u w + Q (-u) w := by
    simpa only [Q,hu] using FullGeneralizedSmoothZeroQuery.quadratic_pair p.L0 hp.1.le u
      (A.output (A.initial w.1)-p.x0)
  have hh := integral_mono (μ := P) (integrable_const (p.L0*p.R^2)) (hip'.add him') hpair
  change _ ≤ ∫ w, Q u w + Q (-u) w ∂P at hh
  rw [integral_add hip' him'] at hh
  change (∫ _, p.L0*p.R^2 ∂P) ≤ _ at hh
  have : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure ((A.law : Measure A.Seed).prod
    (Measure.dirac (fun _ : ℕ => ()))))
  simp only [integral_const, probReal_univ, one_smul] at hh
  change (∫ w, Q u w ∂P) ≤ p.ε at hep
  change (∫ w, Q (-u) w ∂P) ≤ p.ε at hem
  linarith [hp.2.2.2.1, hp.2.2.2.2.1]

end LongTails.Proofs.LocalOracleHardFamily

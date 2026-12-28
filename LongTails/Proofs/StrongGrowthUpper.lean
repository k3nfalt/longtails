import LongTails.Proofs.StrongGrowthStages
import LongTails.Proofs.StrongGrowthTuning
import LongTails.Proofs.StrongGrowthBudget

open MeasureTheory OracleTemplate

noncomputable section

namespace LongTails.Proofs.StrongGrowthUpper

open LongTails.Setups.StrongGrowthConfidence LongTails.Algorithms.StrongGrowthConfidence
open StrongGrowthExecution StrongGrowthTuning StrongGrowthBudget StrongGrowthEstimate
open StrongGrowthStages HighProbabilityExecution

lemma confidence {q : Params} (hv : spec.valid q) :
    4 * Real.exp (-((schedule q).n * intensity q)) ≤ q.δ := by
  have hn : 0 < ((schedule q).n : ℝ) := by exact_mod_cast (schedule q).hn
  have hd := hv.2.2.2.1
  have he : Real.exp (-((schedule q).n * intensity q)) ≤ Real.exp (-Real.log (16 / q.δ)) := by
    rw [Real.exp_le_exp, intensity, mul_add, mul_div_cancel₀ _ hn.ne']
    linarith
  rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at he
  linarith

lemma success {q : Params} (hv : spec.valid q)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type} [MeasurableSpace Ω] {g : E → Ω → E} (x : E)
    {p : Measure Ω} [IsProbabilityMeasure p] {P : Measure (ℕ → Ω)} [IsProbabilityMeasure P]
    (hiid : LongTails.Setups.StochasticGeneralizedSmoothAndConvex.IID
      (fun k (ξ : ℕ → Ω) => ξ k) p P)
    {fstar : ℝ} {f : E → ℝ} (hf : ∀ y, HasGradientAt f (gradient f y) y)
    (hlip : ∀ y z, ‖gradient f y - gradient f z‖ ≤ q.L * ‖y - z‖)
    (hlow : ∀ y, fstar ≤ f y) (hgap : f x - fstar ≤ q.Δ)
    (hg : Measurable (Function.uncurry g)) (hgi : ∀ y, Integrable (g y) p)
    (hmean : ∀ y, ∫ ω, g y ω ∂p = gradient f y)
    (hvi : ∀ y, Integrable (fun ω => ‖g y ω - gradient f y‖ ^ 2) p)
    (hvar : ∀ y, ∫ ω, ‖g y ω - gradient f y‖ ^ 2 ∂p ≤ q.B * ‖gradient f y‖ ^ 2) :
    let s := schedule q
    let R := fun u : s.Seed × (ℕ → Ω) => exam s g (pool s g x (blocks s.train u.2) u.1) (tail s u.2)
    Measurable R ∧ 1 - q.δ ≤ ((s.law : Measure s.Seed).prod P).real
      {u | ‖gradient f (R u)‖ ≤ q.ε} := by
  intro s R
  have hε : 0 < s.ε := hv.2.2.1
  have hm := HighProbabilityUpperAssembly.gradient_measurable hv.1.le hlip
  have hw := intensity_ge hv
  obtain ⟨hn, hs, -⟩ := schedule_size hv
  obtain ⟨ht, ht'⟩ := tol_bounds hv
  have he (y : E) := estimate_tail (V := g y) (hg.comp measurable_prodMk_left)
    (hgi y) (gradient f y) (hvi y) (hmean y) (hvar y) hε ht ht' (b_pos q) (enough_samples hv)
  have ha := train s (le_trans (by decide) hn) hε hw hg x hv.1 rfl hs hf hlip hlow hgap
    (p := Measure.pi fun _ : Fin s.train => p) (fun y => (he y s.k).trans_eq (tail_rate q))
  have hb := validate s hε hw hg (G := gradient f) (p := Measure.pi fun _ : Fin s.test => p)
    (fun y => (he y (s.n * s.k)).trans (by
      rw [mul_comm s.n s.k, pow_mul, show (2 * Real.sqrt (tolerance q)) ^ s.k =
        Real.exp (-(2 ^ 20 * intensity q)) from tail_rate q, ← Real.exp_nat_mul, Real.exp_le_exp]
      have hw' : 0 ≤ intensity q := by linarith
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.n) hw']))
  have hpos : 0 < s.train * s.rounds := Nat.mul_pos (Nat.mul_pos (k_pos q) (b_pos q)) s.rounds_pos
  obtain ⟨hR, hfail⟩ := StrongGrowthStream.split s hpos hg x hm hiid (Real.exp_pos _).le ha hb
  refine ⟨hR, ?_⟩
  have hd : MeasurableSet {u | ‖gradient f (R u)‖ ≤ q.ε} :=
    measurableSet_le (hm.comp hR).norm measurable_const
  have h := probReal_compl_eq_one_sub (μ := (s.law : Measure s.Seed).prod P) hd
  change ((s.law : Measure s.Seed).prod P).real {u | ‖gradient f (R u)‖ ≤ q.ε}ᶜ ≤ _ at hfail
  rw [h] at hfail
  have hc : 4 * Real.exp (-(s.n * intensity q)) ≤ q.δ := confidence hv
  linarith only [hfail, hc]

end LongTails.Proofs.StrongGrowthUpper

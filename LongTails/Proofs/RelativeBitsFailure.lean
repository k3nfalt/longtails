import LongTails.Proofs.RelativeBitsCoupling

open OracleTemplate MeasureTheory
open scoped ENNReal

namespace LongTails.Proofs.RelativeBitsFailure

open LongTails.Setups.RelativeGradientBits
open RelativeBitsGeometry RelativeBitsChannels RelativeBitsTuning RelativeBitsCoupling
open CorruptedFirstOrderAveraging (some_bad_set)

open Classical in
lemma combine {S T : Type} [Fintype S] [Fintype T] (F G H : S → T → Prop)
    (hf : ∀ y, ((Finset.univ.filter fun x => F x y).card : ℝ) ≤ Fintype.card S / 4)
    (hg : ∀ x, ((Finset.univ.filter fun y => G x y).card : ℝ) ≤ Fintype.card T / 4)
    (h : ∀ x y, ¬ F x y → ¬ G x y → H x y) :
    (Fintype.card (S × T) : ℝ) / 2 ≤ ∑ z : S × T, if H z.1 z.2 then (1 : ℝ) else 0 := by
  have hF : (∑ x : S, ∑ y : T, if F x y then (1 : ℝ) else 0) ≤
      (Fintype.card T : ℝ) * (Fintype.card S / 4) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_boole]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun y _ => hf y)
  have hG : (∑ x : S, ∑ y : T, if G x y then (1 : ℝ) else 0) ≤
      (Fintype.card S : ℝ) * (Fintype.card T / 4) := by
    simp only [Finset.sum_boole]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun x _ => hg x)
  have pt (x : S) (y : T) : (1 : ℝ) ≤ (if F x y then 1 else 0) +
      (if G x y then 1 else 0) + (if H x y then 1 else 0) := by
    split_ifs <;> first | norm_num1; done | solve_by_elim
  have bound := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) fun y _ => pt x y
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at bound
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  linarith

open Classical in
lemma failure (p : Params) (hp : LongTails.Setups.HighDimensionalRelativeGradientBits.spec.valid p)
    (A : Algorithm (Query p) (Reply p) (Point p)) (N : ℕ)
    (hb : N ≤ ⌊min (1 / p.ρ) (1 + (p.d : ℝ) / p.B) * p.L * p.Δ /
      (2 ^ 128 * p.ε ^ 2)⌋₊) :
    ∃ (f : Point p → ℝ) (O : Oracle (Query p) (Reply p)),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun z : A.Seed × ((j : ℕ) → O.Seed j) => execute O A (fun _ => N) z.1 z.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  obtain ⟨X, Y, U, n, h⟩ := tune p hp hb
  have hB := hp.1.1.2.1
  have he := hp.1.1.2.2.2.2
  let W := Signs X × Signs Y
  let Q : Measure (ℕ → Unit) := Measure.dirac (fun _ => ())
  let P := (A.law : Measure A.Seed).prod Q
  let B (w : W) : Set (A.Seed × (ℕ → Unit)) := {z |
    4 * p.ε ≤ ‖gradient (target p X Y U w.1 w.2)
      (execute (oracle p X Y U w.1 w.2) A (fun _ => N) z.1 z.2)‖}
  have hw (z : A.Seed × (ℕ → Unit)) :
      (Fintype.card W : ℝ) / 2 ≤ ∑ w, if z ∈ B w then (1 : ℝ) else 0 := by
    exact combine (fun w v => fast p X Y U w v A z.1 N)
      (fun w v => learned p X Y U w v A z.1 N) (fun w v => z ∈ B (w, v))
      (fun v => fast_count p X Y U v A z.1 h hB)
      (fun w => learned_count p X Y U w A z.1 h hB)
      (fun w v h₁ h₂ => hard p X Y U w v A z.1 h h₁ h₂ z.2)
  have : IsProbabilityMeasure Q :=
    inferInstanceAs (IsProbabilityMeasure (Measure.dirac (fun _ : ℕ => ())))
  have : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure ((A.law : Measure A.Seed).prod Q))
  obtain ⟨w, hw⟩ := some_bad_set P B Fintype.card_pos hw
  refine ⟨_, _, admissible p X Y U w.1 w.2 hp.1 h, ?_⟩
  rintro ⟨-, hint, hle⟩
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun z => ‖gradient (target p X Y U w.1 w.2)
      (execute (oracle p X Y U w.1 w.2) A (fun _ => N) z.1 z.2)‖)
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hint (4 * p.ε)
  have hreal : (1 / 4 : ℝ) < P.real (B w) := by
    have h1 : P (B w) ≠ ⊤ := measure_ne_top _ _
    have h2 := (ENNReal.toReal_lt_toReal (by norm_num) h1).mpr hw
    norm_num at h2
    exact h2
  have hfin : 4 * p.ε * P.real (B w) ≤ p.ε := hmark.trans hle
  nlinarith

end LongTails.Proofs.RelativeBitsFailure

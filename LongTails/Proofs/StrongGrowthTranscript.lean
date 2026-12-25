import LongTails.Proofs.StrongGrowthMask

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.StrongGrowthTranscript

open StrongGrowthGrid StrongGrowthMask StationarityPulse AbcHardOracle AbcLowerMeasure
open HighProbabilityTwoPointFailure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M K : ℕ}

def refStep (A : Algorithm E E E) (s : A.Seed) (v : ℕ → E) : ℕ → A.State
  | 0 => A.initial s
  | k + 1 => A.update (refStep A s v k) (v k)

def background (M : ℕ) (H B : ℝ) (e : E) (u : Streams) (k : ℕ) : E :=
  (H * (coin (gate B) (u k) * mass M)) • e

def cutoff (M K : ℕ) (B x u : ℝ) (i : Fin (M * K)) :=
  if u ≤ gate B ∧ height M K x i ≠ 0 then chance (min B 1) (gap M K x i) else 0

def charge (M K : ℕ) (B x u : ℝ) (i : Fin (M * K)) :=
  if u ≤ gate B then price M K (rate (min B 1)) x i else 0

lemma cutoff_bounds {B : ℝ} (hB : 0 < B) (x u : ℝ) (i : Fin (M * K)) :
    0 ≤ cutoff M K B x u i ∧ cutoff M K B x u i ≤ 1 := by
  unfold cutoff
  split
  · have h := chance_bounds (lt_min hB zero_lt_one) (gap M K x i)
    exact ⟨h.1.le, h.2⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma charge_pos (hm : 2 ≤ M) (hk : 0 < K) {B : ℝ} (hB : 0 < B) (x u : ℝ)
    (i : Fin (M * K)) : 0 ≤ charge M K B x u i := by
  unfold charge
  split
  · exact price_pos hm hk (by linarith [rate_lower (lt_min hB zero_lt_one) (min_le_right B 1)]) x i
  · exact le_rfl

lemma cutoff_exp (hm : 2 ≤ M) (hk : 0 < K) {B : ℝ} (hB : 0 < B) (x u : ℝ)
    (i : Fin (M * K)) (hl : charge M K B x u i < K) :
    Real.exp (-charge M K B x u i) ≤ 1 - cutoff M K B x u i := by
  unfold cutoff
  split
  · next h =>
      rw [charge, ite_eq_left h.1] at hl ⊢
      exact mask_bound hm hk (lt_min hB zero_lt_one) (min_le_right B 1) x i h.2 hl
  · rw [sub_zero, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (charge_pos hm hk hB x u i)

omit [CompleteSpace E] in
lemma common (P H B : ℝ) (e x : E) (i : Fin (M * K)) (u v : Streams) (k : ℕ)
    (h : cutoff M K B (coord P e x) (u k) i < v k) :
    oracleValue P H B e i x (pair (u, v) k) = background M H B e u k := by
  unfold oracleValue scalar background pair
  dsimp only
  by_cases hu : u k ≤ gate B
  · by_cases hi : height M K (coord P e x) i = 0
    · simp [hi]
    have hc : chance (min B 1) (gap M K (coord P e x) i) < v k := by
      simpa only [cutoff, ite_eq_left (And.intro hu hi)] using h
    unfold gap at hc
    simp [coin, not_le.mpr hc]
  · simp [coin, hu]

omit [CompleteSpace E] in
lemma simulate (A : Algorithm E E E) (s : A.Seed) (P H B : ℝ) (e : E) (i : Fin (M * K))
    (u v : Streams) (N : ℕ)
    (h : ∀ k ∈ Finset.range N, cutoff M K B
      (coord P e (A.query (refStep A s (background M H B e u) k)).2) (u k) i < v k) :
    execute (instrument (oracleValue P H B e i)) A (fun _ => N) s (pair (u, v)) =
      A.output (refStep A s (background M H B e u) N) := by
  let F := fun sc : A.State × ℕ =>
    (A.update sc.1 (oracleValue P H B e i (A.query sc.1).2 (pair (u, v) sc.2)), sc.2 + 1)
  have he (n : ℕ) (hn : n ≤ N) :
      F^[n] (A.initial s, 0) = (refStep A s (background M H B e u) n, n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [F, common P H B e _ i u v n (h n (Finset.mem_range.mpr hn)), refStep]
  rw [execute_indexed_of_answer (instrument (oracleValue P H B e i)) A N s (pair (u, v))
    (fun k z => oracleValue P H B e i z.2 (pair (u, v) k)) (fun _ _ => rfl)]
  exact congrArg (fun sc : A.State × ℕ => A.output sc.1) (he N le_rfl)

lemma miss (N : ℕ) (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) :
    stream.real {v | ∀ k ∈ Finset.range N, p k < v k} =
      ∏ k ∈ Finset.range N, (1 - p k) := by
  have he : {v : Streams | ∀ k ∈ Finset.range N, p k < v k} =
      Set.pi (↑(Finset.range N)) (fun k => Set.Ioi (p k)) := by
    ext v
    simp [Set.mem_pi]
  rw [he, measureReal_def, stream, Measure.infinitePi_pi (μ := fun _ : ℕ => unif)
    (fun _ _ => measurableSet_Ioi), ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun k _ => by
    rw [unif_Ioi (hp k).1, ENNReal.toReal_ofReal (sub_nonneg.mpr (hp k).2)]

end LongTails.Proofs.StrongGrowthTranscript

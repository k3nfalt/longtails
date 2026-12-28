import LongTails.Proofs.StrongGrowthTranscript

open MeasureTheory OracleTemplate

noncomputable section

namespace LongTails.Proofs.StrongGrowthSearch

open StrongGrowthGrid StrongGrowthMask StrongGrowthTranscript AbcHardOracle AbcLowerMeasure

variable {M K : ℕ}

lemma survive (hm : 2 ≤ M) (hk : 0 < K) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hl : Real.log (1 / (4 * δ)) ≤ K) (x : ℕ → ℝ) (u : Streams)
    (i : Fin (M * K)) (N : ℕ)
    (hc : ∑ k ∈ Finset.range N, charge M K B (x k) (u k) i < Real.log (1 / (4 * δ))) :
    4 * δ ≤ stream.real {v | ∀ k ∈ Finset.range N, cutoff M K B (x k) (u k) i < v k} := by
  rw [miss N _ (fun k => cutoff_bounds hB (x k) (u k) i)]
  have he : 4 * δ = Real.exp (-Real.log (1 / (4 * δ))) := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log (by positivity)]
  refine (le_of_eq he).trans ((Real.exp_le_exp.mpr (neg_le_neg hc.le)).trans ?_)
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun k h => ?_
  apply cutoff_exp hm hk hB
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j => charge M K B (x j) (u j) i)
    (fun _ _ => charge_pos hm hk hB _ _ _) h) (hc.trans_le hl)

lemma sum_cost (hm : 2 ≤ M) (hk : 0 < K) {B : ℝ} (hB : 0 < B)
    (x : ℕ → ℝ) (u : Streams) (N : ℕ) :
    ∑ i : Fin (M * K), ∑ k ∈ Finset.range N, charge M K B (x k) (u k) i ≤
      44 * K * rate (min B 1) * AbcHardExecution.coinCount (gate B) u N := by
  rw [Finset.sum_comm, coinCount_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : u k ≤ gate B
  · simpa only [charge, ite_eq_left h, Set.indicator_of_mem
      (show u ∈ {ξ : Streams | ξ k ≤ gate B} from h), mul_one] using
        price_sum hm hk (rate_lower (lt_min hB zero_lt_one) (min_le_right B 1)) (x k)
  · simp [charge, h, Set.indicator]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma conditional (hm : 2 ≤ M) (hk : 0 < K) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hl : Real.log (1 / (4 * δ)) ≤ K) (hl' : 0 < Real.log (1 / (4 * δ)))
    (A : Algorithm E E E) (s : A.Seed) (P H : ℝ) (e : E) (u : Streams) (N : ℕ)
    (D : Fin (M * K) → Set Streams)
    (hf : ∀ i v, height M K (coord P e (execute (instrument (oracleValue P H B e i)) A
        (fun _ => N) s (pair (u, v)))) i = 0 → v ∈ D i) :
    4 * δ * ((M : ℝ) * K - 44 * K -
      44 * K * rate (min B 1) * AbcHardExecution.coinCount (gate B) u N /
        Real.log (1 / (4 * δ))) ≤ ∑ i, stream.real (D i) := by
  let x := fun k => coord P e (A.query (refStep A s (background M H B e u) k)).2
  let y := coord P e (A.output (refStep A s (background M H B e u) N))
  let c := fun i => ∑ k ∈ Finset.range N, charge M K B (x k) (u k) i
  let L := Real.log (1 / (4 * δ))
  have h (i : Fin (M * K)) :
      4 * δ * (1 - price M K 1 y i - c i / L) ≤ stream.real (D i) := by
    have h0 : 0 ≤ c i / L := div_nonneg
      (Finset.sum_nonneg fun _ _ => charge_pos hm hk hB _ _ _) hl'.le
    have hp := price_pos hm hk zero_le_one y i
    by_cases hy : height M K y i = 0
    · by_cases hc : c i < L
      · refine (mul_le_of_le_one_right (by positivity) (by linarith :
          1 - price M K 1 y i - c i / L ≤ 1)).trans ((survive hm hk hB hδ hl x u i N hc).trans ?_)
        refine measureReal_mono ?_
        intro v hv
        apply hf
        rw [simulate A s P H B e i u v N hv]
        exact hy
      · have h1 : 1 ≤ c i / L := (one_le_div hl').mpr (le_of_not_gt hc)
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans measureReal_nonneg
    · have h1 := price_active hm hk hy
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans measureReal_nonneg
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, ← Finset.sum_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : ∑ i, price M K 1 y i ≤ 44 * K := by
    simpa using price_sum hm hk (D := 1) (by norm_num) y
  exact sub_le_sub (sub_le_sub_left hp _) (div_le_div_of_nonneg_right (sum_cost hm hk hB x u N) hl'.le)

end LongTails.Proofs.StrongGrowthSearch

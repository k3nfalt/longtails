import LongTails.Proofs.AbcHardExecution
import LongTails.Proofs.SmoothConvexFiniteHiding
import LongTails.Proofs.FiniteSumNondualLowerBound

open scoped BigOperators RealInnerProductSpace

namespace LongTails.Proofs.SampleAsync

open Classical
open LongTails.Proofs.AbcChain LongTails.Proofs.AbcChainMask
open LongTails.Proofs.AbcHardFunction LongTails.Proofs.AbcHardGeometry
open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcHardSimulation
open LongTails.Proofs.AbcHardExecution
open LongTails.Proofs.SmoothConvexFiniteHiding LongTails.Proofs.FiniteSumNondualLowerHiding
open LongTails.Proofs.FiniteSumNondualLowerExposure LongTails.Proofs.FiniteSumNondualLowerAveraging

variable {d n N : ℕ}

def hitsAny (r : Fin (N+1) → ℕ)
    (probe : Fin (N+1) → (Fin (n+1) ↪ Fin d) → Space d)
    (π : Fin (n+1) ↪ Fin d) : Prop :=
  ∃ j : Fin (N+1), 0 < hits (largeSet (2 * radius n) (1 / 4) (probe j π))
    ((List.ofFn π).drop (r j))

lemma unseen {r : Fin (N+1) → ℕ}
    {probe : Fin (N+1) → (Fin (n+1) ↪ Fin d) → Space d}
    {π : Fin (n+1) ↪ Fin d} (hgood : ¬ hitsAny r probe π)
    (j : Fin (N+1)) (hj : ‖probe j π‖ ≤ 2 * radius n)
    (i : Fin (n+1)) (hi : r j ≤ i.val) : |sel π (probe j π) i| ≤ 1 / 4 := by
  rw [sel_apply]
  apply not_largeSet_small _ _ _ hj
  intro h
  exact hgood ⟨j, hits_drop_positive π _ _ i hi h⟩

lemma count_hits (r : Fin (N+1) → ℕ) (hr : ∀ j, r j ≤ n+1)
    (probe : Fin (N+1) → (Fin (n+1) ↪ Fin d) → Space d)
    (hp : ∀ j π ρ, (∀ k : Fin (n+1), k.val < r j → π k = ρ k) → probe j π = probe j ρ)
    (D : ℝ) (hD : 0 ≤ D) (hDs : D + (n + 1 : ℕ) ≤ d) :
    D * (∑ w : CoordinateWords d n, if hitsAny r probe (coordinateEmbedding w) then (1 : ℝ)
      else 0) ≤ (N + 1 : ℕ) * (n + 1 : ℕ) * ((2 * radius n) ^ 2 / (1 / 4) ^ 2) *
        Fintype.card (CoordinateWords d n) := by
  let bad := hitsAny r probe
  have he (w : CoordinateWords d n) : bad (coordinateEmbedding w) ↔
      ∃ j : Fin (N + 1), ∃ π : Fin (n + 1) ↪ Fin d, List.ofFn π = w.val ∧
        0 < hits (largeSet (2 * radius n) (1 / 4)
          (probe j π))
          (w.val.drop (r j)) := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, coordinateEmbedding w, coordinateEmbedding_labels w,
        by simpa only [coordinateEmbedding_labels] using hj⟩
    · rintro ⟨j, π, hπ, hj⟩
      have hp : π = coordinateEmbedding w := by
        apply Function.Embedding.ext
        intro k
        exact congrFun (List.ofFn_injective (hπ.trans (coordinateEmbedding_labels w).symm)) k
      exact ⟨j, by simpa only [hp, ← coordinateEmbedding_labels w] using hj⟩
  let P := fun w : List (Fin d) => ∃ j : Fin (N + 1), ∃ π : Fin (n + 1) ↪ Fin d,
    List.ofFn π = w ∧ 0 < hits (largeSet (2 * radius n) (1 / 4)
      (probe j π))
      (w.drop (r j))
  have hs : (∑ w : CoordinateWords d n, if bad (coordinateEmbedding w) then (1 : ℝ) else 0) =
      (((distinctWords (n + 1) (Finset.univ : Finset (Fin d))).filter P).card : ℝ) := by
    simp_rw [he]
    exact subtype_indicator_sum _ P
  change D * (∑ w : CoordinateWords d n, if bad (coordinateEmbedding w) then (1 : ℝ) else 0) ≤ _
  rw [hs]
  have h := bounded_prefix_bad_count (d := d) (K := n + 1) (2 * radius n) (1 / 4) D
    (by have := radius_pos n; positivity) (by norm_num) hD hDs
    (fun j : Fin (N + 1) => r j) (fun j => hr j)
    (probe)
    hp
  simp only [Fintype.card_fin, CoordinateWords, Fintype.card_coe] at h ⊢
  convert h using 1
  apply congrArg (fun s : Finset (List (Fin d)) => D * (s.card : ℝ))
  ext w
  simp only [Finset.mem_filter, P]


lemma few_hits (r : Fin (N+1) → ℕ) (hr : ∀ j, r j ≤ n+1)
    (probe : Fin (N+1) → (Fin (n+1) ↪ Fin d) → Space d)
    (hp : ∀ j π ρ, (∀ k : Fin (n+1), k.val < r j → π k = ρ k) → probe j π = probe j ρ)
    (hd : n + 1 + 2^31 * (N+1) * (n+1)^3 ≤ d) :
    8 * (∑ w : CoordinateWords d n, if hitsAny r probe (coordinateEmbedding w) then (1 : ℝ)
      else 0) ≤ Fintype.card (CoordinateWords d n) := by
  let R : ℝ := ((N + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ((2 * radius n)^2 / (1/4)^2)
  have he : 8*R = ((2^31 * (N+1) * (n+1)^3 : ℕ) : ℝ) := by
    unfold R radius
    push_cast
    ring
  have hrp : 0 < R := by have := radius_pos n; unfold R; positivity
  have hb := count_hits r hr probe hp (8*R) (by positivity) (by
    rw [he,add_comm]
    exact_mod_cast hd)
  apply le_of_mul_le_mul_left _ hrp
  unfold R at *
  linarith

end LongTails.Proofs.SampleAsync

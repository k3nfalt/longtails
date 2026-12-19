import LongTails.Proofs.BarrierSaddleSimulation

namespace LongTails.Proofs.BarrierSaddleCounting

open Classical BarrierSaddleSimulation SmoothConvexFiniteHiding
open FiniteSumNondualLowerHiding FiniteSumNondualLowerExposure FiniteSumNondualLowerAveraging

variable {d m : ℕ} (a β R : ℝ) (A : Alg d) (seed : A.Seed) (T : ℕ)

def exposed (π : Fin (m + 1) ↪ Fin d) : Prop :=
  ∃ j : Fin (T + 1), 0 < hits (largeSet (2 * R) (1 / 2) (observe a β R A seed T j π))
    ((List.ofFn π).drop (j.val + 1))

lemma unseen (π : Fin (m + 1) ↪ Fin d) (h : ¬exposed a β R A seed T π) :
    hidden a β R A seed T π := by
  intro j hx i hi
  apply not_largeSet_small _ _ _ hx
  intro hm
  exact h ⟨j, hits_drop_positive π _ _ i (by omega) hm⟩

lemma few_exposed (hR : 0 < R) (hT : T < m) (D : ℝ) (hD : 0 < D)
    (hd : D + (m + 1 : ℕ) ≤ d)
    (hsize : 64 * (T + 1 : ℕ) * (m + 1 : ℕ) * R ^ 2 ≤ D) :
    4 * (∑ w : CoordinateWords d m,
      if exposed a β R A seed T (coordinateEmbedding w) then (1 : ℝ) else 0) ≤
      Fintype.card (CoordinateWords d m) := by
  have h := bounded_prefix_bad_count (2 * R) (1 / 2) D (by positivity) (by norm_num) hD.le hd
    (fun j : Fin (T + 1) => j.val + 1) (fun j => by omega)
    (observe a β R A seed T) (fun j π ρ hπ => by
      unfold observe
      rw [sim_prefix a β R A seed π ρ j.val hπ])
  have he : ((distinctWords (m + 1) (Finset.univ : Finset (Fin d))).filter
      (fun w => ∃ j : Fin (T + 1), ∃ π : Fin (m + 1) ↪ Fin d, List.ofFn π = w ∧
        0 < hits (largeSet (2 * R) (1 / 2) (observe a β R A seed T j π))
          (w.drop (j.val + 1)))) =
      ((distinctWords (m + 1) (Finset.univ : Finset (Fin d))).filter
        (fun w => ∃ π : Fin (m + 1) ↪ Fin d, List.ofFn π = w ∧ exposed a β R A seed T π)) := by
    apply Finset.filter_congr
    intro w _
    constructor
    · rintro ⟨j,π,hπ,hj⟩
      exact ⟨π,hπ,j,by simpa only [hπ] using hj⟩
    · rintro ⟨π,hπ,j,hj⟩
      exact ⟨j,π,hπ,by simpa only [hπ] using hj⟩
  rw [RelativeHessianAveraging.embedding_indicator_sum (exposed a β R A seed T), ← he]
  rw [Fintype.card_fin] at h
  have h' : D * (((distinctWords (m + 1) (Finset.univ : Finset (Fin d))).filter
      (fun w => ∃ j : Fin (T + 1), ∃ π : Fin (m + 1) ↪ Fin d, List.ofFn π = w ∧
        0 < hits (largeSet (2 * R) (1 / 2) (observe a β R A seed T j π))
          (w.drop (j.val + 1)))).card : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) * (m + 1 : ℕ) * ((2 * R) ^ 2 / (1 / 2) ^ 2) *
        (distinctWords (m + 1) (Finset.univ : Finset (Fin d))).card := by simpa using h
  have hs := mul_le_mul_of_nonneg_right hsize
    (show (0 : ℝ) ≤ (distinctWords (m + 1) (Finset.univ : Finset (Fin d))).card by positivity)
  simp only [CoordinateWords,Fintype.card_coe]
  apply (mul_le_mul_iff_right₀ hD).mp
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℝ) ≤ 4)).trans
  apply le_trans _ hs
  exact le_of_eq (by ring)

end LongTails.Proofs.BarrierSaddleCounting

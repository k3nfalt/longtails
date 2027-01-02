import LongTails.Proofs.SampleAsyncHiding
import LongTails.Proofs.SampleAsyncPrice

open MeasureTheory OracleTemplate LongTails.Setups.SampleDependentAsync
noncomputable section

namespace LongTails.Proofs.SampleAsync

open Classical
open LongTails.Proofs.FiniteSumNondualLowerAveraging

variable {M d n H N : ℕ}

lemma average_slot {U : Type} [Fintype U] [Nonempty U] (i : Fin M)
    (F : (Fin M → U) → ℝ) (c : ℝ)
    (h : ∀ a, c * Fintype.card U ≤ ∑ u, F (Function.update a i u)) :
    c * Fintype.card (Fin M → U) ≤ ∑ a, F a := by
  let swap := fun z : (Fin M → U) × U => (Function.update z.1 i z.2,z.1 i)
  have he : Function.Involutive swap := by
    intro z
    simp [swap]
  have hs : ∑ a : Fin M → U, ∑ u : U, F (Function.update a i u) =
      ∑ a : Fin M → U, ∑ _u : U, F a := by
    rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (he.toPerm) _ _ (fun _ => rfl)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h a)
  rw [hs] at hh
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card U by positivity)
  linarith

lemma average_probes (r : Fin (N+1) → ℕ) (hr : ∀ j, r j ≤ n+1)
    (probe : Fin (N+1) → (Fin (n+1) ↪ Fin d) → EuclideanSpace ℝ (Fin d))
    (hp : ∀ j π ρ, (∀ k : Fin (n+1), k.val < r j → π k = ρ k) → probe j π = probe j ρ)
    (hd : n + 1 + 2^31 * (N+1) * (n+1)^3 ≤ d)
    (c : ℝ) (hc : 0 ≤ c) (F : CoordinateWords d n → ℝ)
    (hf : ∀ w, 0 ≤ F w)
    (h : ∀ w, ¬ hitsAny r probe (coordinateEmbedding w) → 1 - c ≤ F w) :
    (7/8 - c) * Fintype.card (CoordinateWords d n) ≤ ∑ w, F w := by
  have hb := few_hits r hr probe hp hd
  have he (w : CoordinateWords d n) :
      1 - c - (if hitsAny r probe (coordinateEmbedding w) then (1:ℝ) else 0) ≤ F w := by
    split
    · linarith [hf w]
    · rename_i hw
      simpa only [sub_zero] using h w hw
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun w _ => he w)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  linarith

lemma summed_bill [NeZero H] (p : Params) (hm : M ≤ H) (n N : ℕ)
    (hb : 8*(p.W.val+N) ≤ (n+1)*speed p M H)
    {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν] :
    let P := ν.prod (draws H)
    let B := fun z : Z × (ℕ → Fin H) => ∑ i : Fin M, (7/8 - bill p i z.2 N / ((n:ℝ)+1))
    Integrable B P ∧ (M:ℝ) / 2 ≤ ∫ z, B z ∂P := by
  let P := ν.prod (draws H)
  have hi (i : Fin M) : Integrable (fun z => 7/8 - bill p i z.2 N / ((n:ℝ)+1)) P :=
    (integrable_const _).sub ((bill_integral p hm i N n hb ν).1.div_const _)
  have hl (i : Fin M) : (1:ℝ)/2 ≤ ∫ z, 7/8 - bill p i z.2 N / ((n:ℝ)+1) ∂P := by
    obtain ⟨hg,hc⟩ := bill_integral p hm i N n hb ν
    rw [integral_sub (integrable_const _) (hg.div_const _),integral_const,probReal_univ,
      one_smul,integral_div]
    have hx : (∫ z, bill p i z.2 N ∂P) / ((n:ℝ)+1) ≤ 1/4 :=
      (div_le_iff₀ (by positivity)).mpr (by unfold P; linarith)
    linarith
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  dsimp only
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end LongTails.Proofs.SampleAsync

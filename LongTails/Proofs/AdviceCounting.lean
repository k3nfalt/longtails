import LongTails.Proofs.AdviceRoutine

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice LongTails.Algorithms.ScheduleAdvice

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

open MeasureTheory SmoothConvexFiniteHiding SmoothConvexFiniteAveraging
open FiniteSumNondualLowerHiding FiniteSumNondualLowerExposure FiniteSumNondualLowerAveraging
open scoped Classical

variable {b K : ℕ} [NeZero b] (p : Params) (T : ℕ) (u : ℝ)
  (A : Method p.data) (s : A.Seed) (z : ℕ → Fin b)

def crowd (T N : ℕ) (R u : ℝ) :=
  ((T + 1 : ℕ) : ℝ) * N * ((4*R)^2 / u^2)

def testLoss (w : CoordinateWords p.data.d K) :=
  let F := hard p.data.R u (coordinateEmbedding w) (K+1)
  loss p.data F (actual p A T F (s,z))

lemma average_gap (hL : 0 < p.data.L) (hu : 0 < u)
    (ha : 16 * ((K+1 : ℕ) : ℝ) * u ≤ p.data.R)
    (hd : 2 * crowd T (K+1) p.data.R u + ((K+1 : ℕ) : ℝ) ≤ p.data.d)
    (hz : level p z T < K+1) :
    (p.data.L * (((K+1 : ℕ) : ℝ) * u^2)) * Fintype.card (CoordinateWords p.data.d K) ≤
      2 * ∑ w : CoordinateWords p.data.d K, testLoss p T u A s z w := by
  let D := 2 * crowd T (K+1) p.data.R u
  let W := distinctWords (K+1) (Finset.univ : Finset (Fin p.data.d))
  let r := fun j : Fin (T+1) => min (level p z j) (K+1)
  let P := fun w : List (Fin p.data.d) => ∃ j : Fin (T+1), ∃ π : Fin (K+1) ↪ Fin p.data.d,
    List.ofFn π = w ∧ 0 < hits (largeSet (4*p.data.R) u (observe p A s T u z j π)) (w.drop (r j))
  refine finite_good_average (fun w : CoordinateWords p.data.d K => P w.val)
    _ _ (by positivity) ?_ ?_ ?_
  · intro w
    exact mul_nonneg hL.le (smooth_nonneg (fun x => hard_nonneg _ _ _ _ x hu) _)
  · intro w hw
    refine path_gap p A s T u z (coordinateEmbedding w) ?_ hL hu ha hz
    rintro ⟨j,hj⟩
    exact hw ⟨j,coordinateEmbedding w,coordinateEmbedding_labels w,
      by simpa only [r,coordinateEmbedding_labels] using hj⟩
  have hD : 0 < D := by
    have hR : 0 < p.data.R := lt_of_lt_of_le (by positivity) ha
    unfold D crowd; positivity
  have hR : 0 < p.data.R := lt_of_lt_of_le (by positivity) ha
  have hh : D * ((W.filter P).card : ℝ) ≤
      crowd T (K+1) p.data.R u * (W.card : ℝ) := by
    have h := bounded_prefix_bad_count (d := p.data.d) (K := K+1) (4*p.data.R) u D
      (by positivity) hu hD.le hd r (fun _ => min_le_right _ _)
      (observe p A s T u z) (fun j π ρ he => observe_prefix p A s T u z π j ρ he)
    rw [Fintype.card_fin] at h
    convert h using 1
    apply congrArg (fun S : Finset (List (Fin p.data.d)) => D * (S.card : ℝ))
    ext w
    simp only [W, Finset.mem_filter, P]
    rfl
  rw [subtype_indicator_sum W P]
  change 2 * ((W.filter P).card : ℝ) ≤ ((Fintype.card W) : ℝ)
  rw [Fintype.card_coe]
  apply le_of_mul_le_mul_left _ hD
  unfold D at *
  linarith only [hh]

lemma informed_floor (hL : 0 < p.data.L) (hu : 0 < u)
    (ha : 16 * ((K+1 : ℕ) : ℝ) * u ≤ p.data.R)
    (hd : 2 * crowd T (K+1) p.data.R u + ((K+1 : ℕ) : ℝ) ≤ p.data.d)
    (hn : 8 * (clock p T).k ≤ K+1)
    (hf : ∀ π : Fin (K+1) ↪ Fin p.data.d,
      Family p.data (size p.data (clock p T).k) (hard p.data.R u π (K+1)) u)
    (r : ℝ) (hr : informedBound p T r) :
    p.data.L * (((K+1 : ℕ) : ℝ) * u^2) / 4 ≤ r := by
  let m := size p.data (clock p T).k
  let _ : NeZero m := ⟨(size_pos _ _).ne'⟩
  let n : ℝ := ((K+1 : ℕ) : ℝ)
  let a := p.data.L * (n * u^2)
  have hn' : 0 < n := by unfold n; positivity
  have ha' : 0 < a := by unfold a; positivity
  have hc : K+1 ≤ p.data.d.val := by
    have hh : ((K+1 : ℕ) : ℝ) ≤ p.data.d := le_trans
      (le_add_of_nonneg_left (show 0 ≤ 2 * crowd T (K+1) p.data.R u by unfold crowd; positivity)) hd
    exact_mod_cast hh
  have hw : 0 < Fintype.card (CoordinateWords p.data.d K) := by
    simp only [CoordinateWords, Fintype.card_coe, distinctWords_card, Finset.card_univ,
      Fintype.card_fin]
    exact Nat.descFactorial_pos.mpr hc
  let _ : Nonempty (CoordinateWords p.data.d K) := Fintype.card_pos_iff.mp hw
  obtain ⟨B,_,hB⟩ := hr
  have hcost := depth_cost (b := m) p T rfl
  let pen := fun w : ℕ → Fin m => (a/2) * (1 - (level p w T : ℝ) / n)
  have hi : Integrable pen (trials m) :=
    ((integrable_const _).sub (hcost.1.div_const n)).const_mul _
  refine le_trans (b := ∫ z, pen z ∂trials m) ?_
    (integrate_family p T B hB hL (fun w : CoordinateWords p.data.d K =>
      hard p.data.R u (coordinateEmbedding w) (K+1)) (fun w => hf _) pen hi ?_)
  · unfold pen
    rw [integral_const_mul, integral_sub (integrable_const _) (hcost.1.div_const n),
      integral_const, probReal_univ, one_smul, integral_div]
    have hn'' : 8 * ((clock p T).k : ℝ) ≤ n := by unfold n; exact_mod_cast hn
    have hh : (∫ z, (level p z T : ℝ) ∂trials m) / n ≤ 1/2 :=
      (div_le_iff₀ hn').mpr (by linarith only [hn'',hcost.2])
    change a / 4 ≤ _
    linarith only [mul_le_mul_of_nonneg_left hh ha'.le]
  intro w
  let C : ℝ := Fintype.card (CoordinateWords p.data.d K)
  have hc' : 0 ≤ C := by unfold C; positivity
  by_cases hz : level p w.2 T < K+1
  · have hh := average_gap p T u B w.1 w.2 hL hu ha hd hz
    change a * C ≤ 2 * ∑ i : CoordinateWords p.data.d K, testLoss p T u B w.1 w.2 i at hh
    change C * (a / 2 * (1 - (level p w.2 T : ℝ) / n)) ≤
      ∑ i : CoordinateWords p.data.d K, testLoss p T u B w.1 w.2 i
    linarith only [hh,show 0 ≤ C*a*((level p w.2 T : ℝ)/n) by positivity]
  · have hz' : n ≤ (level p w.2 T : ℝ) := by unfold n; exact_mod_cast (not_lt.mp hz)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hc'
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a/2 by positivity)
        (sub_nonpos.mpr ((one_le_div hn').mpr hz'))))
      (Finset.sum_nonneg fun i _ => loss_nonneg hL (hf _) _)

end

end LongTails.Proofs.ScheduleAdvice

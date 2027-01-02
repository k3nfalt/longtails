import LongTails.Proofs.SignedQuadrature
import LongTails.Proofs.SignedTests
import LongTails.Proofs.SignedBand

noncomputable section

open MeasureTheory Polynomial
open LongTails.Proofs.SignedMellin LongTails.Proofs.SignedQuadrature
open LongTails.Proofs.SignedGate LongTails.Proofs.SignedTests

namespace LongTails.Proofs.SignedMoment

def moments (n : ℕ) (x : ℝ) (i : Fin n) : ℝ := ((x^2)⁻¹)^i.val

def product : List ℝ → ℝ[X]
  | [] => 1
  | u::us => (1 - C u * X) * product us

lemma size (h : List ℝ) : (product h).natDegree ≤ h.length := by
  induction h with
  | nil => simp [product]
  | cons u us ih =>
    rw [product, List.length_cons]
    refine natDegree_mul_le.trans ?_
    have h1 : (1 - C u * X).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X])
    omega

lemma represents (h : List ℝ) (x : ℝ) :
    (product h).eval x = SignedGrid.residual x h := by
  induction h with
  | nil => simp [product, SignedGrid.residual]
  | cons u us ih =>
    rw [product, eval_mul, ih, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    rfl

def score (n : ℕ) (h : List ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  if 2*h.length < n then ∑ i : Fin n, ((product h)^2).coeff i.val •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i else 0

lemma score_eq {n : ℕ} (h : List ℝ) (x : ℝ) (hl : 2*h.length < n) :
    score n h (moments n x) = test (x^2)⁻¹ h := by
  have hd : ((product h)^2).natDegree < n := by
    rw [natDegree_pow]
    have := size h
    omega
  rw [score, ite_eq_left hl, sum_apply]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, moments]
  rw [test, ← represents, ← eval_pow, eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range]

def attainable (n : ℕ) (b : ℝ) : Set (Fin n → ℝ) :=
  {z | provides (fun h => score n h z) b}

lemma convex_ok (n : ℕ) (b : ℝ) : Convex ℝ (attainable n b) := by
  intro x hx y hy a c ha hc he
  change provides (fun h => score n h x) b at hx
  change provides (fun h => score n h y) b at hy
  exact ((hx.scale ha).add (hy.scale hc)).relax
    (by rw [← add_mul, he, one_mul]) (fun h => by simp)

lemma continuous_moments {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ContinuousOn (moments n) (Set.Icc t (2*t)) := by
  apply continuousOn_pi.mpr
  intro i
  exact ((continuousOn_id.pow 2).inv₀ (fun x hx =>
    (sq_pos_of_pos (ht.trans_le hx.1)).ne')).pow i.val

def payment (n : ℕ) (t : ℝ) (h : List ℝ) :=
  if 2*h.length < n then energy t h / t else 0

lemma energy_nn {t : ℝ} (ht : 0 < t) (h : List ℝ) : 0 ≤ energy t h := by
  exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)

lemma band_provides {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    provides (payment n t) (8*t^2) := by
  have ht0 : 0 < t := by linarith
  have hc := continuous_moments ht0 n
  have hh : t < 2*t := by linarith
  have ha := average_in hh _ hc
  have hs : moments n '' Set.Icc t (2*t) ⊆ attainable n (8*t^2) := by
    rintro _ ⟨x,hx,rfl⟩
    have hu : 0 < x := ht0.trans_le hx.1
    have hx1 : (x^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (ht.trans hx.1))
    have hb : 2 / (x^2)⁻¹ ≤ 8*t^2 := by
      rw [div_inv_eq_mul]
      nlinarith [hx.2]
    refine (quad (by positivity) hx1).relax hb ?_
    intro h
    by_cases hl : 2*h.length < n
    · exact (score_eq h x hl).le
    · simp [score, hl, test, sq_nonneg]
  have hi := convexHull_min hs (convex_ok n (8*t^2)) ha
  change provides (fun h => score n h (⨍ x in Set.Ioc t (2*t), moments n x)) _ at hi
  refine hi.relax le_rfl ?_
  intro h
  by_cases hl : 2*h.length < n
  · have hint : IntegrableOn (moments n) (Set.Ioc t (2*t)) volume :=
      (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [payment, ite_eq_left hl, setAverage_eq, map_smul,
      ← (score n h).integral_comp_comm hint, Real.volume_real_Ioc_of_le hh.le,
      show 2*t - t = t by ring, smul_eq_mul, energy, intervalIntegral.integral_of_le hh.le,
      div_eq_inv_mul]
    simp_rw [fun x => score_eq h x hl]
    exact le_rfl
  · simp [payment, score, hl]

end LongTails.Proofs.SignedMoment

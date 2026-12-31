import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import LongTails.Proofs.PowerMarginHash
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Real Finset Filter Set
open scoped Topology

namespace LongTails.Proofs.PowerMarginTiles

noncomputable def angle (x : ℝ) := π/2 * smoothTransition x
noncomputable def wave (x : ℝ) := sin (angle (x+1)) * cos (angle x)

lemma wave_smooth (n : ℕ) : ContDiff ℝ n wave := by
  have ha : ContDiff ℝ n angle :=
    contDiff_const.mul smoothTransition.contDiff
  exact (ha.comp (contDiff_id.add (contDiff_const (c := (1:ℝ))))).sin.mul ha.cos

lemma off {t : ℝ} (ht : 1 ≤ |t|) : wave t = 0 := by
  rcases le_abs.mp ht with h | h
  · simp [wave,angle,smoothTransition.one_of_one_le h]
  simp [wave,angle,smoothTransition.zero_of_nonpos (by linarith : t+1 ≤ 0)]

lemma pair {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : wave t ^ 2 + wave (t-1) ^ 2 = 1 := by
  have hh := ht.1
  have he := ht.2
  simp only [wave,angle,smoothTransition.one_of_one_le (by linarith : 1 ≤ t+1),
    mul_one,sin_pi_div_two,one_mul,sub_add_cancel,
    smoothTransition.zero_of_nonpos (by linarith : t-1 ≤ 0),mul_zero,cos_zero]
  exact cos_sq_add_sin_sq _

lemma two {n : ℕ} {t : ℝ} (h : |t| < n) :
    ⌊t⌋ ∈ Finset.Icc (-(n:ℤ)) n ∧ ⌊t⌋+1 ∈ Finset.Icc (-(n:ℤ)) n := by
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  have h₁ : -(n:ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; exact hl.le)
  have h₂ : ⌊t⌋ < (n:ℤ) := Int.floor_lt.mpr (by push_cast; exact hr)
  simp only [Finset.mem_Icc]
  omega

lemma partition {n : ℕ} {t : ℝ} (h : |t| < n) :
    ∑ j ∈ Finset.Icc (-(n:ℤ)) n, wave (t-j) ^ 2 = 1 := by
  let S := ({⌊t⌋,⌊t⌋+1} : Finset ℤ)
  have hs : S ⊆ Finset.Icc (-(n:ℤ)) n := by
    intro j hj
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact (two h).1
    · exact (two h).2
  have h₁ := Int.floor_le t
  have h₂ := Int.lt_floor_add_one t
  have hf (j : ℤ) (_ : j ∈ Finset.Icc (-(n:ℤ)) n) (hj : j ∉ S) : wave (t-j) ^ 2 = 0 := by
    have ht : 1 ≤ |t-j| := by
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases show j+1 ≤ ⌊t⌋ ∨ ⌊t⌋+2 ≤ j by omega with hl | hr
      · have he : (j:ℝ)+1 ≤ ⌊t⌋ := by exact_mod_cast hl
        exact le_abs.mpr (.inl (by linarith))
      · have he : (⌊t⌋:ℝ)+2 ≤ j := by exact_mod_cast hr
        exact le_abs.mpr (.inr (by linarith))
    rw [off ht,zero_pow (by decide : 2 ≠ 0)]
  rw [← Finset.sum_subset hs hf]
  unfold S
  rw [sum_insert (by simp),sum_singleton,Int.cast_add,Int.cast_one,← sub_sub]
  exact pair (t := t-⌊t⌋) ⟨by linarith,by linarith⟩

lemma outside (m : ℕ) {t : ℝ} (ht : 1 < |t|) : iteratedDeriv m wave t = 0 := by
  have he : wave =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
    filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds ht] with x hx
    exact off (le_of_lt hx)
  rw [he.iteratedDeriv_eq]
  cases m <;> simp

noncomputable def size (m : ℕ) :=
  sSup ((fun x => |iteratedDeriv m wave x|) '' Set.Icc (-1) 1)

lemma size_nonneg (m : ℕ) : 0 ≤ size m :=
  Real.sSup_nonneg fun x hx => by obtain ⟨_,_,rfl⟩ := hx; exact abs_nonneg _

lemma derivative_bound (m : ℕ) (x : ℝ) : |iteratedDeriv m wave x| ≤ size m := by
  by_cases hx : |x| ≤ 1
  · have hc := (wave_smooth m).continuous_iteratedDeriv' m
    exact le_csSup (isCompact_Icc.image hc.abs).bddAbove (Set.mem_image_of_mem _ (abs_le.mp hx))
  rw [outside m (lt_of_not_ge hx),abs_zero]
  exact size_nonneg _

lemma sum_bound (m : ℕ) (t : ℝ) (S : Finset ℤ) :
    ∑ j ∈ S, (iteratedDeriv m wave (t-j))^2 ≤ 3*(size m)^2 := by
  let A := S.filter (fun j : ℤ => |t-j| ≤ 1)
  have hs : A ⊆ Finset.Icc (⌊t⌋-1) (⌊t⌋+1) := by
    intro j hj
    obtain ⟨hl,hr⟩ := abs_le.mp (Finset.mem_filter.mp hj).2
    rw [Finset.mem_Icc]
    constructor
    · have he : (⌊t⌋:ℝ)-1 ≤ j := by linarith [Int.floor_le t]
      exact_mod_cast he
    have he : (j:ℝ) < (⌊t⌋:ℝ)+2 := by linarith [Int.lt_floor_add_one t]
    have he' : j < ⌊t⌋+2 := by exact_mod_cast he
    omega
  have ha : A.card ≤ 3 := by
    apply (Finset.card_le_card hs).trans
    rw [Int.card_Icc]
    omega
  have he (j : ℤ) (hj : j ∈ S) (h : j ∉ A) : (iteratedDeriv m wave (t-j))^2 = 0 := by
    have hh : 1 < |t-j| := lt_of_not_ge fun hu => h (Finset.mem_filter.mpr ⟨hj,hu⟩)
    rw [outside m hh]
    norm_num
  rw [← Finset.sum_subset (Finset.filter_subset _ _) he]
  calc
    _ ≤ ∑ _j ∈ A, (size m)^2 := by
      exact Finset.sum_le_sum fun j _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (derivative_bound m (t-j)) 2
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (sq_nonneg _)

end LongTails.Proofs.PowerMarginTiles

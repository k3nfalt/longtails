import LongTails.Proofs.GaussNewton.UpperModels
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Set
open LongTails.Proofs GaussNewtonWeakConvexity GaussNewtonThreeSquaresPL

namespace GaussNewton.Upper

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

noncomputable def model (three : Bool) (F : E → Y) (J : E → E →L[ℝ] Y) (β : ℝ) (x : E) : E → ℝ := by
  classical
  exact if three = true ∧ F x ≠ 0 then upperModel F J (β*‖F x‖) x else normModel F J β x

omit [FiniteDimensional ℝ E] [CompleteSpace Y] in
theorem upper_min_iff (F : E → Y) (J : E → E →L[ℝ] Y) (x h : E) {a : ℝ}
    (hf : 0 < ‖F x‖) : IsMinOn (upperModel F J a x) univ h ↔
    IsMinOn (squaredModel F J a x) univ h := by
  constructor
  · intro hm z hz
    have hh := hm hz
    change (‖F x‖^2 + squaredModel F J a x h)/(2*‖F x‖) ≤
      (‖F x‖^2 + squaredModel F J a x z)/(2*‖F x‖) at hh
    exact le_of_add_le_add_left ((div_le_div_iff_of_pos_right (by positivity)).mp hh)
  · intro hm z _
    exact upperModel_minimal F J x h z hf hm

omit [CompleteSpace Y] in

theorem model_min_exists (three : Bool) (F : E → Y) (J : E → E →L[ℝ] Y) (x : E) {β : ℝ}
    (hβ : 0 < β) : ∃ h, IsMinOn (model three F J β x) univ h := by
  by_cases ht : three = true ∧ F x ≠ 0
  · have hf := norm_pos_iff.mpr ht.2
    obtain ⟨h,hh⟩ := squaredModel_minimum_exists F J (mul_pos hβ hf) x
    exact ⟨h, by simpa [model,ht] using (upper_min_iff F J x h hf).mpr hh⟩
  · simpa [model,ht] using normModel_minimum_exists F J hβ x

theorem model_gap (three : Bool) (F : E → Y) (J : E → E →L[ℝ] Y) (x h : E) {β : ℝ}
    (hβ : 0 < β) (hm : IsMinOn (model three F J β x) univ h) :
    β/2*‖h‖^2 ≤ ‖F x‖ - model three F J β x h := by
  by_cases ht : three = true ∧ F x ≠ 0
  · have hf := norm_pos_iff.mpr ht.2
    simp only [model,ite_eq_left ht] at hm ⊢
    exact (three_model_decrease F J x h hβ hf ((upper_min_iff F J x h hf).mp hm)).2.2
  · simp only [model,ite_eq_right ht] at hm ⊢
    exact normModel_gap F J β x h hm

omit [FiniteDimensional ℝ E] [CompleteSpace Y] in
theorem model_majorization (three : Bool) (F : E → Y) (J : E → E →L[ℝ] Y) (x h : E)
    {L β : ℝ} (hL : 0 ≤ L) (hb : L ≤ β) (hF : ∀ y, HasFDerivAt F (J y) y)
    (hJ : ∀ y z, ‖J y - J z‖ ≤ L * ‖y-z‖) : ‖F (x+h)‖ ≤ model three F J β x h := by
  by_cases ht : three = true ∧ F x ≠ 0
  · simp only [model,ite_eq_left ht]
    exact upperModel_majorization F J hL hF hJ x h (norm_pos_iff.mpr ht.2)
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  · simpa [model,ht] using normModel_majorization F J hL hb hF hJ x h

omit [FiniteDimensional ℝ E] [CompleteSpace Y] in
theorem model_parameter_mono (three : Bool) (F : E → Y) (J : E → E →L[ℝ] Y) (x h : E)
    {a b : ℝ} (hab : a ≤ b) : model three F J a x h ≤ model three F J b x h := by
  have hs := mul_le_mul_of_nonneg_right hab (sq_nonneg ‖h‖)
  unfold model; split
  · unfold upperModel squaredModel
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg (F x))]
  · unfold normModel; linarith

theorem accepted_model_bounds (three : Bool) (F : E → Y) (J : E → E →L[ℝ] Y) (x h v : E)
    {m b : ℝ} (hm : 0 < m) (hmb : m ≤ b) (hstep : IsMinOn (model three F J m x) univ h)
    (hcomp : IsMinOn (model three F J b x) univ v)
    (haccept : ‖F (x+h)‖ ≤ model three F J m x h) :
    m/2*‖h‖^2 ≤ ‖F x‖-‖F (x+h)‖ ∧ b/2*‖v‖^2 ≤ ‖F x‖-‖F (x+h)‖ := by
  have h1 := model_gap three F J x h hm hstep
  have h2 := model_gap three F J x v (hm.trans_le hmb) hcomp
  have hc := (show model three F J m x h ≤ model three F J m x v from hstep (mem_univ _)).trans
    (model_parameter_mono three F J x v hmb)
  constructor <;> linarith

theorem gradient_of_model_step (three : Bool) (F : E → Y) (J : E → E →L[ℝ] Y) (x h : E)
    {b M : ℝ} (hb : 0 < b) (hf : 0 < ‖F x‖) (hJ : ‖J x‖ ≤ M)
    (hm : IsMinOn (model three F J b x) univ h) :
    ‖(J x).adjoint (F x)‖/‖F x‖ ≤ (1+M^2/(b*‖F x‖))*(b*‖h‖) := by
  rcases three with _ | _
  · simp only [model] at hm
    obtain ⟨t,ht⟩ := squaredModel_minimum_exists F J (mul_pos hb hf) x
    exact (measure_lower F J x t hb hf hJ ht).trans (mul_le_mul_of_nonneg_left
      (measures_order F J x h t hb hf hm ht).1 (by positivity))
  · have hz := norm_pos_iff.mp hf
    simp only [model,hz,ne_eq,not_false_eq_true,and_self,ite_true] at hm
    exact measure_lower F J x h hb hf hJ ((upper_min_iff F J x h hf).mp hm)

theorem zero_step_iff (three : Bool) (F : E → Y) (J : E → E →L[ℝ] Y) (x h : E) {β : ℝ}
    (hβ : 0<β) (hm : IsMinOn (model three F J β x) univ h) :
    h=0 ↔ (J x).adjoint (F x)=0 := by
  by_cases hz : F x=0
  · have hV := hm (mem_univ (0:E))
    simp [model,hz,normModel] at hV
    have hz' : ‖h‖=0 := by
      by_contra hbad
      have hp := mul_pos (show 0<β/2 by positivity) (sq_pos_of_ne_zero hbad)
      linarith [norm_nonneg (J x h)]
    simp [norm_eq_zero.mp hz',hz]
  have hf := norm_pos_iff.mpr hz
  have hc := gradient_of_model_step three F J x h hβ hf (le_rfl : ‖J x‖ ≤ ‖J x‖) hm
  constructor
  · rintro rfl
    simp only [norm_zero,mul_zero] at hc
    exact norm_eq_zero.mp (le_antisymm (by simpa using (div_le_iff₀ hf).mp hc) (norm_nonneg _))
  · intro hstat
    have hu : β*‖h‖ ≤ ‖(J x).adjoint (F x)‖/‖F x‖ := by
      cases three
      · obtain ⟨v,hv⟩ := squaredModel_minimum_exists F J (mul_pos hβ hf) x
        exact (measures_order F J x h v hβ hf (by simpa [model] using hm) hv).2
      · obtain ⟨v,hv⟩ := normModel_minimum_exists F J hβ x
        have hs := (upper_min_iff F J x h hf).mp (by simpa [model,hz] using hm)
        obtain ⟨hh,hh'⟩ := measures_order F J x v h hβ hf hv hs
        exact hh.trans hh'
    rw [hstat,norm_zero,zero_div] at hu
    by_contra hh
    exact (mul_pos hβ (norm_pos_iff.mpr hh)).not_ge hu

theorem energy_and_short_step (f d : ℕ → ℝ) {c b : ℝ} (hb : 0 < b) (hd : ∀ k, 0 ≤ d k)
    (hc : ∀ k, c ≤ f k) (hs : ∀ k, b/2*(d k)^2 ≤ f k-f (k+1)) (N : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range N, b/2*(d k)^2) ≤ f 0-f N ∧
    f 0-f N ≤ f 0-c ∧ ∃ k<N, b*d k ≤ Real.sqrt (2*b*(f 0-c)/N) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have htel (n : ℕ) : (∑ k ∈ Finset.range n, b/2*(d k)^2) ≤ f 0-f n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; linarith [hs n]
  refine ⟨htel _,by linarith [hc N],?_⟩
  have hgap := sub_nonneg.mpr (hc 0)
  let e := Real.sqrt (2*b*(f 0-c)/N)
  have he2 : e^2 = 2*b*(f 0-c)/N := Real.sq_sqrt (by positivity)
  by_cases hpos : 0 < e
  · apply GaussNewtonStationarity.exists_small_step hb hpos hd hc (Δ := f 0-c) (le_of_eq (by ring)) hs N hN
    rw [he2]
    have hh : 0 < 2*b*(f 0-c) := by
      have hp := Real.sqrt_pos.mp hpos
      exact (div_pos_iff_of_pos_right hn).mp hp
    have hdpos : f 0-c ≠ 0 := fun h ↦ by simp [h] at hh
    field_simp [hdpos]; rfl
  · refine ⟨0,hN,?_⟩
    have he : e = 0 := le_antisymm (le_of_not_gt hpos) (Real.sqrt_nonneg _)
    have hzero : f 0-c = 0 := by
      rw [he, zero_pow (by decide),eq_comm,div_eq_zero_iff] at he2
      rcases he2 with H | H
      · rcases mul_eq_zero.mp H with HH | HH
        · exact False.elim ((mul_pos (by norm_num) hb).ne' HH)
        · exact HH
      · exact False.elim (hn.ne' H)
    change b*d 0 ≤ e
    rw [he]
    have hdz : d 0 = 0 := by
      by_contra hne
      nlinarith [hs 0, hc 1, mul_pos hb (sq_pos_of_ne_zero hne)]
    rw [hdz,mul_zero]

theorem finite_trial {L s : ℝ} (hs : 0 < s) (accept : ℝ → Prop)
    (hall : ∀ m, L ≤ m → accept m) : ∃ i : ℕ, accept ((2:ℝ)^i*s) := by
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (L/s) (by norm_num : (1:ℝ)<2)
  exact ⟨i,hall _ ((div_lt_iff₀ hs).mp hi).le⟩

theorem backtracking_count (s : ℕ → ℝ) (i : ℕ → ℕ) {L : ℝ}
    (h0 : 0 < s 0) (hnext : ∀ k, s (k+1) = (2:ℝ)^(i k)*s k / 2)
    (hreject : ∀ k j, j < i k → (2:ℝ)^j*s k < L) (N : ℕ) (hN : 0 < N) :
    (∀ k, (2:ℝ)^(i k)*s k ≤ max (s 0) (2*L)) ∧
    (∑ k ∈ Finset.range N, ((i k:ℝ)+1)) ≤
      2*N + Real.logb 2 (max (s 0) (2*L)/(2*s 0)) := by
  let B := max (s 0) (2*L)
  have hB : 0 < B := h0.trans_le (le_max_left _ _)
  have hpos (k : ℕ) : 0 < s k := by
    induction k with
    | zero => exact h0
    | succ k ih => rw [hnext]; positivity
  have hstep (k : ℕ) (hk : s k ≤ B) : (2:ℝ)^(i k)*s k ≤ B := by
    cases hi : i k with
    | zero => simpa using hk
    | succ j =>
      have hh := hreject k j (by omega)
      rw [pow_succ]
      exact le_trans (by linarith : (2:ℝ)^j*2*s k ≤ 2*L) (le_max_right _ _)
  have hseed (k : ℕ) : s k ≤ B := by
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih => rw [hnext]; linarith [hstep k ih]
  have hac (k : ℕ) := hstep k (hseed k)
  have htel (n : ℕ) : (∑ k ∈ Finset.range n, ((i k:ℝ)+1)) =
      2*n + Real.logb 2 (s n) - Real.logb 2 (s 0) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,hnext,Real.logb_div (by have := hpos k; positivity) (by norm_num),
        Real.logb_mul (by positivity) (hpos k).ne',Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
      push_cast; ring
  refine ⟨hac,?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hbound : s (k+1) ≤ B/2 := by rw [hnext]; linarith [hac k]
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (hpos _) hbound
  rw [htel, show B/(2*s 0) = B/2/s 0 by ring, Real.logb_div (by positivity) h0.ne']
  linarith

end GaussNewton.Upper

module

public import LongTails.Proofs.SectorQuadrature
public import LongTails.Proofs.RelativeSector
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section

open scoped ComplexConjugate RealInnerProductSpace Real
open Module

namespace LongTails.Proofs.RelativeSpectralModel

noncomputable section

abbrev H (d : ℕ) := EuclideanSpace ℂ (Fin d)

variable {d T : ℕ} {p μ c r L β R : ℝ}

private lemma padded (hd : T + 2 ≤ d) (hp : 0 < p) (hr : 0 < r) (hr1 : r < 1)
    (hzero : μ * r = c * (1 - r) ^ p) :
    ∃ (z : Fin d → ℂ) (w : Fin d → ℝ),
      (∀ i, ‖z i‖ = 1) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ j : ℕ, j ≤ T →
        ∑ i, w i * (z i ^ T * ((μ : ℂ) + c * RelativeSector.offset p (z i)) ^ j).re =
          if j = 0 then r ^ T else 0 := by
  classical
  obtain ⟨ι, hi, z, w, hn, hz, hw, hs, he⟩ := SectorQuadrature.moments T hp hr hr1 hzero
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin d) by simpa using hn.trans hd)
  let v := Function.extend e w (fun _ => 0)
  let b := Function.extend e z (fun _ => 1)
  have hv : ∀ i, v (e i) = w i := fun i => e.injective.extend_apply _ _ _
  have hb : ∀ i, b (e i) = z i := fun i => e.injective.extend_apply _ _ _
  have hv0 : ∀ j, j ∉ Set.range e → v j = 0 := by
    intro j hj
    simp [v, show ¬ ∃ i, e i = j from hj]
  refine ⟨b, v, ?_, ?_, ?_, fun j hj => ?_⟩
  · intro j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h
      rw [hb, hz]
    · simp [b, show ¬ ∃ i, e i = j from h]
  · intro j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h
      rw [hv]
      exact (hw i).le
    · exact (hv0 j h).ge
  · exact (Fintype.sum_of_injective e e.injective w v hv0
      (fun i => (hv i).symm)).symm.trans hs
  · rw [← he j hj]
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro i h
      rw [hv0 i h, zero_mul]
    · intro i
      rw [hv, hb]
      rw [RelativeSector.offset, ← mul_div_assoc, mul_neg, neg_div, sub_eq_add_neg]

def diag (a : Fin d → ℂ) : H d →ₗ[ℝ] H d where
  toFun x := WithLp.toLp 2 fun i => a i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' t x := by ext i; simp [Complex.real_smul, mul_left_comm]

@[simp] lemma diag_apply (a : Fin d → ℂ) (x : H d) (i : Fin d) :
    diag a x i = a i * x i := rfl

lemma diag_pow (b : Fin d → ℂ) (x : H d) (j : ℕ) (i : Fin d) :
    ((diag b) ^ j : Module.End ℝ (H d)) x i = b i ^ j * x i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, diag_apply, ih, pow_succ', mul_assoc]

private lemma inner_coords (x y : H d) :
    ⟪x, y⟫ = ∑ i, (y i * conj (x i)).re := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => Complex.inner _ _

lemma diag_lower (a : Fin d → ℂ) (h : ∀ i, μ ≤ (a i).re) (x : H d) :
    μ * ‖x‖ ^ 2 ≤ ⟪x, diag a x⟫ := by
  rw [inner_coords, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diag_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

lemma coord_bound (x y : H d) (hL : 0 ≤ L) (h : ∀ i, ‖x i‖ ≤ L * ‖y i‖) :
    ‖x‖ ≤ L * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i) _

structure Model (d T : ℕ) (μ L β R : ℝ) where
  A : Module.End ℝ (H d)
  B : Module.End ℝ (H d)
  x : H d
  y : H d
  lower : ∀ u, μ * ‖u‖ ^ 2 ≤ ⟪u, A u⟫
  bound : ∀ u, ‖A u‖ ≤ L / 2 * ‖u‖
  approx : ∀ u, ‖B u - A u‖ ≤ β * ‖A u‖
  radius : ‖x‖ = R
  dual : ‖y‖ = 1
  gap : R / 2 ≤ ⟪y, x⟫
  vanish : ∀ j : ℕ, 0 < j → j ≤ T → ⟪y, (B ^ j) x⟫ = 0

private lemma unit_vector (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (v : H d) (hv : ∀ i, ‖v i‖ = Real.sqrt (w i)) : ‖v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, one_pow, ← hs]
  exact Finset.sum_congr rfl fun i _ => by rw [hv, Real.sq_sqrt (hw i)]

private lemma scalar_re (a : ℝ) (z : ℂ) : ((a : ℂ) * z).re = a * z.re := by
  simp [Complex.mul_re]

private lemma pair (b z : Fin d → ℂ) (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u y : H d) (hu : ∀ i, u i = (Real.sqrt (w i) : ℂ))
    (hy : ∀ i, y i = conj (z i ^ T) * (Real.sqrt (w i) : ℂ)) (j : ℕ) :
    ⟪y, ((diag b) ^ j : Module.End ℝ (H d)) u⟫ =
      ∑ i, w i * (z i ^ T * b i ^ j).re := by
  rw [inner_coords]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_pow, hu, hy, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
  have he : b i ^ j * (Real.sqrt (w i) : ℂ) * (z i ^ T * (Real.sqrt (w i) : ℂ)) =
      (w i : ℂ) * (z i ^ T * b i ^ j) := by
    have hh : (Real.sqrt (w i) : ℂ) ^ 2 = (w i : ℂ) := by
      exact_mod_cast Real.sq_sqrt (hw i)
    linear_combination z i ^ T * b i ^ j * hh
  rw [he, scalar_re]

private lemma shift {s : ℝ} (hs : 0 < s) (hβ : 0 ≤ β) (hcircle : s ^ 2 + β ^ 2 = 1)
    (hμ : 0 ≤ μ) (hc : 0 ≤ c) (hL : μ + 2 * c / s ≤ L / 2)
    (v : ℂ) (hv : -β * ‖v‖ ≤ v.re) (hn : ‖v‖ ≤ 2) :
    ∃ a : ℂ, μ ≤ a.re ∧ ‖a‖ ≤ L / 2 ∧ ‖(μ : ℂ) + c * v - a‖ ≤ β * ‖a‖ := by
  obtain ⟨a, ha, hna, herr⟩ := RelativeSector.realize v hs hβ hcircle hv
  refine ⟨(μ : ℂ) + c * a, ?_, ?_, ?_⟩
  · simp only [Complex.add_re, Complex.ofReal_re, scalar_re]
    exact le_add_of_nonneg_right (mul_nonneg hc ha)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hμ,
      Real.norm_of_nonneg hc]
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hna hc) _) ?_
    rw [← mul_div_assoc]
    exact le_trans (add_le_add_right (div_le_div_of_nonneg_right
      (by nlinarith : c * ‖v‖ ≤ 2 * c) hs.le) _) hL
  · rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left herr hc).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hβ
    have : c * ‖a‖ = ‖(c : ℂ) * a‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    rw [this]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_add, scalar_re]
    nlinarith [mul_nonneg hμ (mul_nonneg hc ha)]

lemma construct (hd : T + 2 ≤ d) (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r)
    (hr1 : r < 1) (hzero : μ * r = c * (1 - r) ^ p) (hg : 1 / 2 ≤ r ^ T)
    (hμ : 0 ≤ μ) (hc : 0 ≤ c) (hL : μ + 2 * c / Real.sin (p * π / 2) ≤ L / 2)
    (hR : 0 ≤ R) : Nonempty (Model d T μ L (Real.cos (p * π / 2)) R) := by
  let θ := p * π / 2
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ ≤ π / 2 := by unfold θ; nlinarith [Real.pi_pos]
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  have hb : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht'⟩
  obtain ⟨z, w, hz, hw, hsum, he⟩ := padded hd hp hr hr1 hzero
  let b := fun i => (μ : ℂ) + c * RelativeSector.offset p (z i)
  choose a ha hna herr using fun i => shift hs hb (Real.sin_sq_add_cos_sq θ) hμ hc hL
    (RelativeSector.offset p (z i)) (RelativeSector.offset_re hp hp1 (hz i))
    (RelativeSector.offset_norm hp hp1 (hz i))
  let u : H d := WithLp.toLp 2 fun i => (Real.sqrt (w i) : ℂ)
  let y : H d := WithLp.toLp 2 fun i => conj (z i ^ T) * (Real.sqrt (w i) : ℂ)
  have hu : ‖u‖ = 1 := unit_vector w hw hsum u fun i => by simp [u]
  have hpair : ∀ j : ℕ, j ≤ T →
      ⟪y, ((diag b) ^ j : Module.End ℝ (H d)) u⟫ = if j = 0 then r ^ T else 0 :=
    fun j hj => (pair b z w hw u y (fun _ => rfl) (fun _ => rfl) j).trans (he j hj)
  refine ⟨⟨diag a, diag b, R • u, y, diag_lower a ha, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    apply coord_bound _ _ (le_trans (add_nonneg hμ (div_nonneg (by positivity) hs.le)) hL)
    intro i
    rw [diag_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hna i) (norm_nonneg _)
  · intro x
    apply coord_bound _ _ hb
    intro i
    change ‖b i * x i - a i * x i‖ ≤ _ * ‖a i * x i‖
    rw [← sub_mul, norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (herr i) (norm_nonneg _)
  · rw [norm_smul, Real.norm_of_nonneg hR, hu, mul_one]
  · exact unit_vector w hw hsum y fun i => by simp [y, hz]
  · have hh : ⟪y, u⟫ = r ^ T := by simpa using hpair 0 (Nat.zero_le _)
    rw [real_inner_smul_right, hh]
    nlinarith
  · intro j hj hj'
    rw [map_smul, real_inner_smul_right, hpair j hj', ite_eq_right hj.ne', mul_zero]

namespace Model

open InnerProductSpace Submodule

variable (M : Model d T μ L β R)

def seq (i : Fin (2 * d)) := (M.B ^ (i.val + 1)) M.x

lemma dim_eq : Module.finrank ℝ (H d) = Fintype.card (Fin (2 * d)) := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (H d)]
  simp [H, Complex.finrank_real_complex]

def axes := gramSchmidtOrthonormalBasis (dim_eq (d := d)) M.seq

def Seen (t : ℕ) (i : Fin (2 * d)) : Prop :=
  i.val < t ∧ gramSchmidtNormed ℝ M.seq i ≠ 0

def K (t : ℕ) := span ℝ (M.seq '' {i | i.val < t})

lemma mem_K {t : ℕ} {u : H d} (h : ∀ i, ¬M.Seen t i → M.axes.repr u i = 0) :
    u ∈ M.K t := by
  classical
  rw [← M.axes.sum_repr u]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : M.Seen t i
  · apply Submodule.smul_mem
    unfold axes
    rw [gramSchmidtOrthonormalBasis_apply dim_eq hi.2]
    apply Submodule.smul_mem
    exact span_mono (Set.image_mono (show Set.Iic i ⊆ {j | j.val < t} from
      fun j hj => lt_of_le_of_lt (show j.val ≤ i.val from hj) hi.1))
      (gramSchmidt_mem_span ℝ M.seq le_rfl)
  · rw [h i hi, zero_smul]
    exact Submodule.zero_mem _

lemma coord_zero {t : ℕ} {u : H d} (hu : u ∈ M.K t) {i : Fin (2 * d)}
    (hi : ¬M.Seen t i) : M.axes.repr u i = 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    by_cases h : gramSchmidtNormed ℝ M.seq i = 0
    · exact inner_gramSchmidtOrthonormalBasis_eq_zero dim_eq h j
    · have ht : t ≤ i.val := le_of_not_gt (fun he => hi ⟨he, h⟩)
      exact gramSchmidtOrthonormalBasis_inv_triangular dim_eq M.seq
        (show j < i from Fin.mk_lt_mk.mpr <| lt_of_lt_of_le (show j.val < t from hj) ht)
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, zero_add]
  | smul a x _ hx => rw [real_inner_smul_right, hx, mul_zero]

lemma advance {t : ℕ} (ht : t < 2 * d) {u : H d} (hu : u ∈ M.K t) :
    M.B (u - M.x) ∈ M.K (t + 1) := by
  rw [map_sub]
  apply Submodule.sub_mem
  · induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      change j.val < t at hj
      let k : Fin (2 * d) := ⟨j.val + 1, by omega⟩
      have hk : M.B (M.seq j) = M.seq k := by
        unfold seq
        rw [show k.val = j.val + 1 from rfl, pow_succ' M.B (j.val + 1)]
        rfl
      rw [hk]
      exact subset_span ⟨k, Nat.succ_lt_succ hj, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  · refine subset_span ⟨⟨0, by omega⟩, Nat.zero_lt_succ t, ?_⟩
    simp [seq]

lemma missed {t : ℕ} (ht : t ≤ T) {u : H d} (hu : u ∈ M.K t) :
    R / 2 ≤ ‖u - M.x‖ := by
  have h : ⟪M.y, u⟫ = 0 := by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact M.vanish _ (Nat.zero_lt_succ j.val)
        (le_trans (show j.val + 1 ≤ t from hj) ht)
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, zero_add]
    | smul a x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  have hi := real_inner_le_norm M.y (M.x - u)
  rw [inner_sub_right, h, sub_zero, M.dual, one_mul, norm_sub_rev] at hi
  exact M.gap.trans hi

end Model

end

end LongTails.Proofs.RelativeSpectralModel

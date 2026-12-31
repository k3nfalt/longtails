import LongTails.Proofs.PowerMarginFrame

open Module Finset Real
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginTrim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W : Submodule ℝ E}

noncomputable def remove (U : Submodule ℝ E) (u : E) :=
  (Submodule.span ℝ {u})ᗮ ⊓ U

lemma drop {u : E} (hu : ‖u‖ = 1) (hv : u ∈ U) :
    1 + finrank ℝ (remove U u) = finrank ℝ U := by
  have h := Submodule.finrank_add_inf_finrank_orthogonal
    (show Submodule.span ℝ {u} ≤ U from (Submodule.span_singleton_le_iff_mem _ _).mpr hv)
  rwa [finrank_span_singleton (show u ≠ 0 by intro he; simp [he] at hu)] at h

lemma charge {u : E} (hu : ‖u‖ = 1) (hv : u ∈ U) (x : E) :
    ‖(remove U u).starProjection x‖^2 + ⟪u,x⟫^2 = ‖U.starProjection x‖^2 := by
  let V := Submodule.span ℝ {u}
  let y := U.starProjection x
  have hl : V ≤ U := (Submodule.span_singleton_le_iff_mem _ _).mpr hv
  have he : (remove U u).starProjection x = y - V.starProjection y := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact ⟨Submodule.sub_starProjection_mem_orthogonal _,
        U.sub_mem (U.starProjection_apply_mem _) (hl (V.starProjection_apply_mem _))⟩
    intro z hz
    rw [show x - (y - V.starProjection y) = x-y+V.starProjection y by abel,inner_add_left]
    change ⟪x - U.starProjection x,z⟫ + ⟪V.starProjection y,z⟫ = 0
    rw [Submodule.starProjection_inner_eq_zero _ _ hz.2,zero_add]
    exact hz.1 _ (V.starProjection_apply_mem _)
  have hx : V.starProjection y = ⟪u,x⟫ • u :=
    (DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hl) x).trans
      (Submodule.starProjection_unit_singleton ℝ hu x)
  rw [he,hx,norm_sub_sq_real,real_inner_smul_right,real_inner_comm u y,norm_smul,hu,
    mul_one,Real.norm_eq_abs,sq_abs]
  have ha : ⟪u,y⟫ = ⟪u,x⟫ := by
    unfold y
    rw [← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hv]
  rw [ha]; unfold y; ring

structure Energy (W : Submodule ℝ E) where
  value : Submodule ℝ E → ℝ
  rate : E → ℝ
  axis : ∀ x, rate (W.starProjection x) = rate x
  scale : ∀ c : ℝ, ∀ x, rate (c • x) = c^2 * rate x
  reduce : ∀ U : Submodule ℝ E, ∀ u ∈ U, ‖u‖ = 1 →
    value (remove U u) + rate u = value U

namespace Energy

variable (e : Energy W) (r : ℝ)

lemma detect (hr : 0 ≤ r) (hu : Wᗮ ≤ U) {x : E} (hx : x ∈ U)
    (he : r*‖x‖^2 < e.rate x) :
    ∃ u ∈ U, u ∈ W ∧ ‖u‖ = 1 ∧ r < e.rate u := by
  let y := W.starProjection x
  have hy : y ∈ U := by
    simpa only [sub_sub_cancel] using U.sub_mem hx
      (hu (Submodule.sub_starProjection_mem_orthogonal (K:=W) x))
  have hb : r * ‖y‖^2 < e.rate y := by
    rw [show e.rate y = e.rate x from e.axis x]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2) hr) he
  have hn : 0 < ‖y‖ := by
    by_contra! h
    have hy' := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    have hz := e.scale 0 y
    simp only [zero_smul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at hz
    simp [hy',hz] at hb
  refine ⟨‖y‖⁻¹ • y,U.smul_mem _ hy,W.smul_mem _ (W.starProjection_apply_mem _),?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  rw [e.scale]
  field_simp
  exact hb

lemma thin (hr : 0 ≤ r) (hu : Wᗮ ≤ U) :
    ∃ V ≤ U, Wᗮ ≤ V ∧ (∀ x ∈ V, e.rate x ≤ r*‖x‖^2) ∧
      e.value V + r * (finrank ℝ U : ℝ) ≤ e.value U + r * (finrank ℝ V : ℝ) := by
  induction hdim : finrank ℝ U using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases h : ∀ x ∈ U, e.rate x ≤ r*‖x‖^2
    · exact ⟨U,le_rfl,hu,h,by rw [hdim]⟩
    push Not at h
    obtain ⟨x,hx,he⟩ := h
    obtain ⟨u,hu',hw,h₁,h₂⟩ := e.detect r hr hu hx he
    have hrank := drop h₁ hu'
    have hl : remove U u < U :=
      lt_of_le_of_ne inf_le_right (by intro h; rw [h] at hrank; omega)
    have hkeep : Wᗮ ≤ remove U u :=
      le_inf (Submodule.orthogonal_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)) hu
    obtain ⟨V,hV,hv,hc,hb⟩ := ih _ (show finrank ℝ (remove U u) < n by omega) hkeep rfl
    refine ⟨V,hV.trans hl.le,hv,hc,?_⟩
    have hn : 1 + (finrank ℝ (remove U u) : ℝ) = finrank ℝ U := by exact_mod_cast hrank
    rw [← hdim,← hn]
    linarith only [hb,e.reduce U u hu' h₁,h₂]

noncomputable def pair (f : Energy W) : Energy W where
  value U := e.value U + f.value U
  rate u := e.rate u + f.rate u
  axis x := by rw [e.axis,f.axis]
  scale c x := by rw [e.scale,f.scale,mul_add]
  reduce V x h h' := by linarith only [e.reduce V x h h', f.reduce V x h h']

noncomputable def list {ι : Type*} (s : Finset ι) (x : ι → E)
    (h : ∀ i ∈ s, x i ∈ W) : Energy W where
  value U := ∑ i ∈ s, ‖U.starProjection (x i)‖^2
  rate u := ∑ i ∈ s, ⟪u,x i⟫^2
  axis u := sum_congr rfl fun i hi => by
    rw [Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr (h i hi)]
  scale c u := by simp only [real_inner_smul_left,mul_pow,mul_sum]
  reduce V u hu hn := by rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => charge hn hu _

open MeasureTheory

noncomputable def random {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → E}
    (hf : MemLp f 2 μ) (h : ∀ x, f x ∈ W) : Energy W where
  value U := ∫ z, ‖U.starProjection (f z)‖^2 ∂μ
  rate u := ∫ z, ⟪u,f z⟫^2 ∂μ
  axis u := integral_congr_ae (ae_of_all _ fun z => by
    dsimp only
    rw [Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr (h z)])
  scale c u := by simp only [real_inner_smul_left,mul_pow,integral_const_mul]
  reduce V u hu hn := by
    have h₁ : Integrable (fun z => ‖(remove V u).starProjection (f z)‖^2) μ :=
      hf.norm.integrable_sq.mono' (((((remove V u).starProjection.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable).norm).pow 2)) (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2)
    rw [← integral_add h₁ (hf.const_inner u).integrable_sq]
    exact integral_congr_ae (ae_of_all _ fun z => charge hn hu _)

end Energy

end LongTails.Proofs.PowerMarginTrim

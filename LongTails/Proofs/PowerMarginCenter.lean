import Mathlib.Analysis.Convex.Radon
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
import LongTails.Setups.PowerMarginConvex

open MeasureTheory
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open scoped Pointwise RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginCenter

variable {d : ℕ} {K : Set (Point d)} {a r : ℝ}

lemma translated (hc : IsCompact K) (hv : Convex ℝ K) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {C : Set (Point d)} (hs : C ⊆ K) (hC : IsCompact C)
    {x y : Point d} (hx : x ∈ K) (hy : y ∈ K) :
    volume.real C - d*r*volume.real K ≤
      volume.real (K ∩ (fun z => z + r • (x-y)) ⁻¹' C) := by
  let f := fun z => z + r • (x-y)
  let A := K ∩ f ⁻¹' C
  have hf : Continuous f := by unfold f; fun_prop
  have hA : IsCompact A := hc.inter_right (hC.isClosed.preimage hf)
  have hn : volume K ≠ ⊤ := hc.measure_lt_top.ne
  have hB : K \ A ⊆ (K \ AffineMap.homothety y (1-r) '' K) ∪ f ⁻¹' (K \ C) := by
    rintro z ⟨hz,ha⟩
    by_cases h : z ∈ AffineMap.homothety y (1-r) '' K
    · right
      refine ⟨?_,fun he => ha ⟨hz,he⟩⟩
      obtain ⟨u,hu,rfl⟩ := h
      change (1-r) • (u-y) + y + r • (x-y) ∈ K
      rw [show (1-r) • (u-y) + y + r • (x-y) = (1-r) • u + r • x by module]
      exact hv hu hx (sub_nonneg.mpr hr') hr (by ring)
    exact Or.inl ⟨hz,h⟩
  have hs' : AffineMap.homothety y (1-r) '' K ⊆ K := by
    rintro _ ⟨u,hu,rfl⟩
    change (1-r) • (u-y) + y ∈ K
    rw [show (1-r) • (u-y) + y = (1-r) • u + r • y by module]
    exact hv hu hy (sub_nonneg.mpr hr') hr (by ring)
  have h₁ : volume (K \ AffineMap.homothety y (1-r) '' K) ≠ ⊤ :=
    measure_ne_top_of_subset Set.sdiff_subset hn
  have h₂ : volume (f ⁻¹' (K \ C)) ≠ ⊤ := by
    unfold f
    rw [measure_preimage_add_right]
    exact measure_ne_top_of_subset Set.sdiff_subset hn
  have h := (measureReal_mono hB (measure_union_ne_top h₁ h₂)).trans (measureReal_union_le _ _)
  have htr : volume.real (f ⁻¹' (K \ C)) = volume.real (K \ C) :=
    congrArg ENNReal.toReal (measure_preimage_add_right _ _ _)
  have hcont : Continuous (AffineMap.homothety y (1-r)) := by
    change Continuous (fun z : Point d => (1-r) • (z-y) + y)
    fun_prop
  rw [htr,measureReal_sdiff hs hC.measurableSet hn,measureReal_sdiff hs'
    (hc.image hcont).measurableSet hn,measureReal_sdiff (show A ⊆ K from Set.inter_subset_left)
      hA.measurableSet hn] at h
  have hvol : volume.real (AffineMap.homothety y (1-r) '' K) = (1-r)^d * volume.real K := by
    rw [measureReal_def,Measure.addHaar_image_homothety,finrank_euclideanSpace_fin,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _),abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hr') _)]
    rfl
  rw [hvol] at h
  have hh := one_add_mul_le_pow (by linarith : -2 ≤ -r) d
  rw [← sub_eq_add_neg] at hh
  change _ ≤ volume.real A
  linarith only [h,mul_le_mul_of_nonneg_right hh (measureReal_nonneg (μ := volume) (s := K))]



lemma centroid [NeZero d] (hc : IsCompact K) (hv : Convex ℝ K) (hp : 0 < volume.real K)
    (ha : 0 < a) (ha' : d*a ≤ 1/32) :
    ∃ c ∈ K, ∀ C ⊆ K, IsCompact C → Convex ℝ C →
      (1-a)*volume.real K ≤ volume.real C → ∀ w ∈ K-K, c + a • w ∈ C := by
  classical
  let c := (volume.real K)⁻¹ • ∫ x in K, x
  have hne : K.Nonempty := by
    by_contra! h
    simp [h] at hp
  have hd : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hd' : (0:ℝ) < d := by linarith
  have ha₁ : a ≤ 1/32 := by nlinarith
  have H (C : Set (Point d)) (hs : C ⊆ K) (hC : IsCompact C) (hcv : Convex ℝ C)
      (hm : (1-a)*volume.real K ≤ volume.real C) (w) (hw : w ∈ K-K) :
      c + a • w ∈ C := by
    by_contra h
    obtain ⟨f,u,hfu,hu⟩ := geometric_hahn_banach_closed_point hcv hC.isClosed h
    obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hne f.continuous.continuousOn
    obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn hne f.continuous.continuousOn
    have hfy : f y ≤ u := by
      have hne' : C.Nonempty := by
        by_contra! he
        have := mul_pos (show 0 < 1-a by linarith) hp
        simp [he] at hm
        linarith
      obtain ⟨z,hz⟩ := hne'
      exact le_trans (hmin (hs hz)) (hfu z hz).le
    let D := f x - f y
    have hD : 0 ≤ D := sub_nonneg.mpr (hmax hy)
    have hw' : f w ≤ D := by
      obtain ⟨v,hv',z,hz,rfl⟩ := hw
      rw [map_sub]
      exact sub_le_sub (hmax hv') (hmin hz)
    let t := 1/(2*(d:ℝ))
    have ht : 0 < t := by unfold t; positivity
    have ht' : t ≤ 1 := by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
    have hdt : d*t = 1/2 := by unfold t; field_simp
    let A := K ∩ (fun z => z + t • (x-y)) ⁻¹' C
    have hA : MeasurableSet A := hc.measurableSet.inter
      (hC.measurableSet.preimage (by fun_prop))
    have hB : MeasurableSet (K \ C) := hc.measurableSet.diff hC.measurableSet
    have hl : volume.real K/4 ≤ volume.real A := by
      refine le_trans ?_ (translated hc hv ht.le ht' hs hC hx hy)
      rw [hdt]
      nlinarith
    have hn : volume K ≠ ⊤ := hc.measure_lt_top.ne
    have hi (s : Set (Point d)) (hs' : MeasurableSet s) (b : ℝ) :
        IntegrableOn (s.indicator (fun _ => b)) K volume :=
      (integrableOn_const hn).indicator hs'
    have h₁ := hi (K \ C) hB D
    have h₂ := hi A hA (t*D)
    have hi' : IntegrableOn (fun _ => u) K volume := integrableOn_const hn
    have hv' := setIntegral_mono_on
      (ContinuousOn.integrableOn_compact (μ := volume) hc f.continuous.continuousOn)
      ((hi'.add h₁).sub h₂) hc.measurableSet
    have hbound (z) (hz : z ∈ K) :
        f z ≤ u + (K \ C).indicator (fun _ => D) z - A.indicator (fun _ => t*D) z := by
      by_cases he : z ∈ A
      · have hfz := hfu _ he.2
        change f (z + t • (x-y)) < u at hfz
        rw [map_add,map_smul,smul_eq_mul,map_sub] at hfz
        rw [Set.indicator_of_mem he]
        have h₀ : 0 ≤ (K \ C).indicator (fun _ => D) z := Set.indicator_nonneg (fun _ _ => hD) _
        unfold D at *
        linarith
      rw [Set.indicator_of_notMem he,sub_zero]
      by_cases hz' : z ∈ C
      · rw [Set.indicator_of_notMem (show z ∉ K \ C from fun h => h.2 hz'),add_zero]
        exact (hfu z hz').le
      rw [Set.indicator_of_mem (show z ∈ K \ C from ⟨hz,hz'⟩)]
      exact (show f z ≤ f x from hmax hz).trans (by unfold D; linarith)
    have hb := hv' hbound
    have hx' : IntegrableOn (fun z => z) K volume :=
      ContinuousOn.integrableOn_compact hc continuous_id.continuousOn
    change (∫ z in K, f z) ≤ ∫ z in K, (fun _ => u) z +
      (K \ C).indicator (fun _ => D) z - A.indicator (fun _ => t*D) z at hb
    rw [integral_sub (show IntegrableOn (fun z => u + (K \ C).indicator (fun _ => D) z) K volume from hi'.add h₁) h₂,integral_add hi' h₁,
      f.integral_comp_comm hx',setIntegral_indicator hB,setIntegral_indicator hA,
      Set.inter_eq_self_of_subset_right (show A ⊆ K from Set.inter_subset_left),
      Set.inter_eq_self_of_subset_right Set.sdiff_subset,setIntegral_const,setIntegral_const,
      setIntegral_const,measureReal_sdiff hs hC.measurableSet hn] at hb
    simp only [smul_eq_mul] at hb
    have hta : 2*a ≤ t/4 := by
      unfold t
      field_simp
      linarith
    have h₃ : (volume.real K - volume.real C)*D ≤ a*volume.real K*D :=
      mul_le_mul_of_nonneg_right (by linarith only [hm]) hD
    have h₄ : 2*a*volume.real K*D ≤ volume.real A*(t*D) := by
      have := mul_le_mul_of_nonneg_right hta hp.le
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hD
    unfold c at hu
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← div_eq_inv_mul] at hu
    have hu' := (lt_div_iff₀ hp).mp (sub_lt_iff_lt_add.mpr hu)
    linarith only [hu',hb,h₃,h₄,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' ha.le) hp.le]
  obtain ⟨x,hx⟩ := hne
  refine ⟨c,?_,H⟩
  simpa using H K Set.Subset.rfl hc hv (by nlinarith) _ ⟨x,hx,x,hx,rfl⟩


noncomputable def stretch (v : Point d) : Point d →ₗ[ℝ] Point d :=
  LinearMap.id + (innerₛₗ ℝ v).smulRight v

lemma stretch_apply (v z : Point d) : stretch v z = z + ⟪v,z⟫ • v := rfl

lemma stretch_det {v : Point d} (hv : ‖v‖ = 1) : LinearMap.det (stretch v) = 2 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have h : LinearMap.toMatrix b b (stretch v) =
      1 + Matrix.replicateCol Unit v.ofLp * Matrix.replicateRow Unit v.ofLp := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [b,stretch_apply,Matrix.mul_apply,Matrix.one_apply,EuclideanSpace.inner_single_right,
      mul_comm]
  rw [← LinearMap.det_toMatrix b,h,Matrix.det_one_add_replicateCol_mul_replicateRow]
  have he := real_inner_self_eq_norm_sq v
  rw [hv,EuclideanSpace.inner_eq_star_dotProduct] at he
  simp at he
  linarith

lemma max_frame [NeZero d] (hc : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hx : Metric.closedBall 0 r ⊆ K) :
    ∃ T : Point d ≃ₗ[ℝ] Point d, (∀ x ∈ K, ‖T x‖^2 ≤ d) ∧
      ∀ v : Point d, ‖v‖ = 1 → ∃ x ∈ K, 1/4 < |⟪v,T x⟫| := by
  classical
  have hd : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hd' : (0:ℝ) < d := by linarith
  let A := {T : Point d →L[ℝ] Point d | ∀ x ∈ K, ‖T x‖^2 ≤ d}
  have hA : IsCompact A := by
    have h₀ : IsClosed A := by
      simp only [A,Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const
    refine (isCompact_closedBall 0 (Real.sqrt d / r)).of_isClosed_subset h₀ ?_
    intro T hT
    apply mem_closedBall_zero_iff.mpr
    apply T.opNorm_le_bound (by positivity)
    intro x
    by_cases hz : x = 0
    · simp [hz]
    have hxp := norm_pos_iff.mpr hz
    have hxr : ‖(r/‖x‖) • x‖ = r := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      field_simp
    have h := Real.le_sqrt_of_sq_le (hT _ (hx (mem_closedBall_zero_iff.mpr hxr.le)))
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity)] at h
    field_simp at h ⊢
    linarith
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : Point d)
  let t := (|R|+1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let T₀ := t • ContinuousLinearMap.id ℝ (Point d)
  have h₀ : T₀ ∈ A := by
    intro x hx'
    have h : ‖T₀ x‖ ≤ 1 := by
      change ‖t • x‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg ht.le]
      unfold t
      rw [inv_mul_le_iff₀ (by positivity),mul_one]
      linarith [mem_closedBall_zero_iff.mp (hR hx'),le_abs_self R]
    nlinarith [norm_nonneg (T₀ x)]
  obtain ⟨T,hT,hm⟩ := hA.exists_isMaxOn ⟨T₀,h₀⟩
    ContinuousLinearMap.continuous_det.abs.continuousOn
  have hn : 0 < |LinearMap.det T.toLinearMap| := by
    refine lt_of_lt_of_le ?_ (hm h₀)
    change 0 < |LinearMap.det (t • LinearMap.id (M := Point d) (R := ℝ))|
    rw [LinearMap.det_smul,LinearMap.det_id]
    positivity
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hu : IsUnit (LinearMap.toMatrix b b T.toLinearMap).det := by
    rw [LinearMap.det_toMatrix]
    exact isUnit_iff_ne_zero.mpr (abs_pos.mp hn)
  refine ⟨LinearEquiv.ofIsUnitDet hu,hT,?_⟩
  intro v hv
  by_contra! h
  let c := 1-1/(4*(d:ℝ))
  have hc₁ : 0 < c := by unfold c; field_simp; linarith
  have hc₂ : c ≤ 1 := by unfold c; exact sub_le_self _ (by positivity)
  let S := (c • ((stretch v).comp T.toLinearMap)).toContinuousLinearMap
  have hS : S ∈ A := by
    intro x hk
    change ‖c • stretch v (T x)‖^2 ≤ _
    rw [norm_smul,mul_pow,Real.norm_of_nonneg hc₁.le,stretch_apply,
      norm_add_sq_real,real_inner_smul_right,real_inner_comm v (T x),
      norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs]
    have h₁ : |⟪v,T x⟫| ≤ 1/4 := h x hk
    have h₂ : ⟪v,T x⟫ ^ 2 ≤ (1/4:ℝ)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₁ _
    refine le_trans (mul_le_mul (show c^2 ≤ c by nlinarith)
      (show ‖T x‖^2 + 2*(⟪v,T x⟫*⟪v,T x⟫) + ⟪v,T x⟫^2 ≤ d + 1/4 by
        nlinarith [hT x hk]) (by nlinarith) hc₁.le) ?_
    unfold c
    field_simp
    linarith
  have h₁ : 3/4 ≤ c^d := by
    have h₂ := one_add_mul_le_pow (show -2 ≤ -(1/(4*(d:ℝ))) by field_simp; linarith) d
    unfold c
    rw [sub_eq_add_neg]
    refine le_trans ?_ h₂
    field_simp
    linarith
  have h₃ : |LinearMap.det (c • ((stretch v).comp T.toLinearMap))| ≤
      |LinearMap.det T.toLinearMap| := hm hS
  rw [LinearMap.det_smul,finrank_euclideanSpace_fin,LinearMap.det_comp,stretch_det hv,
    abs_mul,abs_mul,abs_of_pos (by positivity : 0 < c^d),abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₃
  nlinarith


lemma inscribed [NeZero d] (hc : IsCompact K) (hv : Convex ℝ K) {x : Point d}
    {r : ℝ} (hr : 0 < r) (hx : Metric.closedBall x r ⊆ K) :
    ∃ V : Point d ≃ₗ[ℝ] Point d, (∀ u ∈ K-K, ∑ i, |V.symm u i| ≤ d) ∧
      ∀ v : Point d, ‖v‖ ≤ 1 → (1/4:ℝ) • V v ∈ K-K := by
  have hc' : IsCompact (K - K) := by
    rw [show K - K = (fun p : Point d × Point d => p.1 - p.2) '' (K ×ˢ K) by
      ext y
      constructor
      · rintro ⟨u,hu,z,hz,rfl⟩
        exact ⟨(u,z),⟨hu,hz⟩,rfl⟩
      · rintro ⟨⟨u,z⟩,⟨hu,hz⟩,rfl⟩
        exact ⟨u,hu,z,hz,rfl⟩]
    exact (hc.prod hc).image (continuous_fst.sub continuous_snd)
  have h₀ : Metric.closedBall 0 r ⊆ K-K := by
    intro u hu
    refine ⟨u+x,hx ?_,x,hx (Metric.mem_closedBall_self hr.le),add_sub_cancel_right ..⟩
    simpa [Metric.mem_closedBall,dist_eq_norm] using hu
  obtain ⟨T,hT,hw⟩ := max_frame hc' hr h₀
  refine ⟨T.symm,?_,?_⟩
  · intro u hu
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |T u i|) (fun _ => (1:ℝ))
    simp only [sq_abs,mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at h
    have h' := hT u hu
    rw [EuclideanSpace.norm_sq_eq] at h'
    simp only [Real.norm_eq_abs,sq_abs] at h'
    change ∑ i, |T u i| ≤ (d:ℝ)
    nlinarith only [h,mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg d),Nat.cast_nonneg (α := ℝ) d]
  intro v hv'
  by_contra hh
  obtain ⟨f,u,hfu,hu⟩ := geometric_hahn_banach_closed_point (hv.sub hv) hc'.isClosed hh
  let g := f.comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let z := (InnerProductSpace.toDual ℝ (Point d)).symm g
  have hz (w : Point d) : ⟪z,w⟫ = f (T.symm w) := InnerProductSpace.toDual_symm_apply
  rw [map_smul,smul_eq_mul,← hz] at hu
  have hup : 0 < u := by
    simpa using hfu 0 (h₀ (Metric.mem_closedBall_self hr.le))
  have h₁ : u < ‖z‖ / 4 := by
    linarith [real_inner_le_norm z v,mul_le_of_le_one_right (norm_nonneg z) hv']
  have h₂ : 0 < ‖z‖ := by linarith
  obtain ⟨w,hw',h⟩ := hw (‖z‖⁻¹ • z) (by simp [norm_smul,h₂.ne'])
  rw [real_inner_smul_left,hz,T.symm_apply_apply,abs_mul,abs_of_pos (inv_pos.mpr h₂),
    lt_inv_mul_iff₀ h₂] at h
  have hn : -w ∈ K-K := by
    obtain ⟨a,ha,b,hb,he⟩ := hw'
    exact ⟨b,hb,a,ha,by rw [← he,neg_sub]⟩
  have hf := hfu _ hn
  rw [map_neg] at hf
  have := abs_lt.mpr (show -u < f w ∧ f w < u from ⟨by linarith,hfu _ hw'⟩)
  linarith

variable {α : ℝ}

structure Frame (K : Set (Point d)) (α : ℝ) where
  c : Point d
  V : Point d ≃ₗ[ℝ] Point d
  mem : c ∈ K
  small : ∀ z : Point d, ‖z‖ ≤ 1 → (1/4:ℝ) • V z ∈ K-K
  span : ∀ x ∈ K, ∑ i, |V.symm (x-c) i| ≤ d
  deep : ∀ C ⊆ K, IsCompact C → Convex ℝ C →
    (1-d*α)*volume.real K ≤ volume.real C →
    ∀ z : Point d, ‖z‖ ≤ 1 → c + (d*α/4) • V z ∈ C

lemma frame [NeZero d] (hc : IsCompact K) (hv : Convex ℝ K) (hp : 0 < volume.real K)
    {x : Point d} {r : ℝ} (hr : 0 < r) (hx : Metric.closedBall x r ⊆ K)
    (ha : 0 < α) (ha' : d*(d*α) ≤ 1/32) :
    Nonempty (Frame K α) := by
  have hd : 0 < d := NeZero.pos d
  obtain ⟨c,hcK,hh⟩ := centroid hc hv hp (by positivity) ha'
  obtain ⟨V,hs,ht⟩ := inscribed hc hv hr hx
  refine ⟨c,V,hcK,ht,fun u hu => hs _ ⟨u,hu,c,hcK,rfl⟩,?_⟩
  intro C h₀ h₁ h₂ h₃ z hz
  simpa only [smul_smul,div_eq_mul_inv,one_mul] using hh C h₀ h₁ h₂ h₃ _ (ht z hz)

lemma Frame.mem_probe (F : Frame K α) (hc : IsCompact K) (hv : Convex ℝ K)
    (ha : 0 < α) (z : Point d) (hz : ‖z‖ ≤ 1) :
    F.c + (d*α/4) • F.V z ∈ K :=
  F.deep K Set.Subset.rfl hc hv (mul_le_of_le_one_left measureReal_nonneg
    (sub_le_self _ (by positivity))) z hz

end LongTails.Proofs.PowerMarginCenter


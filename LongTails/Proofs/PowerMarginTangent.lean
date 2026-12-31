import LongTails.Algorithms.PowerMarginCuts
import LongTails.Proofs.PreferenceRangeWalk

open LongTails.Proofs.PowerMarginCenter
open LongTails.Setups.StronglyConvexDueling (Ball Point)
open LongTails.Algorithms.PowerMarginCuts
open scoped RealInnerProductSpace Pointwise
open MeasureTheory

namespace LongTails.Proofs.PowerMarginTangent

variable {d : ℕ} {K : Set (Point d)} {α h : ℝ} {z v : Point d}

lemma axes_length : (axes d).length = 2*d := by simp [axes,mul_comm]

lemma axes_norm (h : v ∈ axes d) : ‖v‖ = 1 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  split <;> simp

lemma axes_sum (u : Point d) :
    ∑ i, u i • EuclideanSpace.single i 1 = u := by
  ext j
  simp [Pi.single_apply]

lemma axial [NeZero d] (ℓ : Point d →ₗ[ℝ] ℝ) {A B : ℝ}
    (hb : ∀ v ∈ axes d, ℓ v ≤ B) (u : Point d) (hu : ∑ i, |u i| ≤ d*A) :
    ℓ u ≤ d*(A*B) := by
  have hh (i : Fin d) : |ℓ (EuclideanSpace.single i 1)| ≤ B := by
    have h₁ := hb _ (List.mem_map.mpr ⟨(i,true),by simp,rfl⟩)
    have h₂ := hb _ (List.mem_map.mpr ⟨(i,false),by simp,rfl⟩)
    simp only [Bool.false_eq_true,ite_false,ite_true,map_neg] at h₁ h₂
    exact abs_le.mpr ⟨by linarith,h₁⟩
  calc
    _ = ∑ i, u i * ℓ (EuclideanSpace.single i 1) := by
      conv => lhs; rw [← axes_sum u]
      simp [map_sum]
    _ ≤ ∑ i, |u i| * B := Finset.sum_le_sum fun i _ =>
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh i) (abs_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hu ((abs_nonneg _).trans (hh 0))

lemma dir_norm (hz : z ≠ 0) : ‖direction z‖ = 1 := by
  simp [direction,norm_smul,norm_ne_zero_iff.mpr hz]

lemma dir_scale (z : Point d) : ‖z‖ • direction z = z := by
  by_cases h : z = 0
  · simp [h]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) z

lemma move_sq (hh : 0 < h) (hh' : h ≤ 1/2) (hz : z ≠ 0) (hv : ‖v‖ = 1) :
    ‖move h z v‖^2 ≤ (1-h^2/2) * ‖z‖^2 := by
  let t := direction z
  let w := v - ⟪t,v⟫ • t
  have ht : ‖t‖ = 1 := dir_norm hz
  have hw : ‖w‖^2 ≤ 1 := by
    unfold w
    rw [norm_sub_sq_real,real_inner_smul_right,
      real_inner_comm v t,hv,norm_smul,ht,mul_one,Real.norm_eq_abs,sq_abs]
    nlinarith
  have h₀ : ⟪z,w⟫ = 0 := by
    rw [← dir_scale z]
    change ⟪‖z‖ • t,v - ⟪t,v⟫ • t⟫ = _
    rw [real_inner_smul_left,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ht]
    ring
  change ‖(1-h^2) • z + (h*‖z‖) • w‖^2 ≤ _
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h₀]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hi : h^2 ≤ 1/2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ h^2*‖z‖^2 by positivity),
    mul_le_mul_of_nonneg_left hi (show 0 ≤ h^2*‖z‖^2 by positivity)]

lemma slice_geometry [NeZero d] (F : Frame K α) (hc : IsCompact K) (hv : Convex ℝ K)
    (ha : 0 < α) (hz : z ≠ 0) :
    IsCompact (slice F z) ∧ Convex ℝ (slice F z) ∧
      volume.real (slice F z) ≤ (1-d*α)*volume.real K := by
  have ht : Continuous (fun x => ⟪direction z,F.V.symm (x-F.c)⟫) :=
    continuous_const.inner (F.V.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const))
  have h₁ : IsCompact (slice F z) := hc.inter_right (isClosed_le ht continuous_const)
  have h₂ : Convex ℝ (slice F z) := by
    apply hv.inter
    intro x hx y hy a b ha' hb' he
    change ⟪_,F.V.symm (a • x + b • y - F.c)⟫ ≤ _
    rw [show a • x + b • y - F.c = a • (x-F.c) + b • (y-F.c) by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul],
      map_add,map_smul,map_smul,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha')
      (mul_le_mul_of_nonneg_left hy hb')).trans_eq (by rw [← add_mul,he,one_mul])
  refine ⟨h₁,h₂,?_⟩
  by_contra! h
  have h₃ := (F.deep _ Set.inter_subset_left h₁ h₂ h.le _ (dir_norm hz).le).2
  change ⟪direction z,F.V.symm (F.c + _ - F.c)⟫ ≤ _ at h₃
  rw [add_sub_cancel_left,map_smul,F.V.symm_apply_apply,real_inner_smul_right,
    real_inner_self_eq_norm_sq,dir_norm hz] at h₃
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  field_simp at h₃
  linarith


variable {r a : ℝ} {G : NNReal} {f : Point d → ℝ} {q : Plan}

structure Region (K : Set (Point d)) : Prop where
  comp : IsCompact K
  conv : Convex ℝ K
  sub : K ⊆ Ball d

structure Size (q : Plan) (d : ℕ) (a : ℝ) : Prop where
  alpha : 0 < q.α
  step : 0 < q.h
  small : q.h ≤ 1/2
  radius : 0 < q.r
  limited : q.r + 2*d*q.h ≤ d*q.α/8
  tol : 0 < q.e
  fine : 2*d*q.e ≤ q.h^2*q.r*a
  long : (1-q.h^2/2)^q.M * (2*d)^2 < 1

lemma feasible (H : Region K) (S : Size q d a) (F : Frame K q.α)
    (hz : ‖z‖ ≤ 1) : point F q.r z ∈ Ball d := by
  have hr : q.r ≤ d*q.α/4 := by
    have hl : d*q.α/8 = d*q.α/4/2 := by ring
    linarith only [hl,S.limited,S.radius,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) S.step.le]
  apply H.sub
  obtain ⟨t,ht,he⟩ : ∃ t ∈ Set.Icc (0:ℝ) 1, t * (d*q.α/4) = q.r := by
    have h := S.radius.trans_le hr
    exact ⟨_,⟨div_nonneg S.radius.le h.le,(div_le_one h).mpr hr⟩,div_mul_cancel₀ _ h.ne'⟩
  have hu := H.conv F.mem (F.mem_probe H.comp H.conv S.alpha z hz)
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  rwa [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul,smul_smul,he] at hu

lemma apply_bound (H : Region K) (F : Frame K α) (hz : ‖z‖ ≤ 1) :
    ‖F.V z‖ ≤ 8*d := by
  have hc (i : Fin d) : ‖F.V (EuclideanSpace.single i 1)‖ ≤ 8 := by
    obtain ⟨u,hu,w,hw,he⟩ := F.small (EuclideanSpace.single i 1) (by simp)
    have h : ‖u-w‖ ≤ 2 := (norm_sub_le u w).trans
      (by linarith [mem_closedBall_zero_iff.mp (H.sub hu), mem_closedBall_zero_iff.mp (H.sub hw)])
    change u-w = _ at he
    rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)] at h
    linarith
  rw [← axes_sum z,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, (8:ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_smul,norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le z i).trans hz)).trans (hc i)
    _ = _ := by simp [mul_comm]

noncomputable def slope (F : Frame K α) (r : ℝ) (p : Point d) : Point d →ₗ[ℝ] ℝ where
  toFun u := r * ⟪p,F.V u⟫
  map_add' x y := by rw [map_add,inner_add_right,mul_add]
  map_smul' c x := by rw [map_smul,real_inner_smul_right,RingHom.id_apply,smul_eq_mul]; ring

lemma support (H : Region K) (S : Size q d a) (F : Frame K q.α)
    (hf : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d)) (hz : ‖z‖ ≤ 1) :
    ∃ ℓ : Point d →ₗ[ℝ] ℝ,
      (∀ w : Point d, ‖w‖ ≤ 1 → f (point F q.r z) + ℓ w - ℓ z ≤ f (point F q.r w)) ∧
      (∀ x ∈ K, q.r * (f (point F q.r z)-f x) + ℓ (F.V.symm (x-F.c)) ≤ q.r * ℓ z) := by
  obtain ⟨p,hp⟩ := PreferenceRangeWalk.support_on hf hl (feasible H S F hz)
  refine ⟨slope F q.r p,?_,?_⟩
  · intro w hw
    have h := hp _ (feasible H S F hw)
    unfold point at h
    rw [add_sub_add_left_eq_sub,inner_sub_right,real_inner_smul_right,real_inner_smul_right] at h
    simpa only [slope,LinearMap.coe_mk,AddHom.coe_mk,point,add_sub_assoc] using h
  intro x hx
  have h := hp x (H.sub hx)
  unfold point at h
  rw [← sub_sub,inner_sub_right,real_inner_smul_right] at h
  change q.r * (f _-f x) + q.r * ⟪p,F.V (F.V.symm (x-F.c))⟫ ≤ q.r*(q.r*⟪p,F.V z⟫)
  rw [F.V.apply_symm_apply]
  unfold point
  linarith only [mul_le_mul_of_nonneg_left h S.radius.le]


structure High (F : Frame K q.α) (f : Point d → ℝ) (z : Point d) : Prop where
  unit : ‖z‖ ≤ 1
  axes_le : ∀ v ∈ axes d, f (point F q.r v) ≤ f (point F q.r z) + q.e

lemma above [NeZero d] (H : Region K) (S : Size q d a) (F : Frame K q.α)
    (hf : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d))
    {x : Point d} (hx : x ∈ K) (hg : a ≤ f F.c - f x) (hz : High (q := q) F f z) :
    q.e ≤ q.h^2*(f (point F q.r z)-f F.c) := by
  obtain ⟨ℓ,h₁,h₂⟩ := support H S F hf hl (z := 0) (by simp)
  have hw := h₂ x hx
  have h₀ : point F q.r 0 = F.c := by simp [point]
  rw [h₀,map_zero] at hw
  have hu (v) (hv : v ∈ axes d) : ℓ v ≤ f (point F q.r z) + q.e - f F.c := by
    have h := h₁ v (axes_norm hv).le
    rw [h₀,map_zero] at h
    linarith only [h,hz.axes_le v hv]
  have hu' := axial ℓ hu (A := 1) (-F.V.symm (x-F.c))
    (by simpa only [PiLp.neg_apply,abs_neg,mul_one] using F.span x hx)
  rw [map_neg] at hu'
  have hh : q.h^2 ≤ 1 := by nlinarith [S.step,S.small]
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hb : q.r*a ≤ d*(f (point F q.r z) + q.e - f F.c) := by
    linarith only [hu',hw,mul_le_mul_of_nonneg_left hg S.radius.le]
  apply le_of_mul_le_mul_left _ hd
  linarith only [S.fine,mul_le_mul_of_nonneg_left hb (sq_nonneg q.h),
    mul_le_mul_of_nonneg_left hh (mul_nonneg hd.le S.tol.le)]

lemma length_bound [NeZero d] (H : Region K) (S : Size q d a) (F : Frame K q.α)
    (hf : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d))
    {x : Point d} (hx : x ∈ K) (hg : a ≤ f F.c - f x) (hz : High (q := q) F f z) :
    1 ≤ 2*d*‖z‖ := by
  obtain ⟨ℓ,h₁,_⟩ := support H S F hf hl hz.unit
  have hw := h₁ 0 (by simp)
  rw [map_zero,show point F q.r 0 = F.c by simp [point]] at hw
  have he := above H S F hf hl hx hg hz
  have hh : q.h^2 ≤ 1 := by nlinarith [S.step,S.small]
  have hp : 0 < f (point F q.r z) - f F.c :=
    pos_of_mul_pos_right (S.tol.trans_le he) (sq_nonneg _)
  have hu (v) (hv : v ∈ axes d) : ℓ v ≤ 2*ℓ z := by
    linarith only [h₁ v (axes_norm hv).le,hz.axes_le v hv,hw,he,
      mul_le_of_le_one_left hp.le hh]
  have H' := axial ℓ hu (A := ‖z‖) z (by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => PiLp.norm_apply_le z i))
  apply le_of_mul_le_mul_right _ (show 0 < ℓ z by linarith only [hp,hw])
  linarith only [H']

lemma move_le (S : Size q d a) (hz : ‖z‖ ≤ 1) (hne : z ≠ 0) (hv : v ∈ axes d) :
    ‖move q.h z v‖ ≤ 1 := by
  have hh := move_sq S.step S.small hne (axes_norm hv)
  nlinarith only [hh,pow_le_pow_left₀ (norm_nonneg _) hz 2,sq_nonneg (q.h * ‖z‖)]

noncomputable def residual (ℓ : Point d →ₗ[ℝ] ℝ) (z : Point d) : Point d →ₗ[ℝ] ℝ where
  toFun u := ‖z‖ * ℓ u - ℓ z * ⟪direction z,u⟫
  map_add' x y := by rw [map_add,inner_add_right]; ring
  map_smul' c x := by rw [map_smul,real_inner_smul_right,RingHom.id_apply,smul_eq_mul,smul_eq_mul]; ring

lemma retain [NeZero d] (H : Region K) (S : Size q d a) (F : Frame K q.α)
    (hf : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d))
    {x : Point d} (hx : x ∈ K) (hg : a ≤ f F.c - f x) (hz : High (q := q) F f z)
    (hne : z ≠ 0)
    (hs : ∀ v ∈ axes d, f (point F q.r (move q.h z v)) ≤ f (point F q.r z) + q.e)
    {y : Point d} (hy : y ∈ K) (hcy : f y ≤ f F.c) : y ∈ slice F z := by
  obtain ⟨ℓ,h₁,h₂⟩ := support H S F hf hl hz.unit
  have hw := h₁ 0 (by simp)
  rw [map_zero,show point F q.r 0 = F.c by simp [point]] at hw
  have he := above H S F hf hl hx hg hz
  have hp : 0 < f (point F q.r z) - f F.c :=
    pos_of_mul_pos_right (S.tol.trans_le he) (sq_nonneg _)
  have hℓ : 0 < ℓ z := by linarith only [hw,hp]
  have hu (v) (hv : v ∈ axes d) : residual ℓ z v ≤ 2*q.h*ℓ z := by
    have ht : ‖z‖ * ℓ (direction z) = ℓ z := by
      rw [← smul_eq_mul,← map_smul,dir_scale]
    have h := (h₁ _ (move_le S hz.unit hne hv)).trans (hs v hv)
    simp only [move,map_add,map_sub,map_smul,smul_eq_mul] at h
    apply le_of_mul_le_mul_left _ S.step
    change q.h*(‖z‖ * ℓ v - ℓ z * ⟪direction z,v⟫) ≤ _
    linarith only [h,he,mul_le_mul_of_nonneg_left hw (sq_nonneg q.h),
      congrArg (fun t : ℝ => q.h*⟪direction z,v⟫*t) ht]
  let u := F.V.symm (y-F.c)
  have hw' := axial (residual ℓ z) hu (-u) (A := 1)
    (by simpa only [u,PiLp.neg_apply,abs_neg,mul_one] using F.span y hy)
  rw [map_neg] at hw'
  change -(‖z‖ * ℓ u - ℓ z * ⟪direction z,u⟫) ≤ _ at hw'
  have hl' : ℓ u ≤ q.r * ℓ z := by
    unfold u
    linarith only [h₂ y hy,mul_nonneg S.radius.le (show 0 ≤ f (point F q.r z) - f y by linarith)]
  have hw'' := (mul_le_mul_of_nonneg_left hl' (norm_nonneg z)).trans
    (mul_le_of_le_one_left (mul_nonneg S.radius.le hℓ.le) hz.unit)
  refine ⟨hy,le_of_mul_le_mul_left ?_ hℓ⟩
  change ℓ z * ⟪direction z,u⟫ ≤ _
  linarith only [hw',hw'',mul_le_mul_of_nonneg_left S.limited hℓ.le]

end LongTails.Proofs.PowerMarginTangent

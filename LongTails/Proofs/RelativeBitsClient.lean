import LongTails.Proofs.RelativeBitsGate
import LongTails.Proofs.RelativeBitsTuning

open InnerProductSpace
open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeBitsClient

open LongTails.Setups.RelativeGradientBits
open RelativeBitsChannels RelativeBitsGeometry RelativeBitsCounting RelativeBitsMask
open RelativeBitsGate RelativeBitsTuning BitBudgetJets BitBudgetHard
open BitBudgetInstance BitBudgetLowerBound

variable {d m N n : ℕ} (p : Params) (X : Block d) (Y : Block m)
  (U : Split p.d d m) (w : Signs X) (v : Signs Y)

noncomputable def localLoss (x : Point p) :=
  obj X (dataOf X w) (left U x) +
    p.ρ * (obj Y (dataOf Y v) (right U x) - gate X w (left U x) * residual Y v (right U x))

noncomputable def jet (x δ : Space d) :=
  hardJ (layout d) X.T (dataOf X w) X.a X.s X.start x δ

noncomputable def localJ (x δ : Point p) :=
  (jet X w (left U x) (left U δ)).add
    (((jet Y v (right U x) (right U δ)).sub
      ((gateJ X w (left U x) (left U δ)).mul
        (residualJ Y v (right U x) (right U δ)))).smul p.ρ)

lemma local_jet : JetFn (localLoss p X Y U w v) (localJ p X Y U w v) where
  diff := by
    have l : Differentiable ℝ (left U) :=
      ((WithLp.fstL 2 ℝ (Space d) (Space m)).comp
        U.toContinuousLinearEquiv.toContinuousLinearMap).differentiable
    have r : Differentiable ℝ (right U) :=
      ((WithLp.sndL 2 ℝ (Space d) (Space m)).comp
        U.toContinuousLinearEquiv.toContinuousLinearMap).differentiable
    exact ((diff X (dataOf X w)).comp l).add ((((diff Y (dataOf Y v)).comp r).sub
      (((gate_jet X w).diff.comp l).mul ((residual_jet Y v).diff.comp r))).const_mul p.ρ)
  valid x δ := by
    have l (t : ℝ) : left U (x + t • δ) = left U x + t • left U δ := by
      unfold left; rw [map_add, map_smul]; rfl
    have r (t : ℝ) : right U (x + t • δ) = right U x + t • right U δ := by
      unfold right; rw [map_add, map_smul]; rfl
    simp only [localJ, l, r]
    exact ((hard_jet _ _ _ _ _ _).valid _ _).add (J2.Valid.smul p.ρ
      (((hard_jet _ _ _ _ _ _).valid _ _).sub
        (((gate_jet X w).valid _ _).mul ((residual_jet Y v).valid _ _))))
  val x δ := by
    unfold localJ jet localLoss obj
    simp only [J2.add, J2.smul, J2.sub, J2.mul, (hard_jet _ _ _ _ _ _).val,
      (gate_jet X w).val, (residual_jet Y v).val]

lemma grad_local (x : Point p) :
    gradient (localLoss p X Y U w v) x =
      pair U (gradient (obj X (dataOf X w)) (left U x) -
        (p.ρ * residual Y v (right U x)) • gradient (gate X w) (left U x))
        (p.ρ • (gradient (obj Y (dataOf Y v)) (right U x) -
          gate X w (left U x) • gradient (residual Y v) (right U x))) := by
  apply ext_inner_right ℝ
  intro δ
  rw [← (local_jet p X Y U w v).d_eq, pair, U.symm.inner_map_eq_flip,
    WithLp.prod_inner_apply]
  simp only [localJ, jet, J2.add, J2.smul, J2.sub, J2.mul, obj,
    (hard_jet _ _ _ _ _ _).d_eq, (gate_jet X w).d_eq, (residual_jet Y v).d_eq,
    (gate_jet X w).val, (residual_jet Y v).val, LinearIsometryEquiv.symm_symm,
    inner_sub_left, real_inner_smul_left]
  unfold left right
  rw [show (U δ).ofLp.1 = (U δ).fst by rfl, show (U δ).ofLp.2 = (U δ).snd by rfl]
  ring

lemma hard_second (h : Sized p X n N) (x δ : Space d) :
    |(jet X w x δ).s| ≤ p.L / 24 * ‖δ‖ ^ 2 := by
  change |X.a * (FJ _ _ _ _ _).s| ≤ _
  rw [abs_mul, abs_of_pos h.ha]
  have he := FJ_s_bound (inst_ok (layout d) X.T w) (coords X.s X.start x) (coords X.s 0 δ)
  rw [nsq_coords] at he
  unfold dataOf
  linarith only [mul_le_mul_of_nonneg_left he h.ha.le,
    mul_le_mul_of_nonneg_right h.smooth (sq_nonneg ‖δ‖)]

lemma product_bound (b M : J2) (a R S ρ : ℝ)
    (ha : 0 ≤ a) (hp : 0 ≤ ρ) (hu : ρ ≤ 1)
    (hb : |b.v| ≤ 1) (hb' : |b.d| ≤ 50 * R) (hb'' : |b.s| ≤ 636 * R ^ 2)
    (hm : |M.v| ≤ 67 * a) (hm' : |M.d| ≤ 10000 * a * S)
    (hm'' : |M.s| ≤ 2 ^ 39 * a * S ^ 2) :
    ρ * |(b.mul M).s| ≤ 2 ^ 40 * a * (ρ * R ^ 2 + S ^ 2) := by
  have ht : |(b.mul M).s| ≤ 2 ^ 40 * a * (R ^ 2 + S ^ 2) := by
    change |b.s * M.v + 2 * (b.d * M.d) + b.v * M.s| ≤ _
    have h1 := abs_mul_le_of hb'' hm
    have h2 := abs_mul_le_of hb' hm'
    have h3 := abs_mul_le_of hb hm''
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h1, abs_le.mp h2, abs_le.mp h3,
      mul_nonneg ha (sq_nonneg (R - S)), mul_nonneg ha (sq_nonneg R), mul_nonneg ha (sq_nonneg S)]
  linarith only [mul_le_mul_of_nonneg_left ht hp,
    mul_le_mul_of_nonneg_right hu (mul_nonneg ha (sq_nonneg S))]

lemma local_smooth (hp : spec.valid p) (h : Fit p X Y U n N) (x y : Point p) :
    ‖gradient (localLoss p X Y U w v) x - gradient (localLoss p X Y U w v) y‖ ≤
      p.L / 2 * ‖x - y‖ := by
  obtain ⟨⟨_, _, hL, _, _⟩, hρ, hu⟩ := hp
  rw [show p.L / 2 = 3 * (p.L / 6) by ring]
  refine (local_jet p X Y U w v).lipschitz (by positivity) (fun z δ => ?_) x y
  let R := X.s⁻¹ * ‖left U δ‖
  let S := Y.s⁻¹ * ‖right U δ‖
  have hx := h.hx.hs
  have hy := h.hy.hs
  let b := gateJ X w (left U z) (left U δ)
  let M := residualJ Y v (right U z) (right U δ)
  obtain ⟨hb, hb', hb''⟩ := gate_bounds X w hx (left U z) (left U δ)
  obtain ⟨hm, hm', hm''⟩ := residual_bounds Y v h.hy.ha hy (right U z) (right U δ)
  rw [← (gate_jet X w).val _ (left U δ)] at hb
  rw [← (residual_jet Y v).val _ (right U δ)] at hm
  have ht := product_bound b M Y.a R S p.ρ h.hy.ha.le
    hρ.le hu hb hb' hb'' hm hm' hm''
  have inv : p.ρ * (X.s⁻¹) ^ 2 ≤ (Y.s⁻¹) ^ 2 := by
    field_simp
    exact h.scale
  have e : ‖δ‖ ^ 2 = ‖left U δ‖ ^ 2 + ‖right U δ‖ ^ 2 := by
    rw [← U.norm_map δ, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hr : p.ρ * R ^ 2 + S ^ 2 ≤ (Y.s⁻¹) ^ 2 * ‖δ‖ ^ 2 := by
    unfold R S
    rw [e, mul_pow, mul_pow]
    linarith only [mul_le_mul_of_nonneg_right inv (sq_nonneg ‖left U δ‖)]
  have hm0 : p.ρ * |(b.mul M).s| ≤ p.L / 12 * ‖δ‖ ^ 2 := by
    linarith only [ht.trans (mul_le_mul_of_nonneg_left hr
      (by have := h.hy.ha; positivity : 0 ≤ 2 ^ 40 * Y.a)),
      mul_le_mul_of_nonneg_right h.hy.smooth (sq_nonneg ‖δ‖)]
  have h1 := hard_second p X w h.hx (left U z) (left U δ)
  have h2 := hard_second p Y v h.hy (right U z) (right U δ)
  have h3 := mul_le_mul_of_nonneg_left h2 hρ.le
  have h4 := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ p.L / 24 * ‖right U δ‖ ^ 2 by positivity)
  change |(jet X w (left U z) (left U δ)).s +
    p.ρ * ((jet Y v (right U z) (right U δ)).s - (b.mul M).s)| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hρ]
  have ht' := mul_le_mul_of_nonneg_left
    (abs_sub (jet Y v (right U z) (right U δ)).s (b.mul M).s) hρ.le
  rw [e] at hm0 ⊢
  linarith only [h1, h3.trans h4, ht', hm0,
    mul_nonneg hL.le (sq_nonneg ‖left U δ‖), mul_nonneg hL.le (sq_nonneg ‖right U δ‖)]

end LongTails.Proofs.RelativeBitsClient

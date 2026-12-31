import LongTails.Algorithms.RandomLogisticBall
import LongTails.Proofs.MeanLogisticExecution
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory Real
open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.RandomLogisticBall
open LongTails.Proofs.MeanLogistic
open scoped RealInnerProductSpace ENNReal

namespace LongTails.Proofs.RandomLogistic

noncomputable section

lemma gamma_half (d : ℕ) (hd : 4 ≤ d) :
    Gamma (d/2+1) ≤ sqrt d / 2 * sqrt π * Gamma (((d-1:ℕ):ℝ)/2+1) := by
  have h1 : (((d-1:ℕ):ℝ)/2+1) = (d+1)/2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h1]
  set x : ℝ := (d+1)/2 with hx
  have xp : 0 < x := by positivity
  have conv := convexOn_log_Gamma.2 (show x ∈ Set.Ioi 0 from xp)
    (show x+1 ∈ Set.Ioi (0:ℝ) by simp only [Set.mem_Ioi]; linarith)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [Function.comp, smul_eq_mul] at conv
  have mid : 1/2*x + 1/2*(x+1) = d/2+1 := by rw [hx]; ring
  have g := Gamma_pos_of_pos xp
  rw [mid, Gamma_add_one xp.ne', log_mul xp.ne' g.ne'] at conv
  have gm : 0 < Gamma (d/2+1) := Gamma_pos_of_pos (by positivity)
  have dd : (4:ℝ) ≤ d := by exact_mod_cast hd
  have key : sqrt x ≤ sqrt d / 2 * sqrt π := by
    rw [show sqrt d / 2 * sqrt π = sqrt (d*π/4) by
      rw [sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4), show (4:ℝ) = 2^2 by norm_num,
        sqrt_sq (by norm_num), sqrt_mul (by positivity)]; ring]
    apply sqrt_le_sqrt
    rw [hx]; nlinarith [pi_gt_three]
  have : log (Gamma (d/2+1)) ≤ log (sqrt x * Gamma x) := by
    rw [log_mul (by positivity) g.ne', log_sqrt xp.le]; linarith
  calc Gamma (d/2+1) ≤ sqrt x * Gamma x := (log_le_log_iff gm (by positivity)).mp this
    _ ≤ _ := mul_le_mul_of_nonneg_right key g.le

lemma unit_slab (k : ℕ) (e : EuclideanSpace ℝ (Fin (k+1))) (he : ‖e‖ = 1) (c w : ℝ) :
    volume (Metric.closedBall (0:EuclideanSpace ℝ (Fin (k+1))) 1 ∩ {y | |⟪y, e⟫ - c| < w}) ≤
      ENNReal.ofReal (2*w) * volume (Metric.closedBall (0:EuclideanSpace ℝ (Fin k)) 1) := by
  let e0 : EuclideanSpace ℝ (Fin (k+1)) := EuclideanSpace.single 0 1
  have n0 : ‖e0‖ = 1 := by simp [e0]
  let σ := Submodule.reflection (ℝ ∙ (e - e0))ᗮ
  have se : σ e = e0 := Submodule.reflection_sub (he.trans n0.symm)
  let S0 : Set (EuclideanSpace ℝ (Fin (k+1))) :=
    Metric.closedBall 0 1 ∩ {z | |z 0 - c| < w}
  have pre : Metric.closedBall (0:EuclideanSpace ℝ (Fin (k+1))) 1 ∩ {y | |⟪y, e⟫ - c| < w} =
      σ ⁻¹' S0 := by
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
      Set.mem_preimage, S0, LinearIsometryEquiv.norm_map]
    rw [← σ.inner_map_map, se]
    simp [e0, EuclideanSpace.inner_single_right]
  have m0 : MeasurableSet S0 :=
    measurableSet_closedBall.inter (measurableSet_lt (by fun_prop) measurable_const)
  rw [pre, σ.measurePreserving.measure_preimage m0.nullMeasurableSet]
  let A : Set (Fin (k+1) → ℝ) := WithLp.toLp 2 ⁻¹' S0
  have eA : volume S0 = volume A :=
    ((PiLp.volume_preserving_toLp (Fin (k+1))).measure_preimage m0.nullMeasurableSet).symm
  rw [eA]
  let B : Set ℝ := Set.Ioo (c-w) (c+w)
  let C : Set (Fin k → ℝ) := WithLp.toLp 2 ⁻¹' Metric.closedBall (0:EuclideanSpace ℝ (Fin k)) 1
  have mC : MeasurableSet C := measurableSet_closedBall.preimage (by fun_prop)
  let F := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have sub : A ⊆ F ⁻¹' (B ×ˢ C) := by
    intro f hf
    simp only [A, S0, Set.mem_preimage, Set.mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right, Set.mem_ofPred_eq] at hf
    obtain ⟨hn, hc⟩ := hf
    refine ⟨?_, ?_⟩
    · change f 0 ∈ Set.Ioo (c-w) (c+w)
      rw [abs_lt] at hc
      constructor <;> linarith
    · simp only [C, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      change ‖WithLp.toLp 2 (Fin.removeNth 0 f)‖ ≤ 1
      refine le_trans ?_ hn
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      rw [Fin.sum_univ_succ]
      simpa [Fin.removeNth] using sq_nonneg (f 0)
  have hB : volume B = ENNReal.ofReal (2*w) := by
    simp only [B, Real.volume_Ioo]; ring_nf
  have hC : volume C = volume (Metric.closedBall (0:EuclideanSpace ℝ (Fin k)) 1) :=
    (PiLp.volume_preserving_toLp (Fin k)).measure_preimage measurableSet_closedBall.nullMeasurableSet
  calc volume A ≤ volume (F ⁻¹' (B ×ˢ C)) := measure_mono sub
    _ = volume (B ×ˢ C) := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).measure_preimage
        (measurableSet_Ioo.prod mC).nullMeasurableSet
    _ = _ := by rw [Measure.volume_eq_prod, Measure.prod_prod, hB, hC]

lemma ball_ratio (k : ℕ) (hk : 3 ≤ k) :
    volume (Metric.closedBall (0:EuclideanSpace ℝ (Fin k)) 1) ≤
      ENNReal.ofReal (sqrt (k+1) / 2) *
        volume (Metric.closedBall (0:EuclideanSpace ℝ (Fin (k+1))) 1) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall, ENNReal.ofReal_one,
    one_pow, one_pow, one_mul, one_mul, Fintype.card_fin, Fintype.card_fin,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have g := gamma_half (k+1) (by omega)
  rw [show ((k+1-1:ℕ):ℝ) = k by simp] at g
  have g0 : 0 < Gamma ((k:ℝ)/2+1) := Gamma_pos_of_pos (by positivity)
  have g1 : 0 < Gamma (((k+1:ℕ):ℝ)/2+1) := Gamma_pos_of_pos (by positivity)
  push_cast at g g1 ⊢
  have key : sqrt π ^ k * Gamma (((k:ℝ)+1)/2+1) ≤
      sqrt ((k:ℝ)+1) / 2 * sqrt π ^ (k+1) * Gamma ((k:ℝ)/2+1) := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ sqrt π ^ k)]
  rw [div_le_iff₀ g0]
  calc sqrt π ^ k = sqrt π ^ k * Gamma (((k:ℝ)+1)/2+1) / Gamma (((k:ℝ)+1)/2+1) := by field_simp
    _ ≤ sqrt ((k:ℝ)+1) / 2 * sqrt π ^ (k+1) * Gamma ((k:ℝ)/2+1) / Gamma (((k:ℝ)+1)/2+1) := by
      gcongr
    _ = _ := by ring

lemma slab_prob (d : ℕ) (hd : 4 ≤ d) (a : EuclideanSpace ℝ (Fin d)) (ha : a ≠ 0) (c w : ℝ)
    (hw : 0 ≤ w) :
    volume (Metric.closedBall (0:EuclideanSpace ℝ (Fin d)) 1 ∩ {y | |⟪y, a⟫ - c| < w}) ≤
      ENNReal.ofReal (w * sqrt d / ‖a‖) *
        volume (Metric.closedBall (0:EuclideanSpace ℝ (Fin d)) 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
  have np : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let e : EuclideanSpace ℝ (Fin (k+1)) := ‖a‖⁻¹ • a
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv, norm_norm]; field_simp
  have eq : {y : EuclideanSpace ℝ (Fin (k+1)) | |⟪y, a⟫ - c| < w} =
      {y | |⟪y, e⟫ - c/‖a‖| < w/‖a‖} := by
    ext y
    simp only [Set.mem_ofPred_eq, e, inner_smul_right]
    rw [lt_div_iff₀ np, ← abs_of_pos np, ← abs_mul, abs_of_pos np]
    congr! 2
    field_simp
  rw [eq]
  calc _ ≤ ENNReal.ofReal (2*(w/‖a‖)) *
        volume (Metric.closedBall (0:EuclideanSpace ℝ (Fin k)) 1) := unit_slab k e he _ _
    _ ≤ ENNReal.ofReal (2*(w/‖a‖)) * (ENNReal.ofReal (sqrt (k+1) / 2) *
        volume (Metric.closedBall (0:EuclideanSpace ℝ (Fin (k+1))) 1)) := by
      gcongr; exact ball_ratio k (by omega)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      push_cast
      field_simp

variable {p : Params}

lemma sep_exact (I : Instance p) : ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, p.γ ≤ ⟪u, I.val i⟫ := by
  have ne : (Finset.univ : Finset (Fin p.n)).Nonempty := ⟨⟨0, p.n.pos⟩, Finset.mem_univ _⟩
  let g (u : Point p) := Finset.univ.inf' ne (fun i => ⟪u, I.val i⟫)
  have gc : Continuous g :=
    Continuous.finset_inf'_apply ne (fun i _ => continuous_id.inner continuous_const)
  let e : Point p := EuclideanSpace.single 0 1
  have en : e ∈ Metric.sphere (0:Point p) 1 := by simp [e]
  obtain ⟨u, hu, hmax⟩ :=
    (isCompact_sphere (0:Point p) 1).exists_isMaxOn ⟨e, en⟩ gc.continuousOn
  have un : ‖u‖ = 1 := by simpa using hu
  have : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨u, un⟩⟩
  have le : margin I.val ≤ g u := by
    apply ciSup_le
    intro v
    apply le_trans _ (isMaxOn_iff.mp hmax v.val (by simpa using v.property))
    exact Finset.le_inf' ne _ (fun i _ => ciInf_le (Finite.bddBelow_range _) i)
  exact ⟨u, un, fun i => I.property.1.symm.le.trans
    (le.trans (Finset.inf'_le _ (Finset.mem_univ i)))⟩

abbrev Counts (p : Params) := Fin p.n → Fin (horizon p + 1)

def shift (x : Rows p) (c : Counts p) : Point p :=
  ∑ i, ((c i).val : ℝ) • x i

def Safe (τ : ℝ) (x : Rows p) (w : Point p) : Prop :=
  ∀ (i : Fin p.n) (c : Counts p), 2*τ*p.R^2 ≤ |⟪w + shift x c, x i⟫|

lemma ball_bound (I : Instance p) (hp : spec.valid p) {δ : ℝ} (dp : 0 < δ) :
    (ball p : Measure (Point p)) {y | ¬ Safe (width p δ) I.val (p.R • y)} ≤
      ENNReal.ofReal (δ/2) := by
  obtain ⟨⟨_, _, _, _, gp, gr⟩, d4⟩ := hp
  have rp := gp.trans_le gr
  obtain ⟨u, hu, hs⟩ := sep_exact I
  have na (i) : p.γ ≤ ‖I.val i‖ :=
    (hs i).trans ((real_inner_le_norm _ _).trans (by rw [hu, one_mul]))
  set τ := width p δ with hτ
  have sd : 0 < Real.sqrt (p.d:ℕ) := Real.sqrt_pos.mpr (by exact_mod_cast p.d.pos)
  have τp : 0 < τ := by rw [hτ, width]; positivity
  let D (z : Fin p.n × Counts p) : Set (Point p) :=
    {y | |⟪y, I.val z.1⟫ - (-⟪shift I.val z.2, I.val z.1⟫/p.R)| < 2*τ*p.R}
  have sub : {y : Point p | ¬ Safe τ I.val (p.R • y)} ⊆ ⋃ z, D z := by
    intro y hy
    simp only [Set.mem_ofPred_eq, Safe, not_forall, not_le] at hy
    obtain ⟨i, c, h⟩ := hy
    refine Set.mem_iUnion.mpr ⟨(i,c), ?_⟩
    simp only [D, Set.mem_ofPred_eq]
    rw [inner_add_left, real_inner_smul_left] at h
    rw [neg_div, sub_neg_eq_add, show ⟪y, I.val i⟫ + ⟪shift I.val c, I.val i⟫/p.R =
      (p.R*⟪y, I.val i⟫ + ⟪shift I.val c, I.val i⟫)/p.R by field_simp, abs_div,
      abs_of_pos rp, div_lt_iff₀ rp]
    linarith
  have v0 := (Metric.measure_closedBall_pos volume (0:Point p) one_pos).ne'
  have vt := (measure_closedBall_lt_top (μ := (volume : Measure (Point p)))
    (x := 0) (r := 1)).ne
  have each (z : Fin p.n × Counts p) : (ball p : Measure (Point p)) (D z) ≤
      ENNReal.ofReal (2*τ*p.R*Real.sqrt (p.d:ℕ)/p.γ) := by
    have an : I.val z.1 ≠ 0 := fun h => by
      have := na z.1; rw [h, norm_zero] at this; linarith
    have hb := slab_prob p.d d4 (I.val z.1) an (-⟪shift I.val z.2, I.val z.1⟫/p.R)
      (2*τ*p.R) (by positivity)
    change ProbabilityTheory.cond volume _ (D z) ≤ _
    rw [ProbabilityTheory.cond_apply measurableSet_closedBall]
    calc _ ≤ (volume (Metric.closedBall (0:Point p) 1))⁻¹ *
          (ENNReal.ofReal (2*τ*p.R*Real.sqrt (p.d:ℕ)/‖I.val z.1‖) *
            volume (Metric.closedBall (0:Point p) 1)) := by gcongr
      _ = ENNReal.ofReal (2*τ*p.R*Real.sqrt (p.d:ℕ)/‖I.val z.1‖) := by
        rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel v0 vt, mul_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) gp (na z.1))
  refine (measure_mono sub).trans ((measure_iUnion_le D).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun z _ => each z).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal (le_of_eq _)
  simp only [Counts, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [hτ, width]
  push_cast
  field_simp
  norm_num

end

end LongTails.Proofs.RandomLogistic

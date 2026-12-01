import LongTails.Setups.FlatPreferenceConvexHard
import LongTails.Proofs.PreferenceLinkSecants
import LongTails.Proofs.PreferenceSignMoments
import LongTails.Proofs.HeavyTailedProbeGeometry
import LongTails.Proofs.DuelingSignOracle

open MeasureTheory
open scoped RealInnerProductSpace unitInterval
open LongTails.Setups.FlatPreferenceConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Algorithms.HeavyTailedEnergyProbe (initialVector)
open LongTails.Proofs.HeavyTailedProbeGeometry (initialVector_norm)
open LongTails.Proofs.DuelingTestingExecution

namespace LongTails.Proofs.PreferenceLinearFamily

open LongTails.Setups
abbrev Signs (d : ℕ) := Fin d → Bool

noncomputable def loss (p : Params) (θ : Signs p.d) (x : Point p.d) : ℝ :=
  (2*p.ε) * ⟪x, initialVector θ⟫

lemma loss_continuous (p : Params) (θ : Signs p.d) : Continuous (loss p θ) := by
  unfold loss
  fun_prop

lemma loss_convex (p : Params) (θ : Signs p.d) : ConvexOn ℝ (Ball p.d) (loss p θ) := by
  refine ⟨convex_closedBall _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [loss, inner_add_left, real_inner_smul_left, smul_eq_mul]
  exact le_of_eq (by ring)

lemma loss_lipschitz {p : Params} (hε : 0 < p.ε) (hG : 2*p.ε ≤ p.G) (θ : Signs p.d) :
    LipschitzOnWith p.G (loss p θ) (Ball p.d) := by
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro x hx y hy
  have h := abs_real_inner_le_norm (x-y) (initialVector θ)
  rw [initialVector_norm (NeZero.pos _) θ, mul_one] at h
  rw [loss, loss, ← mul_sub, ← inner_sub_left, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show 0 ≤ 2*p.ε by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))

noncomputable def minimizer (p : Params) (θ : Signs p.d) : Ball p.d :=
  ⟨-initialVector θ, by simp [LongTails.Setups.StronglyConvexDueling.Ball, Metric.mem_closedBall,
    initialVector_norm (NeZero.pos p.d)]⟩

lemma minimum_value (p : Params) (θ : Signs p.d) : loss p θ (minimizer p θ).val = -(2*p.ε) := by
  simp [loss, minimizer, inner_neg_left, initialVector_norm (NeZero.pos p.d)]

lemma change_bound {p : Params} (hε : 0 < p.ε) (θ : Signs p.d) (x y : Ball p.d) :
    |loss p θ x - loss p θ y| ≤ 4*p.ε := by
  have hx : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
  have hy : ‖y.val‖ ≤ 1 := mem_closedBall_zero_iff.mp y.property
  have h := abs_real_inner_le_norm (x.val-y.val) (initialVector θ)
  rw [initialVector_norm (NeZero.pos _) θ, mul_one] at h
  rw [loss, loss, ← mul_sub, ← inner_sub_left, abs_mul, abs_of_nonneg (show 0 ≤ 2*p.ε by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left
    (h.trans ((norm_sub_le _ _).trans (add_le_add hx hy))) (show 0 ≤ 2*p.ε by positivity)]

noncomputable def link (p : Params) (t : ℝ) : ℝ := max (-1) (min 1 (p.c * signedPower p.k t))

lemma link_bound (p : Params) (t : ℝ) : |link p t| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma abs_power (k : ℕ) (t : ℝ) : |signedPower k t| = |t| ^ (k+1) := by
  simp [signedPower, abs_mul, pow_succ, mul_comm]

lemma link_exact {p : Params} {t : ℝ} (h : |p.c * signedPower p.k t| ≤ 1) :
    link p t = p.c * signedPower p.k t := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  simp [link, min_eq_right hu, max_eq_right hl]

lemma transfer {p : Params} (hp : spec.valid p) : Transfer p (link p) := by
  obtain ⟨_, _, hc, hC, hr, hwin, _, _⟩ := hp
  have he (t : ℝ) (ht : |t| ≤ p.r) : link p t = p.c * signedPower p.k t := by
    apply link_exact
    rw [abs_mul, abs_of_nonneg hc.le, abs_power]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) hc.le).trans hwin
  constructor
  · simp [link, signedPower]
  · exact link_bound p
  · intro s hs t ht
    rw [he _ (abs_le.mpr hs), he _ (abs_le.mpr ⟨hs.1.trans ht.1, ht.2⟩), ← mul_sub]
    have h0 := (PreferenceLinkSecants.signed_secant p.k ht.1).1
    have hpos : 0 ≤ (t-s) * (max |s| |t|)^p.k / 2 := by
      have := sub_nonneg.mpr ht.1
      positivity
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right hC (hpos.trans h0)⟩

noncomputable def signal (p : Params) (θ : Signs p.d) (z : Ball p.d × Ball p.d) : ℝ :=
  link p (loss p θ z.1 - loss p θ z.2)

lemma signal_bound {p : Params} (hp : FlatPreferenceConvexHard.spec.valid p) (θ : Signs p.d) (z : Ball p.d × Ball p.d) :
    |p.c * signedPower p.k (loss p θ z.1 - loss p θ z.2)| ≤ 1/2 := by
  obtain ⟨⟨_, _, hc, _, _, _, hε, _⟩, _, hnoise, _⟩ := hp
  rw [abs_mul, abs_of_nonneg hc.le, abs_power]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (change_bound hε θ _ _) _) hc.le).trans hnoise

lemma signal_eq {p : Params} (hp : FlatPreferenceConvexHard.spec.valid p) (θ : Signs p.d) (z : Ball p.d × Ball p.d) :
    signal p θ z = p.c * signedPower p.k (loss p θ z.1 - loss p θ z.2) :=
  link_exact ((signal_bound hp θ z).trans (by norm_num))

noncomputable def chance (p : Params) (θ : Signs p.d) (z : Ball p.d × Ball p.d) : I :=
  ⟨(1+signal p θ z)/2, by
    obtain ⟨hl, hu⟩ := abs_le.mp (link_bound p (loss p θ z.1 - loss p θ z.2))
    change _ ≤ (1+link p _)/2 ∧ (1+link p _)/2 ≤ _
    constructor <;> linarith⟩

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma chance_measurable (p : Params) (θ : Signs p.d) : Measurable (chance p θ) := by
  apply Measurable.subtype_mk
  have hf := loss_continuous p θ
  unfold signal link signedPower
  fun_prop

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma admissible {p : Params} (hp : FlatPreferenceConvexHard.spec.valid p) (θ : Signs p.d) :
    FlatPreferenceConvexHard.spec.admissible p (loss p θ) (oracle (chance p θ)) := by
  have hε := hp.1.2.2.2.2.2.2.1
  refine ⟨loss_convex p θ, loss_lipschitz hε hp.2.1 θ, link p, transfer hp.1, I, inferInstance,
    ⟨volume, inferInstance⟩, uniforms, (fun z u => bit (chance p θ z) u),
    OracleTemplate.StochasticGeneralized.infinitePi_iid volume, ?_, ?_, rfl⟩
  · change Measurable (fun v : (Ball p.d × Ball p.d) × I => bit (chance p θ v.1) v.2)
    unfold bit
    apply measurable_to_bool
    simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact measurableSet_le measurable_snd ((chance_measurable p θ).comp measurable_fst)
  · intro z
    change (∫ u : I, if bit (chance p θ z) u then (1:ℝ) else -1) = _
    rw [integral_bit]
    unfold DuelingBinaryTesting.mix chance signal
    ring

def opposite {d : ℕ} : Signs d ≃ Signs d where
  toFun θ i := !(θ i)
  invFun θ i := !(θ i)
  left_inv θ := by funext i; exact Bool.not_not _
  right_inv θ := by funext i; exact Bool.not_not _

lemma opposite_vector {d : ℕ} (θ : Signs d) : initialVector (opposite θ) = -(initialVector θ) := by
  unfold initialVector
  rw [← smul_neg]
  congr 1
  ext i
  change OracleTemplate.MatrixGeneralizedZO.sgnR (!(θ i)) = -(OracleTemplate.MatrixGeneralizedZO.sgnR (θ i))
  cases θ i <;> simp [OracleTemplate.MatrixGeneralizedZO.sgnR]

noncomputable def fails (p : Params) (θ : Signs p.d) (x : Ball p.d) : Bool :=
  decide (p.ε < loss p θ x + 2*p.ε)

lemma fair_failures {p : Params} (hε : 0 < p.ε) (x : Ball p.d) :
    (2:ℝ)^p.d / 2 ≤ ∑ θ, if fails p θ x then (1:ℝ) else 0 := by
  classical
  let F := fun θ : Signs p.d => if fails p θ x then (1:ℝ) else 0
  have h θ : (1:ℝ) ≤ F θ + F (opposite θ) := by
    have hneg : loss p (opposite θ) x = -loss p θ x := by simp [loss, opposite_vector]
    by_cases h0 : p.ε < loss p θ x + 2*p.ε
    · simp [F, fails, h0]
      split <;> norm_num
    · have hh : p.ε < loss p (opposite θ) x + 2*p.ε := by linarith
      simp [F, fails, h0, hh]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun θ _ => h θ)
  rw [Finset.sum_add_distrib, opposite.sum_comp F] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hs
  change (2:ℝ)^p.d / 2 ≤ ∑ θ, F θ
  linarith

lemma energy {p : Params} (hp : FlatPreferenceConvexHard.spec.valid p) (z : Ball p.d × Ball p.d) :
    ∑ θ, (signal p θ z)^2 ≤
      (2:ℝ)^p.d * (p.c^2 * (96*(p.k+1 : ℝ)*p.ε^2/p.d)^(p.k+1)) := by
  let v := z.1.val - z.2.val
  let q := p.k + 1
  let a : Fin p.d → ℝ := fun i => v i
  have h1 : ‖z.1.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.1.property
  have h2 : ‖z.2.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2.property
  have hn : ‖v‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have ha : ∑ i, a i ^ 2 ≤ 4 := by
    have he := OracleTemplate.MatrixGeneralizedZO.norm_sq_eq_sum v
    simp only [← sq] at he
    change ∑ i, v i ^ 2 ≤ 4
    rw [← he]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (by positivity : 0 ≤ 2+‖v‖)]
  let scale := (2*p.ε) * (Real.sqrt (p.d:ℝ))⁻¹
  have hid (θ : Signs p.d) : signal p θ z ^ 2 =
      (p.c^2 * scale^(2*q)) * (RademacherDirections.lin a θ)^(2*q) := by
    have hl : loss p θ z.1 - loss p θ z.2 = scale * RademacherDirections.lin a θ := by
      rw [loss, loss, ← mul_sub, ← inner_sub_left, initialVector, real_inner_smul_right,
        OracleTemplate.MatrixGeneralizedZO.inner_vec]
      change 2*p.ε * (_ * RademacherDirections.lin a θ) = _
      dsimp [scale]
      ring
    rw [signal_eq hp, mul_pow, ← sq_abs (signedPower _ _), abs_power, hl, ← pow_mul]
    rw [Nat.mul_comm (p.k+1) 2, pow_mul, sq_abs, ← pow_mul, mul_pow]
    dsimp [q]
    ring
  have hh := PreferenceSignMoments.ball_pair_moment a ha q (Nat.succ_pos _)
  simp_rw [hid]
  rw [← Finset.mul_sum]
  have hscale : scale^2 = 4*p.ε^2/p.d := by
    dsimp [scale]
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  apply (mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg _) (by rw [pow_mul]; positivity))).trans_eq
  rw [pow_mul, hscale]
  calc
    _ = (2:ℝ)^p.d * (p.c^2 * (((4*p.ε^2/p.d) * (24*(q:ℝ)))^q)) := by
      rw [mul_pow (4*p.ε^2/p.d) (24*(q:ℝ)) q]
      ring
    _ = _ := by
      congr 3
      dsimp [q]
      push_cast
      ring

end LongTails.Proofs.PreferenceLinearFamily

import LongTails.Proofs.SparseEnvelopeEnergy
import LongTails.Proofs.SharpDistanceGeometry
import LongTails.Algorithms.SparseEnvelope
import LongTails.Proofs.RecursiveEnvelopeExecution

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SparseEnvelope

open OracleTemplate RecursiveEnvelopeGeometry RecursiveEnvelopeExecution SharpDistanceGeometry
open LongTails.Algorithms.SparseEnvelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Tuning (q t : ℝ) (B : ℕ) : Prop where
  ratio : 1 ≤ q
  pos : 0 < t
  small : t ≤ 1 / 2
  stable : q * t ^ 2 ≤ 1 / 256
  warm : 2 * (q + 2) * (1 - t / 4) ^ B ≤ t / 32

def Accurate (t : ℝ) (i : ℕ) (v h : E) : Prop :=
  ‖h - v‖ ^ 2 ≤ t / 32 * ‖h‖ ^ 2 + t / 32 * (1 - t / 4) ^ i * ‖v‖ ^ 2

lemma accurate_scale {t : ℝ} {i : ℕ} {v h : E} (ha : Accurate t i v h) (s : ℝ) :
    Accurate t i (s • v) (s • h) := by
  unfold Accurate at *
  rw [← smul_sub, norm_smul, norm_smul, norm_smul]
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg ‖s‖)]

lemma mix_radius {a t : ℝ} (ha : a ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) (c x z : E) :
    radius a c ((1 - t) • x + t • z) ≤
      (1 - t) * radius a c x + t * radius a c z := by
  have h : c - ((1 - t) • x + t • z) = (1 - t) • (c - x) + t • (c - z) := by module
  unfold radius
  rw [h, SharpEnvelope.weighted_norm_identity, SharpEnvelope.weighted_norm_identity,
    show c - x - (c - z) = z - x by abel, norm_sub_rev z x]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) ht)
    (mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg ‖x - z‖))]

lemma normalize_model {q μ : ℝ} {f : E → ℝ} {g : E → E}
    (h : Model (q * μ) f g) (hμ : 0 < μ) (p : E) :
    Model q (fun x => μ⁻¹ * shifted f g p x) (fun x => μ⁻¹ • (g x - g p)) := by
  have hm := shifted_model h p
  refine ⟨pos_of_mul_pos_left h.pos hμ.le, ?_, ?_⟩
  · intro x y
    rw [real_inner_smul_left, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hm.lower x y) (by positivity)
  · intro x y
    rw [real_inner_smul_left]
    have hh := mul_le_mul_of_nonneg_left (hm.upper x y) (inv_pos.mpr hμ).le
    refine hh.trans_eq ?_
    field_simp

noncomputable def potential (t : ℝ) (F : E → ℝ) (p c : E) (s : E × E) : ℝ :=
  energy t (t / 32) (F s.1) (c - p) (s.1 - p) (s.2 - p)

lemma potential_step {q t μ : ℝ} {B : ℕ} {F : E → ℝ} {G g : E → E}
    (ht : Tuning q t B) (hm : Model q F G) {p c : E} (hzero : F p = 0)
    (hG : ∀ y, c - p + G y = μ⁻¹ • g y)
    (s : E × E) {i : ℕ} {h : E} (herr : Accurate t i (g (query t s)) h) :
    potential t F p c (update t μ c s h) ≤ (1 - t) * potential t F p c s +
      2 * t * (t / 32 * (1 - t / 4) ^ i) * ‖c - p‖ ^ 2 := by
  let y := query t s
  let e := μ⁻¹ • h - μ⁻¹ • g y
  let s' := update t μ c s h
  have ht0 := ht.pos
  have ht1 := ht.small
  have hy : (1 + t) • (y - p) = (s.1 - p) + t • (s.2 - p) := by
    dsimp [y, query]
    rw [smul_sub, smul_inv_smul₀ (by positivity : (1 : ℝ) + t ≠ 0)]
    module
  have hid : s.2 - c + μ⁻¹ • h = s.2 - p + e + G y := by
    dsimp [e]
    rw [← hG]
    abel
  have hz : s'.2 - p = s.2 - p - t • (s.2 - p + e + G y) := by
    change s.2 - t • (s.2 - c + μ⁻¹ • h) - p = _
    rw [hid]
    abel
  have hx : s'.1 - p = (1 - t) • (s.1 - p) + t • (s'.2 - p) := by
    change (1 - t) • s.1 + t • s'.2 - p = _
    module
  have h0 := hm.lower y p
  rw [hzero, ← neg_sub y p, inner_neg_right] at h0
  apply energy_step (G := G y) (H := F y) ht0 ht1 (by positivity) le_rfl
    (by have : 0 ≤ 1 - t / 4 := by linarith
        positivity) (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by linarith) (by linarith))) ht.stable hy hz hx (by linarith)
  · rw [sub_sub_sub_cancel_right]
    exact hm.lower y s.1
  · rw [sub_sub_sub_cancel_right]
    exact hm.upper y s'.1
  · rw [hG, show μ⁻¹ • g y + e = μ⁻¹ • h by dsimp [e]; abel]
    exact accurate_scale herr μ⁻¹


lemma potential_bound {q t μ : ℝ} {B : ℕ} {F : E → ℝ} {G g : E → E}
    (ht : Tuning q t B) (hm : Model q F G) {p c : E} (hzero : F p = 0)
    (hg0 : G p = 0) (hG : ∀ y, c - p + G y = μ⁻¹ • g y)
    {C : ℕ → ℕ} (child : (i : ℕ) → E → QueryPlan E E E (C i))
    (reply : ℕ → E → E)
    (hc : ∀ i y k, Accurate t i (g y) (evalAt reply (child i y) k)) (k n : ℕ) :
    let s := evalAt reply (prefixPlan child t μ c n) k
    let A := (q + 2) * (1 - t / 4) ^ n * ‖c - p‖ ^ 2
    potential t F p c s ≤ A ∧ radius (t / 32) (c - p) (s.1 - p) ≤ 2 * A := by
  have hq := ht.ratio
  have ht0 := ht.pos
  have ht1 := ht.small
  have hpos : 0 ≤ 1 - t := by linarith
  have hr : 0 ≤ 1 - t / 4 := by linarith
  induction n with
  | zero =>
    have h := hm.upper p c
    rw [hg0, hzero, inner_zero_left] at h
    simp only [prefixPlan, evalAt, potential, energy, radius, sub_self, norm_zero,
      pow_zero, mul_one]
    constructor <;> nlinarith [sq_nonneg ‖c - p‖, mul_nonneg hm.pos.le (sq_nonneg ‖c - p‖)]
  | succ n ih =>
    let s := evalAt reply (prefixPlan child t μ c n) k
    let h := evalAt reply (child n (query t s)) (k + prefixCost C n)
    let s' := update t μ c s h
    let A := (q + 2) * (1 - t / 4) ^ n * ‖c - p‖ ^ 2
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hs : potential t F p c s' ≤ (1 - t / 4) * A := by
      have he := potential_step ht hm hzero hG s (hc n (query t s) (k + prefixCost C n))
      refine he.trans ?_
      have hi := mul_le_mul_of_nonneg_left ih.1 hpos
      have hlo : t / 16 ≤ 3 / 4 * (q + 2) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hlo
        (show 0 ≤ t * (1 - t / 4) ^ n * ‖c - p‖ ^ 2 by positivity)
      dsimp only [A, s]
      linarith only [hi, hmul]
    have hz : radius (t / 32) (c - p) (s'.2 - p) ≤ (1 - t / 4) * A := by
      have hmin := hm.lower p s'.1
      rw [hg0, hzero, inner_zero_left] at hmin
      unfold potential energy at hs
      linarith only [hmin, hs, mul_nonneg ht0.le (sq_nonneg ‖s'.1 - p - (s'.2 - p)‖)]
    have hxp : s'.1 - p = (1 - t) • (s.1 - p) + t • (s'.2 - p) := by
      change (1 - t) • s.1 + t • s'.2 - p = _
      module
    have heval : evalAt reply (prefixPlan child t μ c (n + 1)) k = s' := by
      rw [prefixPlan]
      erw [evalAt_bind, evalAt_map]
    simp only [heval, pow_succ (1 - t / 4) n]
    rw [show (q + 2) * ((1 - t / 4) ^ n * (1 - t / 4)) * ‖c - p‖ ^ 2 =
      (1 - t / 4) * A by dsimp [A]; ring]
    refine ⟨hs, ?_⟩
    rw [hxp]
    apply (mix_radius (by linarith) ht0.le (by linarith) _ _ _).trans
    have hi : radius (t / 32) (c - p) (s.1 - p) ≤ 2 * A := ih.2
    linarith only [mul_le_mul_of_nonneg_left hi hpos, mul_le_mul_of_nonneg_left hz ht0.le,
      mul_nonneg ht0.le hA, mul_nonneg (sq_nonneg t) hA]

end LongTails.Proofs.SparseEnvelope

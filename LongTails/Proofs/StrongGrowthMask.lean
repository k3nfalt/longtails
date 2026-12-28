import LongTails.Proofs.StrongGrowthGrid
import LongTails.Proofs.StationarityPulseOracle
import LongTails.Proofs.PairedOracleExecution
import LongTails.Setups.StrongGrowthConfidence

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.StrongGrowthMask

open StrongGrowthGrid StationarityPulse AbcHardOracle AbcLowerMeasure
open LongTails.Setups.StrongGrowthConfidence

def gate (B : ℝ) := (1 + min B 1) / (1 + B)

lemma gate_bounds {B : ℝ} (hB : 0 < B) : 0 < gate B ∧ gate B ≤ 1 := by
  unfold gate
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [min_le_left B 1])⟩

lemma gate_rate {B : ℝ} (hB : 0 < B) : gate B * rate (min B 1) ≤ 2 * rate B := by
  rcases le_total B 1 with h|h
  · rw [min_eq_left h]
    exact (mul_le_of_le_one_left (by linarith [rate_lower hB h]) (gate_bounds hB).2).trans
      (by linarith [rate_lower hB h])
  · rw [min_eq_right h]
    have h₁ : rate 1 ≤ 1 := by
      unfold rate
      norm_num; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h₂ := Real.log_le_sub_one_of_pos (show 0 < (1 + 1 / B)⁻¹ by positivity)
    rw [Real.log_inv, show (1 + 1 / B)⁻¹ = B / (1 + B) by field_simp; ring] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₁ (gate_bounds hB).1.le
    rw [mul_one, gate, min_eq_right h] at h₃
    unfold rate at h₃ ⊢
    have he : (1 + 1 : ℝ) / (1 + B) = 2 * (1 - B / (1 + B)) := by field_simp; ring
    rw [gate, min_eq_right h]; linarith

def scalar (B a s : ℝ) (w : ℝ × ℝ) :=
  coin (gate B) w.1 * (a - s * coin (chance (min B 1) (a - s)) w.2)

lemma raw_coin {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    Integrable (fun w => coin p w ^ 2) unif ∧ (∫ w, coin p w ^ 2 ∂unif) = 1 / p := by
  have he : (fun w => coin p w ^ 2) = fun w => (1 / p) * coin p w := by
    funext w
    unfold coin
    split <;> ring
  rw [he, integral_const_mul, coin_integral p hp hp', mul_one]
  exact ⟨(coin_integrable p).const_mul _, rfl⟩

lemma centered {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hi : Integrable X P) (hv : Integrable (fun w => X w ^ 2) P) (a : ℝ) :
    Integrable (fun w => (X w - a) ^ 2) P ∧
    (∫ w, (X w - a) ^ 2 ∂P) = (∫ w, X w ^ 2 ∂P) - 2 * a * (∫ w, X w ∂P) + a ^ 2 := by
  have he : (fun w => (X w - a) ^ 2) = fun w => X w ^ 2 - 2 * a * X w + a ^ 2 :=
    funext fun w => by ring
  rw [he, integral_add (hv.sub' (hi.const_mul (2 * a))) (integrable_const _),
    integral_sub hv (hi.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul]
  exact ⟨(hv.sub (hi.const_mul _)).add (integrable_const _), rfl⟩

lemma scalar_moments {B : ℝ} (hB : 0 < B) (a s : ℝ) (hs : s ^ 2 ≤ 1) :
    Integrable (scalar B a s) (unif.prod unif) ∧
    (∫ w, scalar B a s w ∂unif.prod unif) = a - s ∧
    Integrable (fun w => (scalar B a s w - (a - s)) ^ 2) (unif.prod unif) ∧
    (∫ w, (scalar B a s w - (a - s)) ^ 2 ∂unif.prod unif) ≤ B * (a - s) ^ 2 := by
  let b := min B 1
  let p := chance b (a - s)
  let t := gate B
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨hp, hp'⟩ : 0 < p ∧ p ≤ 1 := chance_bounds hb (a - s)
  obtain ⟨ht, ht'⟩ := gate_bounds hB
  let Y (w : ℝ) := a - s * coin p w
  have hi : Integrable Y unif := (integrable_const a).sub ((coin_integrable p).const_mul s)
  have hy : (∫ w, Y w ∂unif) = a - s := by
    unfold Y
    rw [integral_sub (integrable_const _) ((coin_integrable p).const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, coin_integral p hp hp', mul_one]
  have hv : Integrable (fun w => Y w ^ 2) unif ∧
      (∫ w, Y w ^ 2 ∂unif) = s ^ 2 * (1 / p) - 2 * a * s + a ^ 2 := by
    have h := centered ((coin_integrable p).const_mul s)
      (by simp only [mul_pow]; exact (raw_coin hp hp').1.const_mul _) a
    simp only [integral_const_mul, mul_pow, (raw_coin hp hp').2, coin_integral p hp hp', mul_one] at h
    simpa only [Y, sub_sq_comm a] using h
  have hi' : Integrable (scalar B a s) (unif.prod unif) := (coin_integrable t).mul_prod hi
  have he : (∫ w, scalar B a s w ∂unif.prod unif) = a - s := by
    rw [show scalar B a s = fun w => coin t w.1 * Y w.2 from rfl,
      integral_prod_mul (coin t) Y, coin_integral t ht ht', hy, one_mul]
  have hv' : Integrable (fun w => scalar B a s w ^ 2) (unif.prod unif) := by
    simp only [scalar, mul_pow]
    exact (raw_coin ht ht').1.mul_prod hv.1
  obtain ⟨hi'', hh⟩ := centered hi' hv' (a - s)
  refine ⟨hi', he, hi'', ?_⟩
  have hsq : (fun w => scalar B a s w ^ 2) = fun w => coin t w.1 ^ 2 * Y w.2 ^ 2 :=
    funext fun _ => mul_pow _ _ _
  rw [hh, he, hsq, integral_prod_mul (fun w => coin t w ^ 2) (fun w => Y w ^ 2),
    (raw_coin ht ht').2, hv.2]
  rw [show 1 / p = 1 + b * (a - s) ^ 2 by simp [p, chance],
    show 1 / t = (1 + B) / (1 + b) by simp [t, gate, b]]
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ b * (1 + B) * (a - s) ^ 2 by positivity)]


abbrev Streams := ℕ → ℝ

def pair (w : Streams × Streams) (k : ℕ) := (w.1 k, w.2 k)

lemma pair_preserving : MeasurePreserving pair (stream.prod stream)
    (Measure.infinitePi fun _ : ℕ => unif.prod unif) :=
  (PairedOracleExecution.product_iid stream_iid stream_iid).stream_law

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M K : ℕ}

def coord (P : ℝ) (e x : E) := ⟪e, x⟫ / P

def shiftedLoss (P H : ℝ) (e : E) (i : Fin (M * K)) (x : E) :=
  P * H * primitive M (coord P e x - offset M K i)

def vector (P H : ℝ) (e : E) (i : Fin (M * K)) (x : E) :=
  (H * gap M K (coord P e x) i) • e

def oracleValue (P H B : ℝ) (e : E) (i : Fin (M * K)) (x : E) (w : ℝ × ℝ) :=
  (H * scalar B (mass M) (height M K (coord P e x) i) w) • e

def instrument (g : E → ℝ × ℝ → E) : Oracle E E where
  Seed := fun _ => ℝ × ℝ
  law := ⟨Measure.infinitePi fun _ : ℕ => unif.prod unif, inferInstanceAs
    (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => unif.prod unif))⟩
  answer := fun _ z w => g z.2 w
end LongTails.Proofs.StrongGrowthMask

import LongTails.Proofs.CorruptedSharpTraining

open OracleTemplate OracleTemplate.ComponentEnvelope
open LongTails.Setups.CorruptedSharpConvex LongTails.Algorithms.CorruptedSharpRestart
open LongTails.Proofs.CorruptedSharpTranscript LongTails.Proofs.CorruptedSharpTraining
open scoped RealInnerProductSpace

namespace LongTails.Proofs.CorruptedSharpChord

variable {d : ℕ} {f : Space d → ℝ} {G r : ℝ} {c y : Space d}

lemma node_succ (c y : Space d) (n i : ℕ) :
    node c y n (i+1) = node c y n i + (n : ℝ)⁻¹ • (y-c) := by
  unfold node
  rw [add_assoc, ← add_smul]
  push_cast
  congr 2
  ring

lemma slope_bounds (hG : 0 ≤ G) (hl : ∀ x y, |f x-f y| ≤ G*‖x-y‖)
    (x v w : Space d) (hw : ‖w‖ ≤ r) :
    let slope := ⟪clip G v,w⟫
    let penalty := 2*G*r*(charge f x v : ℝ)
    slope ≤ f (x+w)-f x + penalty ∧ f x - f (x-w) ≤ slope + penalty := by
  classical
  dsimp only
  by_cases hs : Supports f x v
  · have h₁ := hs (x+w)
    have h₂ := hs (x-w)
    rw [show x-w-x = -w by abel, inner_neg_right] at h₂
    simp only [add_sub_cancel_left] at h₁
    simp only [charge, hs, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero,
      clip_eq_self (support_norm_le hG hl hs)]
    constructor <;> linarith
  · have hn := (abs_real_inner_le_norm (clip G v) w).trans
        (mul_le_mul (norm_clip_le hG v) hw (norm_nonneg _) hG)
    have h₁ := hl (x+w) x
    have h₂ := hl x (x-w)
    rw [add_sub_cancel_left] at h₁
    rw [show x-(x-w) = w by abel] at h₂
    have hgw := mul_le_mul_of_nonneg_left hw hG
    simp only [charge, hs, ↓reduceIte, Nat.cast_one, mul_one]
    obtain ⟨ha, hb⟩ := abs_le.mp hn
    constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

lemma partial_chord (hG : 0 ≤ G) (hl : ∀ x y, |f x-f y| ≤ G*‖x-y‖)
    (hy : ‖y-c‖ ≤ r) (n i : ℕ) (hn : 0 < n) {calls e t}
    (hp : Path f (chord G c y n i) calls e t) :
    let w := (n : ℝ)⁻¹ • (y-c)
    calls = i ∧ t ≤ f (node c y n i)-f c + 2*G*(r/n)*e ∧
      f (node c y n i-w)-f (c-w) ≤ t + 2*G*(r/n)*e := by
  let w := (n : ℝ)⁻¹ • (y-c)
  have hw : ‖w‖ ≤ r/n := by
    rw [show ‖w‖ = (n : ℝ)⁻¹*‖y-c‖ by simp [w, norm_smul]]
    rw [div_eq_inv_mul]
    gcongr
  induction i generalizing calls e t with
  | zero => cases hp; simp [node]
  | succ i ih =>
    cases hp with
    | ask v tail =>
      obtain ⟨u, ht, rfl⟩ := map_path tail
      obtain ⟨hk, hu, hv⟩ := ih ht
      let x := node c y n i
      have hs := slope_bounds hG hl x v w hw
      change _ ∧ _ at hs
      have heq : ⟪clip G v,w⟫ = ⟪clip G v,y-c⟫ / n := by
        rw [real_inner_smul_right, div_eq_inv_mul]
      change ⟪clip G v,w⟫ ≤ f (x+w)-f x + _ ∧ _ ≤ ⟪clip G v,w⟫ + _ at hs
      rw [heq] at hs
      rw [node_succ]
      change _ ∧ _ ≤ f (x+w)-f c + _ ∧ f (x+w-w)-f (c-w) ≤ _
      rw [add_sub_cancel_right]
      push_cast
      change u ≤ f x-f c + _ at hu
      change f (x-w)-f (c-w) ≤ u + _ at hv
      refine ⟨by omega, ?_, ?_⟩ <;> dsimp only [x] at * <;> linarith only [hu, hv, hs.1, hs.2]

lemma chord_accuracy (hG : 0 ≤ G) (hl : ∀ x y, |f x-f y| ≤ G*‖x-y‖)
    (hy : ‖y-c‖ ≤ r) (n : ℕ) (hn : 0 < n) {calls e t}
    (hp : Path f (chord G c y n n) calls e t) :
    calls = n ∧ |t - (f y-f c)| ≤ 2*G*r*(1+e)/n := by
  let w := (n : ℝ)⁻¹ • (y-c)
  have hw : ‖w‖ ≤ r/n := by
    rw [show ‖w‖ = (n : ℝ)⁻¹*‖y-c‖ by simp [w, norm_smul], div_eq_inv_mul]
    gcongr
  obtain ⟨hk, hu, hv⟩ := partial_chord hG hl hy n n hn hp
  have hpt : node c y n n = y := by simp [node, hn.ne']
  rw [hpt] at hu hv
  change f (y-w)-f (c-w) ≤ _ at hv
  have hb (z : Space d) : |f z-f (z-w)| ≤ G*(r/n) := by
    have hh := hl z (z-w)
    rw [show z-(z-w)=w by abel] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hw hG)
  have hg : 0 ≤ G*(r/n) := (norm_nonneg w).trans hw |> mul_nonneg hG
  rw [show 2*G*r*(1+(e:ℝ))/n = 2*(G*(r/n)) + 2*G*(r/n)*e by ring]
  refine ⟨hk, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith only [hu, hv, (abs_le.mp (hb c)).1, (abs_le.mp (hb y)).2, hg]

end LongTails.Proofs.CorruptedSharpChord

import LongTails.Algorithms.PrecisionDescent
import LongTails.Proofs.CorruptedFirstOrderEstimates

open LongTails.Setups.ValuePrecisionStationarity
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space)
open LongTails.Algorithms.PrecisionDescent
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PrecisionBlocks

variable {X : Type} (F G : X → ℝ)

inductive Walk : ℕ → ℕ → X → X → Prop
  | nil (x) : Walk 0 0 x x
  | step {n b x y z} (prev : Walk n b x y) (e : ℕ)
      (lip : |G z - G y| ≤ 1 / 8)
      (bad : F z ≤ F y + G y / 8 + 1 / 128)
      (good : e = 0 → F z ≤ F y - 1 / 64 - G y / 32) :
      Walk (n+1) (b+e) x z

variable {F G} {n b m : ℕ} {x y : X}

lemma split_walk (l : ℕ) (h : Walk F G (n+l) b x y) :
    ∃ z c d, b = c+d ∧ Walk F G n c x z ∧ Walk F G l d z y := by
  induction l generalizing b y with
  | zero => exact ⟨y,b,0,rfl,h,.nil _⟩
  | succ l ih =>
    cases h with
    | @step _ b _ u _ prev e lip bad good =>
      obtain ⟨z,c,d,rfl,hc,hd⟩ := ih prev
      exact ⟨z,c,d+e,Nat.add_assoc ..,hc,.step hd e lip bad good⟩

lemma partial_window (h : Walk F G n b x y) (hl : n ≤ 16*m)
    (hm : 0 < m) (hg : ∀ z, 0 ≤ G z) :
    let a := max 0 (G x - 2*m)
    |G y - G x| ≤ n / 8 ∧
      F y ≤ F x - n * (1 / 64 + a / 32) + b * (m + a * (5 / 32)) := by
  induction h with
  | nil => simp
  | @step n b x y z prev e lip bad good ih =>
    obtain ⟨hd,hf⟩ := ih (by omega)
    dsimp only
    push_cast
    have hn : (n : ℝ) ≤ 16*m := by exact_mod_cast (show n ≤ 16*m by omega)
    obtain ⟨hlo,hhi⟩ := abs_le.mp hd
    obtain ⟨hlip,hlip'⟩ := abs_le.mp lip
    constructor
    · rw [abs_le]
      constructor <;> linarith
    let a := max 0 (G x - 2*m)
    have ha : 0 ≤ a := le_max_left _ _
    have hya : a ≤ G y := max_le (hg y) (by linarith)
    have hay : G y ≤ a + 4*m := by linarith [show G x - 2*m ≤ a from le_max_right ..]
    by_cases he : e = 0
    · subst e
      push_cast
      dsimp [a] at hya
      linarith [good rfl]
    · have he' : (1 : ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hh := mul_le_mul_of_nonneg_right he' (show 0 ≤ (m : ℝ) + a * (5/32) by positivity)
      unfold a at hh hay
      linarith

lemma window (h : Walk F G (16*m) b x y) (hb : b ≤ m) (hm : 0 < m)
    (hg : ∀ z, 0 ≤ G z) : F y ≤ F x - (16:ℝ)*m/64 + b*(m:ℝ) := by
  have hf := (partial_window h le_rfl hm hg).2
  push_cast at hf
  have hb' : (b : ℝ) ≤ m := by exact_mod_cast hb
  have hh := mul_le_mul_of_nonneg_right (show (5:ℝ)*b ≤ 16*m by linarith)
    (le_max_left (0:ℝ) (G x - 2*m))
  linarith

lemma windows (l : ℕ) (h : Walk F G (l*(16*m)) b x y) (hb : b ≤ m) (hm : 0 < m)
    (hg : ∀ z, 0 ≤ G z) : F y ≤ F x - l*(16:ℝ)*m/64 + b*(m:ℝ) := by
  induction l generalizing b y with
  | zero =>
    rw [zero_mul] at h
    cases h
    simp
  | succ l ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨z,c,d,rfl,hc,hd⟩ := split_walk _ h
    push_cast
    linarith [ih hc (by omega), window hd (by omega) hm hg]

variable (p : Params) (f : Space p.d → ℝ)

noncomputable def energy (x : Space p.d) := f x / unitCost p
noncomputable def size (x : Space p.d) := ‖gradient f x‖ / p.ε

lemma block {x y : Space p.d} (hL : 0 < p.L) (he : 0 < p.ε)
    (h : Walk (energy p f) (size p f) (span p) b x y) (hb : b ≤ width p) :
    f y ≤ f x - 7 * dropSize p := by
  rw [show span p = 32 * width p * (16 * width p) by unfold span; ring] at h
  have hh := windows _ h hb (by unfold width; omega)
    (fun z => by unfold size; positivity)
  push_cast at hh
  have hcost : 0 < unitCost p := by unfold unitCost; positivity
  have hb' : (b : ℝ) ≤ width p := by exact_mod_cast hb
  have hh' : f y / unitCost p ≤ f x / unitCost p - 7 * (width p : ℝ)^2 := by
    unfold energy at hh
    nlinarith [mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α := ℝ) (width p))]
  rw [div_le_iff₀ hcost, sub_mul, div_mul_cancel₀ _ hcost.ne'] at hh'
  unfold dropSize
  linarith

lemma add_move {x y u : Space p.d} (hL : 0 < p.L) (he : 0 < p.ε)
    (hg : ∀ z, HasGradientAt f (gradient f z) z)
    (hl : ∀ z w, ‖gradient f z - gradient f w‖ ≤ p.L * ‖z - w‖)
    (h : Walk (energy p f) (size p f) n b x y) (e : ℕ)
    (hu : 3 * p.ε / 4 < ‖u‖) (hc : e = 0 → ‖u - gradient f y‖ ≤ p.ε / 8) :
    Walk (energy p f) (size p f) (n+1) (b+e) x (move p y u) := by
  let z := move p y u
  have hU : 0 < ‖u‖ := lt_trans (by positivity) hu
  have hz : z - y = -((p.ε / (8 * p.L * ‖u‖)) • u) := by unfold z move; abel
  have hn : ‖z - y‖ = p.ε / (8 * p.L) := by
    rw [hz, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hs := OracleTemplate.Gradient.smooth_upper_bound hg hl y z
  rw [hn] at hs
  have hcost : 0 < unitCost p := by unfold unitCost; positivity
  apply Walk.step h e
  · change |size p f z - size p f y| ≤ _
    rw [size, size, ← sub_div, abs_div, abs_of_pos he, div_le_iff₀ he]
    refine (abs_norm_sub_norm_le ..).trans ((hl z y).trans ?_)
    rw [hn]
    field_simp
    linarith
  · have hi := real_inner_le_norm (gradient f y) (z-y)
    rw [hn] at hi
    change energy p f z ≤ _
    unfold energy size
    rw [div_le_iff₀ hcost, add_mul, add_mul, div_mul_cancel₀ _ hcost.ne']
    unfold unitCost
    field_simp at hi hs ⊢
    linarith
  · intro he0
    have herr := hc he0
    have hi := real_inner_le_norm (u - gradient f y) u
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hi
    have hgy : ‖gradient f y‖ ≤ ‖u‖ + p.ε / 8 := by
      linarith [norm_sub_norm_le u (gradient f y), norm_sub_norm_le (gradient f y) u,
        norm_sub_rev (gradient f y) u]
    have hi' : ‖u‖ * (p.ε / 8 + ‖gradient f y‖ / 4 + p.ε / 16) ≤ ⟪gradient f y,u⟫ := by
      nlinarith [mul_le_mul_of_nonneg_right herr hU.le,
        mul_le_mul_of_nonneg_left hgy hU.le, mul_le_mul_of_nonneg_right hu.le hU.le]
    rw [hz, inner_neg_right, inner_smul_right] at hs
    have hs' : f z ≤ f y - p.ε / (8*p.L) * (p.ε / 8 + ‖gradient f y‖ / 4 + p.ε / 16)
        + p.L / 2 * (p.ε / (8*p.L))^2 := by
      apply hs.trans
      rw [← sub_eq_add_neg]
      refine add_le_add (sub_le_sub le_rfl ?_) le_rfl
      field_simp
      linarith
    change energy p f z ≤ _
    unfold energy size
    rw [div_le_iff₀ hcost, sub_mul, sub_mul, div_mul_cancel₀ _ hcost.ne']
    unfold unitCost
    field_simp at hs' ⊢
    linarith

end LongTails.Proofs.PrecisionBlocks

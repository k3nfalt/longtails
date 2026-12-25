import LongTails.Proofs.PrecisionBlocks
import LongTails.Proofs.CorruptedFirstOrderProgress

open LongTails.Setups.ValuePrecisionStationarity
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space)
open LongTails.Algorithms.PrecisionDescent
open LongTails.Proofs.CorruptedFirstOrderEstimates
open LongTails.Proofs.CorruptedFirstOrderWalk (root)
open LongTails.Algorithms.CorruptedFirstOrderDescent (startingBound)

namespace LongTails.Proofs.PrecisionLedger

open PrecisionBlocks Classical
noncomputable section

variable (p : Params) (f : Space p.d → ℝ) (g : Space p.d → Space p.d)

def price := 1030 * (width p : ℝ)
def cost := 515 * (width p : ℝ)^2
def checks := 2 * width p + 1

def Anchor (a : ℝ) := f p.x0 + p.η ≤ a ∧ a ≤ f p.x0 + 3*p.η

def safe (a : ℝ) (j : ℕ) (x : Space p.d) : Prop :=
  if p.Δ ≤ p.η then j = 0 else f x + p.η ≤ a - j * dropSize p

def credit (a : ℝ) : List (Space p.d) → Space p.d → ℝ
  | [], _ => 0
  | y :: ys, x => credit a ys y +
      if safe p f a (ys.length+1) x then cost p else -cost p

def funds (a : ℝ) (ps : List (Space p.d)) (x : Space p.d) (e : ℕ) :=
  2*(p.k : ℝ)+1 + (price p + 2)*e + credit p f a ps x

def vote (x : Space p.d) (v : ℕ) : ℝ :=
  if ‖g x‖ ≤ 3*p.ε/4 then v else -(v:ℝ)

def Test (t e : ℕ) (a : ℝ) (ps : List (Space p.d)) (x : Space p.d) (vs : List ℝ) :=
  Anchor p f a ∧ root ps x = p.x0 ∧ vs.length < checks p ∧
    (t:ℝ) + price p * valueErrors vs (f x) p.η ≤ funds p f a ps x e + vs.length

def Run (t e : ℕ) (a : ℝ) (parents : List (Space p.d)) (y : Space p.d) (n v : ℕ) :=
  ∃ x ps c b, parents = x :: ps ∧ Anchor p f a ∧ root ps x = p.x0 ∧
    (c ≤ width p → p.Δ ≤ p.η ∧ ps.length = 0 ∨
      p.η < p.Δ ∧ f x ≤ a - ps.length * dropSize p + p.η) ∧
    Walk (energy p f) (size p f) n b x y ∧ n < span p ∧ v ≤ p.k ∧
    (3*p.ε/4 < ‖g y‖ → v ≤ e) ∧
    (t:ℝ) + price p * ((c:ℝ)+b) ≤
      funds p f a ps x e + checks p + n + vote p g y v

def Inv (t e : ℕ) : State (Space p.d) → Prop
  | .init vs => vs.length = t ∧ t < 2*p.k+1 ∧ valueErrors vs (f p.x0) p.η ≤ e
  | .check a ps x vs => Test p f t e a ps x vs
  | .run a ps y n v => Run p f g t e a ps y n v
  | .done x => ‖gradient f x‖ ≤ p.ε

lemma width_one : (1:ℝ) ≤ width p := by
  exact_mod_cast (show 1 ≤ width p by unfold width; omega)

lemma cost_bound : (checks p : ℝ) + span p ≤ cost p := by
  unfold checks span cost
  push_cast
  nlinarith [width_one p]

lemma charge {b : ℕ} (hb : width p < b) : 2 * cost p ≤ price p * b := by
  have hh : (width p : ℝ) ≤ b := by exact_mod_cast hb.le
  unfold cost price
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (width p))]

lemma scale (hL : 0 < p.L) (he : 0 < p.ε) : min p.η p.Δ ≤ dropSize p := by
  have hs : Real.sqrt (p.L * min p.η p.Δ) / p.ε ≤ width p := by
    unfold width
    push_cast
    linarith [Nat.le_ceil (Real.sqrt (p.L * min p.η p.Δ) / p.ε)]
  rw [div_le_iff₀ he] at hs
  have h := Real.sq_sqrt' (x := p.L * min p.η p.Δ)
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  unfold dropSize unitCost
  rw [← mul_div_assoc, le_div_iff₀ hL]
  nlinarith [le_max_left (p.L * min p.η p.Δ) 0]

lemma completed (hL : 0 < p.L) (he : 0 < p.ε)
    (gap : ∃ l, (∀ x, l ≤ f x) ∧ f p.x0 - l ≤ p.Δ)
    {x y : Space p.d} {ps : List (Space p.d)} {a : ℝ} {b c : ℕ}
    (hr : root ps x = p.x0)
    (ha : c ≤ width p → p.Δ ≤ p.η ∧ ps.length = 0 ∨
      p.η < p.Δ ∧ f x ≤ a - ps.length * dropSize p + p.η)
    (hw : Walk (energy p f) (size p f) (span p) b x y) :
    cost p + credit p f a ps x ≤ credit p f a (x::ps) y + price p * ((c:ℝ)+b) := by
  rw [credit]
  have hc : 0 ≤ price p * ((c:ℝ)+b) := by unfold price; positivity
  split
  · linarith
  rename_i hn
  suffices width p < c+b by
    have hh := charge p this
    push_cast at hh
    linarith
  by_contra! hh
  have hd := block p f hL he hw (by omega)
  have hs := scale p hL he
  have hpos : 0 < dropSize p := by
    have hm : 0 < (width p : ℝ) := by linarith [width_one p]
    unfold dropSize unitCost
    positivity
  rcases ha (by omega) with ⟨h,hps⟩|⟨h,hx⟩
  · rw [min_eq_right h] at hs
    rw [List.length_eq_zero_iff.mp hps, root] at hr
    obtain ⟨l,hl,hgap⟩ := gap
    rw [hr] at hd
    linarith [hl y]
  · rw [min_eq_left h.le] at hs
    apply hn
    rw [safe, ite_eq_right (not_le.mpr h)]
    push_cast
    linarith

lemma pop (a : ℝ) (ps : List (Space p.d)) (x : Space p.d) (c : ℕ)
    (hr : root ps x = p.x0) (ha : Anchor p f a)
    (hf : c ≤ width p → ¬safe p f a ps.length x) :
    credit p f a ps x + checks p ≤
      (match ps with | [] => credit p f a [] x | y::ys => credit p f a ys y) + price p * c := by
  have hcost : (checks p : ℝ) ≤ cost p := by linarith [cost_bound p, Nat.cast_nonneg (α := ℝ) (span p)]
  have hc : 0 ≤ price p * c := by unfold price; positivity
  cases ps with
  | nil =>
    rw [root] at hr
    have hh : width p < c := by
      by_contra! h
      apply hf h
      simp [safe, hr, ha.1]
    simp only [credit]
    linarith [charge p hh, show 0 ≤ cost p by unfold cost; positivity]
  | cons y ys =>
    simp only [List.length_cons] at hf
    change credit p f a (y::ys) x + checks p ≤ credit p f a ys y + price p * c
    rw [credit]
    split
    · rename_i h
      have hh : width p < c := by by_contra! hh; exact hf hh h
      linarith [charge p hh]
    · linarith

end
end LongTails.Proofs.PrecisionLedger

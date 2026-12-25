import LongTails.Proofs.PrecisionRun

open LongTails.Setups.ValuePrecisionStationarity
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space)
open LongTails.Algorithms.PrecisionDescent
open LongTails.Proofs.CorruptedFirstOrderEstimates

namespace LongTails.Proofs.PrecisionLedger

variable (p : Params) (f : Space p.d → ℝ) (g : Space p.d → Space p.d)

lemma credit_length (a : ℝ) (ps : List (Space p.d)) (x : Space p.d) :
    credit p f a ps x ≤ ps.length * cost p := by
  induction ps generalizing x with
  | nil => simp [credit]
  | cons y ys ih =>
    rw [credit, List.length_cons]
    push_cast
    split <;> linarith [ih y, show 0 ≤ cost p by unfold cost; positivity]

lemma credit_bound (a : ℝ) (ps : List (Space p.d)) (x : Space p.d)
    (ha : Anchor p f a) (hL : 0 < p.L) (he : 0 < p.ε)
    (gap : ∃ l, (∀ y, l ≤ f y) ∧ f p.x0 - l ≤ p.Δ) :
    credit p f a ps x ≤ 515 * (p.L*p.Δ/p.ε^2) + 2 * cost p := by
  have hΔ : 0 ≤ p.Δ := by
    obtain ⟨l,hl,h⟩ := gap
    linarith [hl p.x0]
  have hc : 0 ≤ cost p := by unfold cost; positivity
  induction ps generalizing x with
  | nil => rw [credit]; positivity
  | cons y ys ih =>
    by_cases hs : safe p f a (ys.length+1) x
    · apply (credit_length p f a (y::ys) x).trans
      unfold safe at hs
      split at hs
      · omega
      rename_i hn
      have hh := scale p hL he
      rw [min_eq_left (le_of_not_ge hn)] at hh
      obtain ⟨l,hl,hgap⟩ := gap
      have hb : ((ys.length+1:ℕ):ℝ) * dropSize p ≤ p.Δ + 2 * dropSize p := by
        linarith [ha.2, hl x]
      have hcost : 0 < unitCost p := by unfold unitCost; positivity
      have hratio : p.L*p.Δ/p.ε^2 = p.Δ / unitCost p := by unfold unitCost; field_simp
      rw [List.length_cons, hratio]
      apply le_of_mul_le_mul_right _ hcost
      rw [add_mul, mul_assoc 515, div_mul_cancel₀ _ hcost.ne']
      unfold cost
      unfold dropSize at hb
      linarith
    · rw [credit, ite_eq_right hs]
      linarith [ih y]

lemma time_bound (t e : ℕ) (s : State (Space p.d))
    (hL : 0 < p.L) (he : 0 < p.ε) (hΔ : 0 ≤ p.Δ)
    (gap : ∃ l, (∀ y, l ≤ f y) ∧ f p.x0 - l ≤ p.Δ)
    (hi : Inv p f g t e s) (hb : e ≤ p.k)
    (hfail : ¬‖gradient f (output p s)‖ ≤ p.ε) :
    (t:ℝ) ≤ 1 + (price p + 5)*p.k + 515*(p.L*p.Δ/p.ε^2) + 3*cost p := by
  have hc : 0 ≤ cost p := by unfold cost; positivity
  have hp : 0 ≤ price p := by unfold price; positivity
  have hk := mul_le_mul_of_nonneg_left (show (e:ℝ) ≤ p.k by exact_mod_cast hb)
    (show 0 ≤ price p + 2 by positivity)
  cases s with
  | done x => exact False.elim (hfail hi)
  | init vs =>
    obtain ⟨_,ht,_⟩ := hi
    have ht' : (t:ℝ) ≤ 2*p.k := by exact_mod_cast (show t ≤ 2*p.k by omega)
    linarith [show 0 ≤ p.L*p.Δ/p.ε^2 by positivity, show 0 ≤ price p * p.k by positivity,
      Nat.cast_nonneg (α := ℝ) p.k]
  | check a ps x vs =>
    obtain ⟨ha,_,hl,ht⟩ := hi
    have hl' : (vs.length : ℝ) ≤ checks p := by exact_mod_cast hl.le
    unfold funds at ht
    linarith [credit_bound p f a ps x ha hL he gap, cost_bound p,
      Nat.cast_nonneg (α := ℝ) (span p), Nat.cast_nonneg (α := ℝ) p.k,
      show 0 ≤ price p * valueErrors vs (f x) p.η by positivity]
  | run a parents y n v =>
    obtain ⟨x,ps,c,b,_,ha,_,_,_,hn,hv,_,ht⟩ := hi
    have hn' : (n:ℝ) ≤ span p := by exact_mod_cast hn.le
    have hv' : (v:ℝ) ≤ p.k := by exact_mod_cast hv
    have hh : vote p g y v ≤ p.k := by
      unfold vote
      split <;> linarith [Nat.cast_nonneg (α := ℝ) v]
    unfold funds at ht
    linarith [credit_bound p f a ps x ha hL he gap, cost_bound p,
      show 0 ≤ price p * ((c:ℝ)+b) by positivity]

lemma simplify (hL : 0 < p.L) (he : 0 < p.ε) (hΔ : 0 ≤ p.Δ) (hη : 0 ≤ p.η) :
    1 + (price p + 5)*p.k + 515*(p.L*p.Δ/p.ε^2) + 3*cost p <
      16384 * (1 + p.L*p.Δ/p.ε^2 + p.k*(1 + Real.sqrt (p.L * min p.η p.Δ) / p.ε)) := by
  let u := Real.sqrt (p.L * min p.η p.Δ) / p.ε
  have hu : 0 ≤ u := by unfold u; positivity
  have h : (width p : ℝ) ≤ u + 2 := by
    change ((⌈u⌉₊+1:ℕ):ℝ) ≤ _
    push_cast
    linarith [Nat.ceil_lt_add_one hu]
  have hu2 : u^2 ≤ p.L*p.Δ/p.ε^2 := by
    unfold u
    rw [div_pow, Real.sq_sqrt (by positivity)]
    gcongr
    exact min_le_right _ _
  have h2 : (width p : ℝ)^2 ≤ 2*(p.L*p.Δ/p.ε^2)+8 := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) h 2, sq_nonneg (u-2)]
  have hk := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) p.k)
  unfold price cost
  change _ < 16384 * (1 + p.L*p.Δ/p.ε^2 + p.k*(1 + u))
  linarith [show 0 ≤ p.L*p.Δ/p.ε^2 by positivity, show 0 ≤ (p.k:ℝ)*u by positivity,
    Nat.cast_nonneg (α := ℝ) p.k]

end LongTails.Proofs.PrecisionLedger

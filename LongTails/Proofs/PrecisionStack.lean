import LongTails.Proofs.PrecisionBlocks

open LongTails.Algorithms.CorruptedFirstOrderDescent (startingBound)
open OracleTemplate
open LongTails.Setups.CorruptedFirstOrderNonconvex hiding Params spec accurate
open LongTails.Setups.CorruptedValuePrecision LongTails.Algorithms.PrecisionRecovery
open LongTails.Proofs.CorruptedFirstOrderEstimates

namespace LongTails.Proofs.PrecisionRecovery

noncomputable section

variable {p : Params} (m : Model p)

def Model.price (a : ℝ) := a - scale p m.l

def Model.cap (n e : ℕ) :=
  m.F p.x0 - (n : ℝ) * batch p / 32 + 4096 * (batch p : ℝ) * e

structure Safe (y : Frame (Space p.d)) (n e : ℕ) : Prop where
  cost : 0 ≤ m.cap n e
  anchor : m.price y.a ≤ m.cap n e
  guard : m.F y.x ≤ m.cap n e ∨ m.price y.a + 12 * (batch p : ℝ) ^ 2 ≤ m.cap n e

def Sound (y : Frame (Space p.d)) := m.F y.x ≤ m.price y.a + 2 * (batch p : ℝ) ^ 2

def Stack : List (Frame (Space p.d)) → Frame (Space p.d) → ℕ → Prop
  | [], y, e => Safe m y 0 e ∧ Sound m y
  | z :: ps, y, e => Safe m y (ps.length + 1) e ∧
      ∃ a, Stack ps z a ∧ a ≤ e ∧ (a = e → Sound m y)

lemma stack_safe {ps : List (Frame (Space p.d))} {y : Frame (Space p.d)} {e : ℕ}
    (hs : Stack m ps y e) : Safe m y ps.length e := by
  cases ps <;> rw [Stack] at hs <;> exact hs.1

def Checked (x : Space p.d) (z : ℝ) :=
  m.price z ≤ m.F x ∧ m.F x ≤ m.price z + 2 * (batch p : ℝ) ^ 2

lemma checked (h : p.η ≤ p.Δ) (vs : List ℝ) (k : ℕ) (x : Space p.d)
    (hl : vs.length = 2 * k + 1) (he : valueErrors vs (m.f x) p.η ≤ k) :
    Checked m x (estimate p vs k) := by
  obtain ⟨ha, hb⟩ := anchor_bounds vs k (m.f x) p.η hl he
  have hm {a b : ℝ} (hh : a ≤ b) : scale p a ≤ scale p b :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh m.hL.le) (sq_nonneg _)
  have h1 := hm (show startingBound vs k p.η - 3 * p.η ≤ m.f x
    by linarith)
  have h2 := hm (show m.f x ≤ startingBound vs k p.η - 3 * p.η +
      2 * p.η by linarith)
  have hr := m.resolution h
  unfold Checked Model.price Model.F estimate
  unfold scale at *
  simp only [div_eq_mul_inv] at h1 h2 hr ⊢
  constructor <;> linarith

lemma stack_root {z : ℝ} (h : Checked m p.x0 z) :
    Stack m [] ⟨p.x0, z⟩ 0 := by
  rw [Stack]
  exact ⟨⟨by simpa [Model.cap] using m.Fpos p.x0, by simpa [Model.cap] using h.1,
    Or.inl (by simp [Model.cap])⟩, h.2⟩

def Forecast (y : Frame (Space p.d)) (a : ℝ) (r : ℕ) :=
  m.price a ≤ m.price y.a + 16 * (batch p : ℝ) ^ 2 ∧
  (r ≤ batch p →
    m.F y.x ≤ m.price y.a + 12 * (batch p : ℝ) ^ 2 ∧
    m.price a ≤ m.F y.x - batch p / 32 ∧
    m.F y.x - batch p / 32 ≤ m.price a + 2 * (batch p : ℝ) ^ 2)

lemma forecast (y : Frame (Space p.d)) (z : ℝ) (r : ℕ)
    (hz : z ≤ y.a + 8 * (batch p : ℝ) ^ 2) (hc : r ≤ batch p → Checked m y.x z) :
    Forecast m y (z - batch p / 32) r := by
  constructor
  · unfold Model.price
    nlinarith [m.size]
  · intro hr
    obtain ⟨ha, hb⟩ := hc hr
    unfold Model.price at *
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (batch p : ℝ)]

lemma forecast_mono {y : Frame (Space p.d)} {a : ℝ} {r : ℕ}
    (h : Forecast m y a r) (b : ℕ) : Forecast m y a (r + b) :=
  ⟨h.1, fun hr => h.2 (by omega)⟩

lemma push {ps : List (Frame (Space p.d))} {y : Frame (Space p.d)} {e r : ℕ}
    {a : ℝ} {x : Space p.d} (hs : Stack m ps y e) (hf : Forecast m y a r)
    (ht : Travel m y.x x (batch p) r) : Stack m (y :: ps) ⟨x, a⟩ (e + r) := by
  have h := stack_safe m hs
  have hb := m.size
  have hcap : m.cap (ps.length + 1) (e + r) = m.cap ps.length e -
      batch p / 32 + 4096 * (batch p : ℝ) * r := by
    unfold Model.cap
    push_cast
    ring
  rw [Stack]
  refine ⟨?_, e, hs, by omega, ?_⟩
  · by_cases hr : 64 * r ≤ batch p
    · obtain ⟨hguard, ha, _⟩ := hf.2 (by omega)
      have hfy : m.F y.x ≤ m.cap ps.length e :=
        h.guard.elim id (fun hh => hguard.trans hh)
      have hd := travel_drop m _ _ r ht hr
      have hn : 0 ≤ (batch p : ℝ) * r := by positivity
      have hx : m.F x ≤ m.cap (ps.length + 1) (e + r) := by linarith
      exact ⟨(m.Fpos x).trans hx, by dsimp; linarith, Or.inl hx⟩
    · have hr' : (batch p : ℝ) ≤ 64 * r := by exact_mod_cast (le_of_lt (lt_of_not_ge hr))
      have hbig : m.cap ps.length e + 28 * (batch p : ℝ) ^ 2 ≤
          m.cap (ps.length + 1) (e + r) := by
        nlinarith [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α := ℝ) (batch p))]
      have ha := hf.1
      refine ⟨?_, ?_, Or.inr ?_⟩ <;> (try dsimp) <;>
        nlinarith [h.cost, h.anchor, sq_nonneg (batch p : ℝ)]
  · intro he
    have hz : r = 0 := by omega
    subst r
    have hd := travel_drop m _ _ 0 ht (by simp)
    have ha := (hf.2 (Nat.zero_le _)).2.2
    simp only [Nat.cast_zero, mul_zero, add_zero] at hd
    exact hd.trans ha

lemma rejected {y : Frame (Space p.d)} {z : ℝ}
    (h : y.a + 8 * (batch p : ℝ) ^ 2 < z) (hc : Checked m y.x z) (hs : Sound m y) :
    False := by
  have hh := hc.1
  unfold Sound Model.price at *
  nlinarith [sq_nonneg (batch p : ℝ)]

end

end LongTails.Proofs.PrecisionRecovery

import LongTails.Proofs.PowerMarginPanelBilling

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit Mask

namespace Scale

variable (C : Scale)

open PowerMarginPolicy PowerMarginPrefix Session
open scoped BigOperators

variable {n : ℕ} (D : Tree n d) (T : Experiment (Grid k d) n)
    (H : C.Signal) (x : Tape n → Point d) (A B Z : Grid k d)

noncomputable def waste (A : Grid k d) := min (k*(d:ℝ)) (6*‖A‖^2/C.L)

lemma tax_range (B : Grid k d) : tax B ∈ Set.Icc (0:ℝ) (k*d) := by
  have hh : ∑ i, ∑ j, spread (B i j) ≤ ∑ _ : Fin k, ∑ _ : Fin d, (1:ℝ) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => (spread_bounds _).2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  exact ⟨div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (spread_bounds _).1)
    (by norm_num), by unfold tax; linarith [show 0 ≤ k*(d:ℝ) by positivity]⟩

lemma waste_pos (A : Grid k d) : 0 ≤ C.waste A := by
  have := C.pos
  unfold waste
  positivity

lemma total_waste (A B Z : Grid k d) :
    min (k*(d:ℝ)) (6*(‖A‖^2+‖B‖^2+‖Z‖^2)/C.L) ≤
    C.waste A + C.waste B + C.waste Z := by
  have h (a b c r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) :
      min r (a+b+c) ≤ min r a + min r b + min r c := by
    have := min_le_left r (a+b+c)
    have := min_le_right r (a+b+c)
    rw [min_def r a,min_def r b,min_def r c]
    split_ifs <;> linarith
  have := C.pos
  unfold waste
  rw [mul_add,mul_add,add_div,add_div]
  apply h <;> positivity

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma charge_all [NeZero k] (hk : (k:ℝ) ≤ exp C.L) (hd : k*(d:ℝ) ≤ exp C.L)
    (hx : ∀ t, ‖x t‖ ≤ exp C.L) (ht : C.Runs D T H)
    (hm : 6*n*exp (-10*C.L) ≤ C.width.q) (he : 8*n*H.η ≤ 1) :
    tax B ≤ (𝔼 z, C.invoice D T x (clue A Z C.σ C.s,Mask.view A B C.σ z)) +
      (C.waste A + C.waste B + C.waste Z) + C.rent k n := by
  have hi : 0 ≤ 𝔼 z, C.invoice D T x (clue A Z C.σ C.s,Mask.view A B C.σ z) :=
    expect_nonneg fun _ _ => C.invoice_pos _ _ _ _
  have hr : 0 ≤ C.rent k n := by unfold rent; positivity
  apply le_trans _ (add_le_add (add_le_add le_rfl (C.total_waste A B Z)) le_rfl)
  rw [min_def]
  split
  · linarith [(tax_range B).2]
  next h =>
    apply C.charge_raw D T H x A B Z hk _ hx ht hm he
    have hl := C.pos
    by_contra! hh
    have hp := (div_lt_iff₀ hl).mp (not_le.mp h)
    have h₀ := mul_le_mul_of_nonneg_right hd hl.le
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp C.L) (exp_pos C.L).le
    nlinarith [sq_nonneg (‖A‖-‖B‖),sq_nonneg ‖Z‖,exp_pos C.L]

end Scale

end LongTails.Proofs.PowerMarginPanel

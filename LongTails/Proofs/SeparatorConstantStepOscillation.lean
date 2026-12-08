import LongTails.Proofs.SeparatorConstantStepWeight
import Mathlib.Algebra.Order.Field.GeomSum

namespace LongTails.Proofs.SeparatorConstantStepOscillation

open LongTails.Proofs.SeparatorConstantStepWeight Finset

structure Hyp (g a ρ κ : ℝ) (u p V e cw ε : ℕ → ℝ) : Prop where
  g_pos : 0 < g
  g_small : 1000 * g ^ 2 ≤ 1
  a_ge : 64 ≤ a
  ρ_ge : 2 ≤ ρ
  ρ_le : ρ ≤ 11 / 5
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ 1 / 15
  ε_sq : ∀ t, ε t = 1 ∨ ε t = -1
  e_eq : ∀ t, e t = a * ρ * lw (V t + ε t * (u t + p t) / 4)
  cw_nonneg : ∀ t, 0 ≤ cw t
  cw_le : ∀ t, cw t ≤ a * κ
  u_succ : ∀ t, u (t + 1) = a * lw (-u t) - a * lw (2 * p t + u t) - 2 * p t - u t -
    (p (t + 1) - p t) - ε t * e t / 4
  p_succ : ∀ t, p (t + 1) - p t = 2 * g ^ 2 * (a * (lw (-u t) + lw (2 * p t + u t))) +
    (g ^ 2 + 4 * g / 5) * e t - g ^ 2 * cw t
  V_succ : ∀ t, V (t + 1) - V t = (g ^ 2 + 4 * g / 5) * (a * (lw (-u t) + lw (2 * p t + u t))) +
    (g ^ 2 + 16 / 25) * e t + (g ^ 2 - 8 * g / 5) * cw t
  p_one_nonneg : 0 ≤ p 1
  p_one_le : p 1 ≤ 4 * a / 125
  u_one_ge : 109 * a / 500 ≤ u 1
  u_one_le : u 1 ≤ 7 * a / 25
  V_one : 319 * a / 500 ≤ V 1

variable {g a ρ κ : ℝ} {u p V e cw ε : ℕ → ℝ}

section basic

variable (h : Hyp g a ρ κ u p V e cw ε)
include h

lemma g_le : g ≤ 1 / 31 := by
  have := h.g_small; have := h.g_pos; nlinarith

lemma a_pos : 0 < a := by linarith [h.a_ge]

lemma e_nonneg (t : ℕ) : 0 ≤ e t := by
  rw [h.e_eq]; have := h.ρ_ge; have := a_pos h; have := lw_nonneg (V t + ε t * (u t + p t) / 4)
  positivity

lemma eps_e_le (t : ℕ) : -(e t) ≤ ε t * e t ∧ ε t * e t ≤ e t := by
  have he := e_nonneg h t
  rcases h.ε_sq t with h1 | h1 <;> rw [h1] <;> constructor <;> linarith

lemma eps_mul_le (t : ℕ) (x : ℝ) (hx : 0 ≤ x) : -x ≤ ε t * x := by
  rcases h.ε_sq t with h1 | h1 <;> rw [h1] <;> linarith

lemma dp_le (t : ℕ) : p (t + 1) - p t ≤ 4 * g ^ 2 * a + (g ^ 2 + 4 * g / 5) * e t := by
  rw [h.p_succ]
  have h1 := lw_le_one (-u t); have h2 := lw_le_one (2 * p t + u t)
  have ha := a_pos h; have hc := h.cw_nonneg t; have hg := h.g_pos
  have : a * (lw (-u t) + lw (2 * p t + u t)) ≤ 2 * a := by nlinarith
  nlinarith [sq_nonneg g]

lemma dp_ge (t : ℕ) (hu : 2 ≤ u t) : 0 ≤ p (t + 1) - p t := by
  rw [h.p_succ]
  have h1 : 22 / 25 ≤ lw (-u t) := by
    rw [lw_neg]; have := lw_anti hu; have := lw_two; linarith
  have h2 := lw_nonneg (2 * p t + u t)
  have ha := a_pos h; have hc := h.cw_le t; have hκ := h.κ_le; have hg := h.g_pos
  have he := e_nonneg h t
  have hcw : cw t ≤ a / 15 := by nlinarith
  have hsum : 22 / 25 * a ≤ a * (lw (-u t) + lw (2 * p t + u t)) := by nlinarith
  have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
  have : 0 ≤ (g ^ 2 + 4 * g / 5) * e t := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum hg2, mul_le_mul_of_nonneg_left hcw hg2]

lemma dV_ge (t : ℕ) (hu : 2 ≤ u t) : 597 * g * a / 1000 ≤ V (t + 1) - V t := by
  rw [h.V_succ]
  have h1 : 22 / 25 ≤ lw (-u t) := by
    rw [lw_neg]; have := lw_anti hu; have := lw_two; linarith
  have h2 := lw_nonneg (2 * p t + u t)
  have ha := a_pos h; have hc := h.cw_le t; have hc0 := h.cw_nonneg t; have hκ := h.κ_le
  have hg := h.g_pos; have hg1 := g_le h
  have he := e_nonneg h t
  have hcw : cw t ≤ a / 15 := by nlinarith
  have hsum : 22 / 25 * a ≤ a * (lw (-u t) + lw (2 * p t + u t)) := by nlinarith
  have e1 : (4 * g / 5) * (22 / 25 * a) ≤ (g ^ 2 + 4 * g / 5) * (a * (lw (-u t) + lw (2 * p t + u t))) := by
    have : 0 ≤ g ^ 2 + 4 * g / 5 := by positivity
    calc (4 * g / 5) * (22 / 25 * a) ≤ (g ^ 2 + 4 * g / 5) * (22 / 25 * a) := by
          have : 0 ≤ g ^ 2 * (22 / 25 * a) := by positivity
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum this
  have e2 : 0 ≤ (g ^ 2 + 16 / 25) * e t := by positivity
  have e3 : -(8 * g / 5) * (a / 15) ≤ (g ^ 2 - 8 * g / 5) * cw t := by
    nlinarith [mul_le_mul_of_nonneg_left hcw (by positivity : (0 : ℝ) ≤ 8 * g / 5),
      mul_nonneg (sq_nonneg g) hc0]
  nlinarith

lemma two_step (t : ℕ) : u (t + 2) = u t + a * (lw (u t) - lw (u (t + 1))) -
    a * lw (2 * p (t + 1) + u (t + 1)) + a * lw (2 * p t + u t) - (p (t + 2) - p (t + 1)) -
    (p (t + 1) - p t) - ε (t + 1) * e (t + 1) / 4 + ε t * e t / 4 := by
  have h1 := h.u_succ (t + 1)
  have h0 := h.u_succ t
  rw [lw_neg] at h1 h0
  rw [show t + 1 + 1 = t + 2 by ring] at h1
  linarith

lemma p_upper (t : ℕ) (ht : 1 ≤ t) :
    p t ≤ p 1 + 4 * g ^ 2 * a * ((t : ℝ) - 1) + (g ^ 2 + 4 * g / 5) * ∑ τ ∈ Ico 1 t, e τ := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
      rw [sum_Ico_succ_top ht]
      have := dp_le h t
      push_cast
      nlinarith

lemma p_lower (t : ℕ) (ht : 1 ≤ t) (hu : ∀ τ, 1 ≤ τ → τ < t → 2 ≤ u τ) : p 1 ≤ p t := by
  induction t, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
      have := dp_ge h t (hu t ht (by omega))
      have := ih fun τ h1 h2 => hu τ h1 (by omega)
      linarith

lemma V_lower (t : ℕ) (ht : 1 ≤ t) (hu : ∀ τ, 1 ≤ τ → τ < t → 2 ≤ u τ) :
    V 1 + 597 * g * a / 1000 * ((t : ℝ) - 1) ≤ V t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
      have := dV_ge h t (hu t ht (by omega))
      have := ih fun τ h1 h2 => hu τ h1 (by omega)
      push_cast
      linarith

end basic

section expo

lemma E3_cube {a : ℝ} (ha : 0 ≤ a) : a ^ 3 * Real.exp (-(a / 3)) ≤ 162 := by
  have h1 := exp_cube (show 0 ≤ a / 3 by positivity)
  have hpos := Real.exp_pos (a / 3)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  nlinarith

lemma E3_small {a : ℝ} (ha : 64 ≤ a) :
    a * Real.exp (-(a / 3)) ≤ 1 / 25 ∧ Real.exp (-(a / 3)) ≤ 1 / 1000 := by
  have h := E3_cube (by linarith : (0 : ℝ) ≤ a)
  have hp := Real.exp_pos (-(a / 3))
  set E := Real.exp (-(a / 3))
  have ha2 : 4096 ≤ a ^ 2 := by nlinarith
  have h1 : a * E * a ^ 2 ≤ 162 := by nlinarith
  constructor
  · nlinarith
  · have : E * a ^ 3 ≤ 162 := by nlinarith
    have : 262144 ≤ a ^ 3 := by nlinarith
    nlinarith

lemma E7_le {a : ℝ} (ha : 0 ≤ a) : Real.exp (-(7 * a / 16)) ≤ Real.exp (-(a / 3)) :=
  Real.exp_le_exp.2 (by linarith)

lemma E7_P1 {a g : ℝ} (ha : 0 ≤ a) (hP : Real.exp (-(a / 3)) ≤ 8 * g ^ 2) :
    a * Real.exp (-(7 * a / 16)) ≤ 29 * g ^ 2 := by
  have hsplit : Real.exp (-(7 * a / 16)) = Real.exp (-(a / 3)) * Real.exp (-(5 * a / 48)) := by
    rw [← Real.exp_add]; ring_nf
  have hm := mul_exp_neg_le (5 * a / 48)
  have he1 : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
  have hb : a * Real.exp (-(5 * a / 48)) ≤ 3.54 := by
    have : a * Real.exp (-(5 * a / 48)) = 48 / 5 * ((5 * a / 48) * Real.exp (-(5 * a / 48))) := by
      ring
    rw [this]; nlinarith
  have hp1 := Real.exp_pos (-(a / 3))
  have hp2 := Real.exp_pos (-(5 * a / 48))
  rw [hsplit]
  calc a * (Real.exp (-(a / 3)) * Real.exp (-(5 * a / 48)))
      = Real.exp (-(a / 3)) * (a * Real.exp (-(5 * a / 48))) := by ring
    _ ≤ 8 * g ^ 2 * 3.54 := mul_le_mul hP hb (by positivity) (by positivity)
    _ ≤ 29 * g ^ 2 := by nlinarith [sq_nonneg g]

lemma coverage {a g : ℝ} (ha : 64 ≤ a) (hP : ¬ 8 * g ^ 2 * a ≤ 1) :
    Real.exp (-(a / 3)) ≤ 8 * g ^ 2 := by
  have h := E3_cube (by linarith : (0 : ℝ) ≤ a)
  have hp := Real.exp_pos (-(a / 3))
  set E := Real.exp (-(a / 3))
  push Not at hP
  have ha2 : 4096 ≤ a ^ 2 := by nlinarith
  have h1 : E * a ^ 2 * a ≤ 162 := by nlinarith
  have h2 : E * a ^ 2 ≤ 162 * (8 * g ^ 2) := by
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith

lemma inv_one_sub_exp {x : ℝ} (hx : 0 < x) : 1 / (1 - Real.exp (-x)) ≤ 1 + 1 / x := by
  have h1 := Real.add_one_le_exp x
  have hpos := Real.exp_pos x
  have hr : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith)
  have hlt : Real.exp (-x) < 1 := by
    calc Real.exp (-x) ≤ 1 / (1 + x) := hr
      _ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hden : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have : x / (1 + x) = 1 - 1 / (1 + x) := by field_simp; ring
    linarith
  rw [div_le_iff₀ (by linarith)]
  have : (1 + 1 / x) * (x / (1 + x)) = 1 := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 1 + 1 / x)]

end expo

section main

variable (h : Hyp g a ρ κ u p V e cw ε)
include h

lemma e_le_exp (t : ℕ) : e t ≤ 11 / 5 * a * Real.exp (-(V t + ε t * (u t + p t) / 4)) := by
  rw [h.e_eq]
  have ha := a_pos h
  have h1 := lw_le_exp (V t + ε t * (u t + p t) / 4)
  have h2 := lw_nonneg (V t + ε t * (u t + p t) / 4)
  have := h.ρ_le; have := h.ρ_ge
  calc a * ρ * lw (V t + ε t * (u t + p t) / 4) ≤ a * (11 / 5) * lw (V t + ε t * (u t + p t) / 4) := by
        gcongr
    _ ≤ a * (11 / 5) * Real.exp (-(V t + ε t * (u t + p t) / 4)) := by gcongr
    _ = _ := by ring

lemma e_small (t : ℕ) (hs : a / 3 ≤ V t + ε t * (u t + p t) / 4) :
    e t ≤ 11 / 5 * a * Real.exp (-(a / 3)) := by
  have := e_le_exp h t
  have : Real.exp (-(V t + ε t * (u t + p t) / 4)) ≤ Real.exp (-(a / 3)) :=
    Real.exp_le_exp.2 (by linarith)
  have ha := a_pos h
  nlinarith

lemma ES_le (t : ℕ)
    (hs : ∀ τ, 1 ≤ τ → τ < t → a / 3 + g * a * ((τ : ℝ) - 1) / 2 ≤ V τ + ε τ * (u τ + p τ) / 4) :
    ∑ τ ∈ Ico 1 t, e τ ≤ 11 / 5 * a * Real.exp (-(a / 3)) * (1 + 2 / (g * a)) := by
  have ha := a_pos h
  have hg := h.g_pos
  set x := g * a / 2 with hx
  have hxpos : 0 < x := by positivity
  set r := Real.exp (-x) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith
  set K := 11 / 5 * a * Real.exp (-(a / 3)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hterm : ∀ τ ∈ Ico 1 t, e τ ≤ K * Real.exp x * r ^ τ := by
    intro τ hτ
    rw [mem_Ico] at hτ
    have h1 := e_le_exp h τ
    have h2 := hs τ hτ.1 hτ.2
    have hpow : r ^ τ = Real.exp ((τ : ℝ) * (-x)) := by rw [hr, ← Real.exp_nat_mul]
    have he : Real.exp (-(V τ + ε τ * (u τ + p τ) / 4)) ≤
        Real.exp (-(a / 3)) * Real.exp x * r ^ τ := by
      rw [hpow, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      rw [hx]; nlinarith
    calc e τ ≤ 11 / 5 * a * Real.exp (-(V τ + ε τ * (u τ + p τ) / 4)) := h1
      _ ≤ 11 / 5 * a * (Real.exp (-(a / 3)) * Real.exp x * r ^ τ) := by gcongr
      _ = K * Real.exp x * r ^ τ := by rw [hK]; ring
  have hsum := sum_le_sum hterm
  rw [← mul_sum] at hsum
  have hgeom := geom_sum_Ico_le_of_lt_one (m := 1) (n := t) hr0 hr1
  have hxr : Real.exp x * r = 1 := by rw [hr, ← Real.exp_add]; simp
  have hinv := inv_one_sub_exp hxpos
  have hx2 : 1 / x = 2 / (g * a) := by rw [hx]; field_simp
  rw [hx2] at hinv
  have h1r : 0 < 1 - r := by linarith
  calc ∑ τ ∈ Ico 1 t, e τ ≤ K * Real.exp x * ∑ τ ∈ Ico 1 t, r ^ τ := hsum
    _ ≤ K * Real.exp x * (r ^ 1 / (1 - r)) := by gcongr
    _ = K * (1 / (1 - r)) := by rw [pow_one, mul_div_assoc', mul_assoc K, hxr]; ring
    _ ≤ K * (1 + 2 / (g * a)) := by gcongr

end main

section induction

noncomputable def sE (u p V ε : ℕ → ℝ) (τ : ℕ) : ℝ := V τ + ε τ * (u τ + p τ) / 4

noncomputable def ES (e : ℕ → ℝ) (τ : ℕ) : ℝ := ∑ k ∈ Ico 1 τ, e k

noncomputable def F (g a : ℝ) (e : ℕ → ℝ) (τ : ℕ) : ℝ :=
  18 * a / 100 - (4 * g ^ 2 * a + a * Real.exp (-(7 * a / 16))) * τ - 28 / 100 * ES e τ

def Good (g a : ℝ) (u p V e ε : ℕ → ℝ) (τ : ℕ) : Prop :=
  2 ≤ u τ ∧ u τ ≤ 101 * a / 100 ∧ 0 ≤ p τ ∧ p τ ≤ a / 16 ∧
    a / 3 + g * a * ((τ : ℝ) - 1) / 2 ≤ sE u p V ε τ ∧
    (Real.exp (-(a / 3)) ≤ 8 * g ^ 2 → F g a e τ ≤ u τ)

variable (h : Hyp g a ρ κ u p V e cw ε)
include h

lemma ES_bound (t : ℕ) (hall : ∀ τ, 1 ≤ τ → τ < t → Good g a u p V e ε τ) :
    ES e t ≤ 11 / 5 * a * Real.exp (-(a / 3)) * (1 + 2 / (g * a)) :=
  ES_le h t fun τ h1 h2 => (hall τ h1 h2).2.2.2.2.1

lemma ES_coef (t : ℕ) (hall : ∀ τ, 1 ≤ τ → τ < t → Good g a u p V e ε τ) :
    (g ^ 2 + 4 * g / 5) * ES e t ≤ a / 100 := by
  have hb := ES_bound h t hall
  have ha := a_pos h; have hg := h.g_pos; have hg1 := g_le h
  obtain ⟨hE3a, hE3⟩ := E3_small h.a_ge
  have hE3pos := Real.exp_pos (-(a / 3))
  set E3 := Real.exp (-(a / 3))
  have hcoef : g ^ 2 + 4 * g / 5 ≤ 1 / 37 := by nlinarith
  have e1 : (g ^ 2 + 4 * g / 5) * ES e t ≤
      (g ^ 2 + 4 * g / 5) * (11 / 5 * a * E3 * (1 + 2 / (g * a))) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have e2 : (g ^ 2 + 4 * g / 5) * (11 / 5 * a * E3 * (1 + 2 / (g * a))) =
      (g ^ 2 + 4 * g / 5) * (11 / 5 * (a * E3)) + (g + 4 / 5) * (22 / 5) * E3 := by
    field_simp; ring
  have e3 : (g ^ 2 + 4 * g / 5) * (11 / 5 * (a * E3)) ≤ 1 / 37 * (11 / 5 * (1 / 25)) :=
    mul_le_mul hcoef (by linarith) (by positivity) (by norm_num)
  have e4 : (g + 4 / 5) * (22 / 5) * E3 ≤ 1 * (22 / 5) * (1 / 1000) :=
    mul_le_mul (by linarith) hE3 hE3pos.le (by norm_num)
  have := h.a_ge
  linarith

lemma p_bounds (tmax : ℕ) (ht : (tmax : ℝ) * (256 * g ^ 2) ≤ 1) (t : ℕ) (htm : t + 1 ≤ tmax)
    (hall : ∀ τ, 1 ≤ τ → τ ≤ t → Good g a u p V e ε τ) :
    0 ≤ p (t + 1) ∧ p (t + 1) ≤ a / 16 := by
  have hu2 : ∀ k, 1 ≤ k → k < t + 1 → 2 ≤ u k := fun k a b => (hall k a (by omega)).1
  have hpU := p_upper h (t + 1) (by omega)
  have hpL := p_lower h (t + 1) (by omega) hu2
  have hc := ES_coef h (t + 1) fun k a b => hall k a (by omega)
  have ht1 : ((t + 1 : ℕ) : ℝ) - 1 = t := by push_cast; ring
  rw [ht1] at hpU
  have htt : (t : ℝ) + 1 ≤ tmax := by exact_mod_cast htm
  have ha := a_pos h
  have h4 : 4 * g ^ 2 * a * t ≤ a / 64 := by
    have : (t : ℝ) * (256 * g ^ 2) ≤ 1 := by nlinarith [sq_nonneg g]
    nlinarith
  have := h.p_one_le; have := h.p_one_nonneg
  unfold ES at hc
  constructor <;> linarith

lemma sE_bound (t : ℕ) (hall : ∀ τ, 1 ≤ τ → τ ≤ t → Good g a u p V e ε τ)
    (hu0 : 0 ≤ u (t + 1)) (hu : u (t + 1) ≤ 101 * a / 100) (hp0 : 0 ≤ p (t + 1))
    (hp : p (t + 1) ≤ a / 16) :
    a / 3 + g * a * (((t + 1 : ℕ) : ℝ) - 1) / 2 ≤ sE u p V ε (t + 1) := by
  have hu2 : ∀ k, 1 ≤ k → k < t + 1 → 2 ≤ u k := fun k a b => (hall k a (by omega)).1
  have hVL := V_lower h (t + 1) (by omega) hu2
  have hε := eps_mul_le h (t + 1) (u (t + 1) + p (t + 1)) (by linarith)
  have ht1 : ((t + 1 : ℕ) : ℝ) - 1 = t := by push_cast; ring
  rw [ht1] at hVL ⊢
  have := h.V_one; have ha := a_pos h; have hg := h.g_pos
  have : 0 ≤ g * a * t := by positivity
  unfold sE
  nlinarith

lemma sE_ge (τ : ℕ) (hτ : 1 ≤ τ) (hg : Good g a u p V e ε τ) :
    a / 3 ≤ V τ + ε τ * (u τ + p τ) / 4 := by
  have h1 := hg.2.2.2.2.1
  unfold sE at h1
  have : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have : 0 ≤ g * a * ((τ : ℝ) - 1) / 2 := by
    have := h.g_pos; have := a_pos h; apply div_nonneg _ (by norm_num); apply mul_nonneg <;> [positivity; linarith]
  linarith

lemma e_le_small (τ : ℕ) (hτ : 1 ≤ τ) (hg : Good g a u p V e ε τ) : e τ ≤ 11 / 125 := by
  have h1 := e_small h τ (sE_ge h τ hτ hg)
  have := (E3_small h.a_ge).1
  nlinarith

lemma upper_succ (t : ℕ) (ht : 1 ≤ t) (hg : Good g a u p V e ε t) :
    u (t + 1) ≤ 101 * a / 100 := by
  have het := e_le_small h t ht hg
  obtain ⟨hut, -, hpt0, -, -, -⟩ := hg
  have het0 := e_nonneg h t
  have hdp0 := dp_ge h t hut
  have hεt := eps_e_le h t
  have hus := h.u_succ t
  have hlwX : lw (-u t) ≤ 1 := lw_le_one _
  have hlwY0 : 0 ≤ lw (2 * p t + u t) := lw_nonneg _
  have ha := h.a_ge
  have e1 : a * lw (-u t) ≤ a := by nlinarith
  have e2 : 0 ≤ a * lw (2 * p t + u t) := by positivity
  linarith

lemma lower_a (t : ℕ) (ht : 1 ≤ t) (hg : Good g a u p V e ε t) (hcase : u t ≤ a / 2 - p t) :
    19 * a / 100 ≤ u (t + 1) := by
  have het := e_le_small h t ht hg
  obtain ⟨hut, -, hpt0, hpt, -, -⟩ := hg
  have het0 := e_nonneg h t
  have hdp := dp_le h t
  have hεt := eps_e_le h t
  have hus := h.u_succ t
  have hl1 : lw (u t) ≤ 3 / 25 := (lw_anti hut).trans lw_two
  have hl2 : lw (2 * p t + u t) ≤ 3 / 25 := (lw_anti (by linarith)).trans lw_two
  rw [lw_neg] at hus
  have ha := h.a_ge; have hg1 := g_le h; have hg0 := h.g_pos
  have e1 : a * lw (u t) ≤ 3 / 25 * a := by nlinarith
  have e2 : a * lw (2 * p t + u t) ≤ 3 / 25 * a := by nlinarith
  have e3 : 4 * g ^ 2 * a ≤ a / 240 := by have := h.g_small; nlinarith
  have e4 : (g ^ 2 + 4 * g / 5) * e t ≤ e t / 30 := by
    have : g ^ 2 + 4 * g / 5 ≤ 1 / 30 := by nlinarith
    nlinarith
  nlinarith

omit h in
lemma ES_succ2 (s : ℕ) (hs : 1 ≤ s) : ES e (s + 2) = ES e s + e s + e (s + 1) := by
  unfold ES
  rw [show s + 2 = s + 1 + 1 by ring, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]

lemma chain (s : ℕ) (hgs1 : Good g a u p V e ε (s + 1))
    (hcase : a / 2 - p (s + 1) < u (s + 1)) :
    u s + a * lw (u s) - 8 * g ^ 2 * a - 2 * a * Real.exp (-(7 * a / 16)) -
      28 / 100 * (e s + e (s + 1)) ≤ u (s + 2) := by
  have hes0 := e_nonneg h s
  have hes1 := e_nonneg h (s + 1)
  have hεs := eps_e_le h s
  have hεs1 := eps_e_le h (s + 1)
  have hdps := dp_le h s
  have hdps1 := dp_le h (s + 1)
  have htwo := two_step h s
  have hp1 := hgs1.2.2.2.1
  have hp0 := hgs1.2.2.1
  have ha := a_pos h; have hg1 := g_le h; have hg0 := h.g_pos
  have hbig : 7 * a / 16 ≤ u (s + 1) := by linarith
  set E7 := Real.exp (-(7 * a / 16))
  have hlu : lw (u (s + 1)) ≤ E7 :=
    (lw_le_exp _).trans (Real.exp_le_exp.2 (by linarith))
  have hlY : lw (2 * p (s + 1) + u (s + 1)) ≤ E7 := (lw_anti (by linarith)).trans hlu
  have hlYs : 0 ≤ lw (2 * p s + u s) := lw_nonneg _
  have e1 : a * lw (u (s + 1)) ≤ a * E7 := mul_le_mul_of_nonneg_left hlu ha.le
  have e2 : a * lw (2 * p (s + 1) + u (s + 1)) ≤ a * E7 := mul_le_mul_of_nonneg_left hlY ha.le
  have e3 : 0 ≤ a * lw (2 * p s + u s) := mul_nonneg ha.le hlYs
  have hc : g ^ 2 + 4 * g / 5 ≤ 3 / 100 := by nlinarith
  have e4 : (g ^ 2 + 4 * g / 5) * e s ≤ 3 / 100 * e s := mul_le_mul_of_nonneg_right hc hes0
  have e5 : (g ^ 2 + 4 * g / 5) * e (s + 1) ≤ 3 / 100 * e (s + 1) :=
    mul_le_mul_of_nonneg_right hc hes1
  rw [show s + 1 + 1 = s + 2 by ring] at hdps1
  linarith

lemma lower_b_P2 (s : ℕ) (hs : 1 ≤ s) (hgs : Good g a u p V e ε s)
    (hgs1 : Good g a u p V e ε (s + 1)) (hcase : a / 2 - p (s + 1) < u (s + 1))
    (hP : 8 * g ^ 2 * a ≤ 1) : 2 ≤ u (s + 2) := by
  have hch := chain h s hgs1 hcase
  have hes := e_le_small h s hs hgs
  have hes1 := e_le_small h (s + 1) (by omega) hgs1
  have hes0 := e_nonneg h s
  have hes10 := e_nonneg h (s + 1)
  have ha := h.a_ge
  have hl := log_le_add (by linarith : (1 : ℝ) ≤ a) (by linarith [hgs.1] : 0 ≤ u s)
  have hlog : 4.15 ≤ Real.log a := by
    have h2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    have h64 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) ha
    linarith
  have hE := (E3_small ha).1
  have hE7 := E7_le (by linarith : (0 : ℝ) ≤ a)
  have hE7b : 2 * a * Real.exp (-(7 * a / 16)) ≤ 2 / 25 := by nlinarith
  linarith

lemma F_le (τ : ℕ) : F g a e τ ≤ 18 * a / 100 := by
  have ha := a_pos h
  have h1 : 0 ≤ ES e τ := sum_nonneg fun k _ => e_nonneg h k
  have h2 : 0 ≤ (4 * g ^ 2 * a + a * Real.exp (-(7 * a / 16))) * τ := by positivity
  unfold F; linarith

lemma lower_b_P1 (tmax : ℕ) (ht : (tmax : ℝ) * (256 * g ^ 2) ≤ 1) (s : ℕ) (hs : 1 ≤ s)
    (hsm : s + 2 ≤ tmax) (hall : ∀ τ, 1 ≤ τ → τ ≤ s + 1 → Good g a u p V e ε τ)
    (hcase : a / 2 - p (s + 1) < u (s + 1)) (hP : Real.exp (-(a / 3)) ≤ 8 * g ^ 2) :
    2 ≤ u (s + 2) ∧ F g a e (s + 2) ≤ u (s + 2) := by
  have hgs := hall s hs (by omega)
  have hgs1 := hall (s + 1) (by omega) le_rfl
  have hch := chain h s hgs1 hcase
  have hFs := hgs.2.2.2.2.2 hP
  have ha := a_pos h; have hg0 := h.g_pos; have hg1 := g_le h
  have hlws : 0 ≤ a * lw (u s) := mul_nonneg ha.le (lw_nonneg _)
  have hFeq : F g a e (s + 2) = F g a e s - 8 * g ^ 2 * a - 2 * a * Real.exp (-(7 * a / 16)) -
      28 / 100 * (e s + e (s + 1)) := by
    unfold F; rw [ES_succ2 s hs]; push_cast; ring
  have hFle : F g a e (s + 2) ≤ u (s + 2) := by rw [hFeq]; linarith
  refine ⟨?_, hFle⟩
  have hE7a := E7_P1 ha.le hP
  have hES2 := ES_bound h (s + 2) fun τ h1 h2 => hall τ h1 (by omega)
  set E3 := Real.exp (-(a / 3))
  have hE3pos : 0 < E3 := Real.exp_pos _
  have hES3 : 11 / 5 * a * E3 * (1 + 2 / (g * a)) ≤ 2 * a / 100 + 36 / 31 := by
    have e1 : 11 / 5 * a * E3 * (1 + 2 / (g * a)) = 11 / 5 * a * E3 + 22 / 5 * E3 / g := by
      field_simp; ring
    have e2 : 11 / 5 * a * E3 ≤ 11 / 5 * a * (8 * g ^ 2) := by gcongr
    have e3 : 22 / 5 * E3 / g ≤ 22 / 5 * (8 * g ^ 2) / g := by gcongr
    have e4 : 22 / 5 * (8 * g ^ 2) / g = 176 / 5 * g := by field_simp; ring
    have e5 : 11 / 5 * a * (8 * g ^ 2) ≤ 2 * a / 100 := by have := h.g_small; nlinarith
    linarith
  have hn : ((s + 2 : ℕ) : ℝ) ≤ tmax := by exact_mod_cast hsm
  have hn0 : (0 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) := by positivity
  have i1 : 4 * g ^ 2 * a * ((s + 2 : ℕ) : ℝ) ≤ a / 64 := by
    have : ((s + 2 : ℕ) : ℝ) * (256 * g ^ 2) ≤ 1 := le_trans (by gcongr) ht
    nlinarith
  have i2 : a * Real.exp (-(7 * a / 16)) * ((s + 2 : ℕ) : ℝ) ≤ 29 / 256 := by
    have : a * Real.exp (-(7 * a / 16)) * ((s + 2 : ℕ) : ℝ) ≤ 29 * g ^ 2 * tmax := by
      calc a * Real.exp (-(7 * a / 16)) * ((s + 2 : ℕ) : ℝ) ≤ 29 * g ^ 2 * ((s + 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hE7a hn0
        _ ≤ 29 * g ^ 2 * tmax := by gcongr
    nlinarith
  have hF2 : 2 ≤ F g a e (s + 2) := by
    unfold F
    have := h.a_ge
    nlinarith
  linarith

lemma good_one : Good g a u p V e ε 1 := by
  have := h.p_one_le; have := h.p_one_nonneg; have := h.u_one_ge; have := h.u_one_le
  have := h.V_one; have ha := h.a_ge
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, fun _ => ?_⟩
  · have hε1 := eps_mul_le h 1 (u 1 + p 1) (by linarith)
    unfold sE; push_cast; linarith
  · have := F_le h 1; linarith

lemma step_good (tmax : ℕ) (ht : (tmax : ℝ) * (256 * g ^ 2) ≤ 1) (t : ℕ) (ht1 : 1 ≤ t)
    (htm : t + 1 ≤ tmax) (hall : ∀ τ, 1 ≤ τ → τ ≤ t → Good g a u p V e ε τ) :
    Good g a u p V e ε (t + 1) := by
  have hgt := hall t ht1 le_rfl
  have hup := upper_succ h t ht1 hgt
  obtain ⟨hp0, hp1⟩ := p_bounds h tmax ht t htm hall
  have ha := h.a_ge
  have hlow : 2 ≤ u (t + 1) ∧ (Real.exp (-(a / 3)) ≤ 8 * g ^ 2 → F g a e (t + 1) ≤ u (t + 1)) := by
    by_cases hcase : u t ≤ a / 2 - p t
    · have := lower_a h t ht1 hgt hcase
      exact ⟨by linarith, fun _ => by have := F_le h (t + 1); linarith⟩
    · push Not at hcase
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have hs1 : 1 ≤ s := by
        by_contra hs0
        have : s = 0 := by omega
        subst this
        have := h.u_one_le; have := h.p_one_le
        simp at hcase
        linarith
      by_cases hP1 : Real.exp (-(a / 3)) ≤ 8 * g ^ 2
      · have := lower_b_P1 h tmax ht s hs1 htm hall hcase hP1
        exact ⟨this.1, fun _ => this.2⟩
      · have hP2 : 8 * g ^ 2 * a ≤ 1 := by
          by_contra hc
          exact hP1 (coverage ha hc)
        exact ⟨lower_b_P2 h s hs1 (hall s hs1 (by omega)) (hall (s + 1) (by omega) le_rfl)
          hcase hP2, fun hc => absurd hc hP1⟩
  refine ⟨hlow.1, hup, hp0, hp1, sE_bound h t hall (by linarith [hlow.1]) hup hp0 hp1, hlow.2⟩

theorem misclassified (tmax : ℕ) (ht : (tmax : ℝ) * (256 * g ^ 2) ≤ 1) :
    ∀ t, 1 ≤ t → t ≤ tmax → 2 ≤ u t := by
  have key : ∀ t, t ≤ tmax → ∀ τ, 1 ≤ τ → τ ≤ t → Good g a u p V e ε τ := by
    intro t
    induction t with
    | zero => intro _ τ h1 h2; omega
    | succ t ih =>
      intro htm τ h1 h2
      rcases Nat.lt_or_ge τ (t + 1) with hlt | hge
      · exact ih (by omega) τ h1 (by omega)
      obtain rfl : τ = t + 1 := by omega
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · exact good_one h
      · exact step_good h tmax ht t htpos htm (ih (by omega))
  intro t h1 h2
  exact (key t h2 t h1 le_rfl).1

end induction

end LongTails.Proofs.SeparatorConstantStepOscillation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace LongTails.Proofs.BitBudgetJets

@[ext] structure J2 where
  v : ℝ
  d : ℝ
  s : ℝ

namespace J2

def const (c : ℝ) : J2 := ⟨c, 0, 0⟩

def add (a b : J2) : J2 := ⟨a.v + b.v, a.d + b.d, a.s + b.s⟩

def sub (a b : J2) : J2 := ⟨a.v - b.v, a.d - b.d, a.s - b.s⟩

def smul (c : ℝ) (a : J2) : J2 := ⟨c * a.v, c * a.d, c * a.s⟩

def mul (a b : J2) : J2 :=
  ⟨a.v * b.v, a.d * b.v + a.v * b.d, a.s * b.v + 2 * (a.d * b.d) + a.v * b.s⟩

def comp (g g' g'' : ℝ → ℝ) (a : J2) : J2 :=
  ⟨g a.v, g' a.v * a.d, g'' a.v * a.d ^ 2 + g' a.v * a.s⟩

def Valid (j : ℝ → J2) : Prop :=
  (∀ t, HasDerivAt (fun r => (j r).v) (j t).d t) ∧ ∀ t, HasDerivAt (fun r => (j r).d) (j t).s t

lemma valid_const (c : ℝ) : Valid (fun _ => const c) :=
  ⟨fun t => hasDerivAt_const t c, fun t => hasDerivAt_const t 0⟩

lemma Valid.add {j k : ℝ → J2} (hj : Valid j) (hk : Valid k) :
    Valid (fun t => (j t).add (k t)) :=
  ⟨fun t => (hj.1 t).add (hk.1 t), fun t => (hj.2 t).add (hk.2 t)⟩

lemma Valid.sub {j k : ℝ → J2} (hj : Valid j) (hk : Valid k) :
    Valid (fun t => (j t).sub (k t)) :=
  ⟨fun t => (hj.1 t).sub (hk.1 t), fun t => (hj.2 t).sub (hk.2 t)⟩

lemma Valid.smul (c : ℝ) {j : ℝ → J2} (hj : Valid j) : Valid (fun t => (j t).smul c) :=
  ⟨fun t => (hj.1 t).const_mul c, fun t => (hj.2 t).const_mul c⟩

lemma Valid.mul {j k : ℝ → J2} (hj : Valid j) (hk : Valid k) :
    Valid (fun t => (j t).mul (k t)) := by
  refine ⟨fun t => (hj.1 t).mul (hk.1 t), fun t => ?_⟩
  have h : HasDerivAt (fun r => (j r).d * (k r).v + (j r).v * (k r).d)
      ((j t).s * (k t).v + (j t).d * (k t).d + ((j t).d * (k t).d + (j t).v * (k t).s)) t :=
    ((hj.2 t).mul (hk.1 t)).add ((hj.1 t).mul (hk.2 t))
  refine h.congr_deriv ?_
  change _ = (j t).s * (k t).v + 2 * ((j t).d * (k t).d) + (j t).v * (k t).s
  ring

lemma Valid.comp {g g' g'' : ℝ → ℝ} {j : ℝ → J2} (hj : Valid j)
    (hg : ∀ t, HasDerivAt g (g' (j t).v) (j t).v)
    (hg' : ∀ t, HasDerivAt g' (g'' (j t).v) (j t).v) :
    Valid (fun t => (j t).comp g g' g'') := by
  refine ⟨fun t => (hg t).comp t (hj.1 t), fun t => ?_⟩
  have h : HasDerivAt (fun r => g' (j r).v * (j r).d)
      (g'' (j t).v * (j t).d * (j t).d + g' (j t).v * (j t).s) t :=
    ((hg' t).comp t (hj.1 t)).mul (hj.2 t)
  refine h.congr_deriv ?_
  change _ = g'' (j t).v * (j t).d ^ 2 + g' (j t).v * (j t).s
  ring

def mixStep (φ m M : J2) : J2 := m.add (φ.mul (M.sub m))

lemma mixStep_const_one (m M : J2) : mixStep (const 1) m M = M := by
  apply J2.ext <;> simp only [mixStep, J2.add, J2.mul, J2.sub, const] <;> ring

lemma mixStep_const_zero (m M : J2) : mixStep (const 0) m M = m := by
  apply J2.ext <;> simp only [mixStep, J2.add, J2.mul, J2.sub, const] <;> ring

def fsum {κ : Type*} (s : Finset κ) (f : κ → J2) : J2 :=
  ⟨∑ i ∈ s, (f i).v, ∑ i ∈ s, (f i).d, ∑ i ∈ s, (f i).s⟩

lemma valid_fsum {κ : Type*} (s : Finset κ) {f : ℝ → κ → J2}
    (h : ∀ i ∈ s, Valid (fun t => f t i)) : Valid (fun t => fsum s (f t)) :=
  ⟨fun t => HasDerivAt.fun_sum fun i hi => (h i hi).1 t,
    fun t => HasDerivAt.fun_sum fun i hi => (h i hi).2 t⟩

end J2

open J2

structure Stage where
  φ : J2
  m : J2
  a : ℝ

def mix : List Stage → J2 → J2
  | [], fin => fin
  | st :: rest, fin => mixStep st.φ st.m (mix rest fin)

def sqSum : List Stage → ℝ
  | [] => 0
  | st :: rest => st.a ^ 2 + sqSum rest

lemma sqSum_nonneg (l : List Stage) : 0 ≤ sqSum l := by
  induction l with
  | nil => exact le_rfl
  | cons st rest ih => simp only [sqSum]; positivity

structure MixConsts where
  r : ℝ
  ax : ℝ
  δ₁ : ℝ
  α : ℝ
  γ : ℝ
  c : ℝ
  c₂ : ℝ
  Cm : ℝ
  β : ℝ
  Q : ℝ
  hax : 0 ≤ ax
  hδ : 0 ≤ δ₁
  hα : 0 ≤ α
  hγ : 0 ≤ γ
  hc : 0 ≤ c
  hc₂ : 0 ≤ c₂
  hCm : 0 ≤ Cm
  hβ : 0 ≤ β
  hβ2 : 2 * γ ^ 2 + 8 * δ₁ ^ 2 * c ≤ β ^ 2
  hQ : Cm + 1 + 2 * δ₁ * c₂ + 4 * α ^ 2 * c + β ^ 2 * c + γ * (c + 1) ≤ Q

structure StageOk (K : MixConsts) (st : Stage) : Prop where
  a_nonneg : 0 ≤ st.a
  φ_nonneg : 0 ≤ st.φ.v
  φ_le : st.φ.v ≤ 1
  φd : st.φ.d ^ 2 ≤ K.c * (1 - st.φ.v) * st.a ^ 2
  φs : |st.φ.s| ≤ K.c₂ * st.a ^ 2
  mv : |st.m.v - K.r| ≤ K.δ₁
  md : |st.m.d| ≤ K.α * K.ax + K.γ * st.a
  ms : |st.m.s| ≤ K.Cm * (K.ax ^ 2 + st.a ^ 2)

structure FinOk (K : MixConsts) (fin : J2) : Prop where
  fv : |fin.v - K.r| ≤ K.δ₁
  fd : |fin.d| ≤ K.α * K.ax
  fs : |fin.s| ≤ K.Cm * K.ax ^ 2

lemma two_mul_le_of_sq_le {w p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : w ^ 2 ≤ p * q) : 2 * w ≤ p + q := by
  have h1 : (2 * w) ^ 2 ≤ (p + q) ^ 2 := by nlinarith [sq_nonneg (p - q)]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1

lemma mix_cs {P φ a β σ : ℝ} (hP : 0 ≤ P) (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (h : P ^ 2 ≤ (1 - φ) * a ^ 2 * β ^ 2) :
    (P + φ * β * σ) ^ 2 ≤ β ^ 2 * (a ^ 2 + σ ^ 2) := by
  rcases eq_or_lt_of_le hφ1 with h1 | h1
  · subst h1
    have hP0 : P = 0 := by
      have : P ^ 2 ≤ 0 := by simpa using h
      nlinarith
    subst hP0
    nlinarith [mul_nonneg (sq_nonneg β) (sq_nonneg a)]
  · have he : 0 < 1 - φ := by linarith
    have key : (1 - φ) * (P + φ * β * σ) ^ 2 ≤ (1 - φ) * (β ^ 2 * (a ^ 2 + σ ^ 2)) := by
      have h2 := mul_nonneg hφ (sq_nonneg (P - (1 - φ) * β * σ))
      have h3 : 0 ≤ (1 - φ) * (1 - φ) * (β ^ 2 * σ ^ 2) := by positivity
      nlinarith
    exact le_of_mul_le_mul_left key he

lemma step_v {e mv Mv r δ : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hm : |mv - r| ≤ δ)
    (hM : |Mv - r| ≤ δ) : |e * mv + (1 - e) * Mv - r| ≤ δ := by
  have h : e * mv + (1 - e) * Mv - r = e * (mv - r) + (1 - e) * (Mv - r) := by ring
  rw [h]
  calc |e * (mv - r) + (1 - e) * (Mv - r)|
      ≤ |e * (mv - r)| + |(1 - e) * (Mv - r)| := abs_add_le _ _
    _ = e * |mv - r| + (1 - e) * |Mv - r| := by
        rw [abs_mul, abs_mul, abs_of_nonneg he0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - e)]
    _ ≤ e * δ + (1 - e) * δ :=
        add_le_add (mul_le_mul_of_nonneg_left hm he0)
          (mul_le_mul_of_nonneg_left hM (by linarith))
    _ = δ := by ring

lemma step_P {e γ a δ₁ c β w : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hw : w ^ 2 ≤ c * e * a ^ 2) (hβ2 : 2 * γ ^ 2 + 8 * δ₁ ^ 2 * c ≤ β ^ 2) :
    (e * γ * a + 2 * δ₁ * w) ^ 2 ≤ e * a ^ 2 * β ^ 2 := by
  have h1 : (e * γ * a + 2 * δ₁ * w) ^ 2 ≤ 2 * (e * γ * a) ^ 2 + 2 * (2 * δ₁ * w) ^ 2 := by
    nlinarith [sq_nonneg (e * γ * a - 2 * δ₁ * w)]
  have h2 : (e * γ * a) ^ 2 ≤ e * (γ ^ 2 * a ^ 2) := by
    have h : e * e ≤ e * 1 := mul_le_mul_of_nonneg_left he1 he0
    have h3 : 0 ≤ γ ^ 2 * a ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_right h h3
    calc (e * γ * a) ^ 2 = e * e * (γ ^ 2 * a ^ 2) := by ring
      _ ≤ e * 1 * (γ ^ 2 * a ^ 2) := h4
      _ = e * (γ ^ 2 * a ^ 2) := by ring
  have h3 : (2 * δ₁ * w) ^ 2 ≤ 4 * δ₁ ^ 2 * (c * e * a ^ 2) := by
    have h : 0 ≤ 4 * δ₁ ^ 2 := by positivity
    calc (2 * δ₁ * w) ^ 2 = 4 * δ₁ ^ 2 * w ^ 2 := by ring
      _ ≤ 4 * δ₁ ^ 2 * (c * e * a ^ 2) := mul_le_mul_of_nonneg_left hw h
  have h4 : e * a ^ 2 * (2 * γ ^ 2 + 8 * δ₁ ^ 2 * c) ≤ e * a ^ 2 * β ^ 2 :=
    mul_le_mul_of_nonneg_left hβ2 (by positivity)
  calc (e * γ * a + 2 * δ₁ * w) ^ 2 ≤ 2 * (e * γ * a) ^ 2 + 2 * (2 * δ₁ * w) ^ 2 := h1
    _ ≤ 2 * (e * (γ ^ 2 * a ^ 2)) + 2 * (4 * δ₁ ^ 2 * (c * e * a ^ 2)) := by linarith
    _ = e * a ^ 2 * (2 * γ ^ 2 + 8 * δ₁ ^ 2 * c) := by ring
    _ ≤ e * a ^ 2 * β ^ 2 := h4

lemma step_d {e md Md φd Δv a S α ax γ β δ₁ c : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (ha : 0 ≤ a)
    (hS : 0 ≤ S) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ₁)
    (hmd : |md| ≤ α * ax + γ * a) (hMd : |Md| ≤ α * ax + β * Real.sqrt S)
    (hΔ : |Δv| ≤ 2 * δ₁) (hφd : φd ^ 2 ≤ c * e * a ^ 2)
    (hβ2 : 2 * γ ^ 2 + 8 * δ₁ ^ 2 * c ≤ β ^ 2) :
    |e * md + (1 - e) * Md + φd * Δv| ≤ α * ax + β * Real.sqrt (a ^ 2 + S) := by
  have hσ0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  have hσsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
  have hφ0 : (0 : ℝ) ≤ 1 - e := by linarith
  have hw : |φd| ^ 2 ≤ c * e * a ^ 2 := by rw [sq_abs]; exact hφd
  have hP0 : 0 ≤ e * γ * a + 2 * δ₁ * |φd| := by positivity
  have hPsq := step_P he0 he1 hw hβ2
  have hcs := mix_cs (σ := Real.sqrt S) hP0 hφ0 (by linarith)
    (by simpa using hPsq)
  have hstep : e * γ * a + 2 * δ₁ * |φd| + (1 - e) * β * Real.sqrt S ≤
      β * Real.sqrt (a ^ 2 + S) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hσsq] at hcs
    exact hcs
  have h1 : |e * md| ≤ e * (α * ax + γ * a) := by
    rw [abs_mul, abs_of_nonneg he0]; exact mul_le_mul_of_nonneg_left hmd he0
  have h2 : |(1 - e) * Md| ≤ (1 - e) * (α * ax + β * Real.sqrt S) := by
    rw [abs_mul, abs_of_nonneg hφ0]; exact mul_le_mul_of_nonneg_left hMd hφ0
  have h3 : |φd * Δv| ≤ |φd| * (2 * δ₁) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg _)
  have h4 := abs_add_three (e * md) ((1 - e) * Md) (φd * Δv)
  have h5 : e * (α * ax + γ * a) + (1 - e) * (α * ax + β * Real.sqrt S) + |φd| * (2 * δ₁) =
      α * ax + (e * γ * a + 2 * δ₁ * |φd| + (1 - e) * β * Real.sqrt S) := by ring
  linarith

lemma step_cross1 {w e c α ax a : ℝ} (hw0 : 0 ≤ w) (he0 : 0 ≤ e) (hc : 0 ≤ c)
    (hw : w ^ 2 ≤ c * e * a ^ 2) :
    2 * (w * (2 * (α * ax))) ≤ e * ax ^ 2 + 4 * α ^ 2 * c * a ^ 2 := by
  have hα : 0 ≤ |α * ax| := abs_nonneg _
  have h1 : 2 * (w * (2 * |α * ax|)) ≤ e * ax ^ 2 + 4 * α ^ 2 * c * a ^ 2 := by
    apply two_mul_le_of_sq_le (by positivity) (by positivity)
    have h0 : 0 ≤ 4 * α ^ 2 * ax ^ 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left hw h0
    calc (w * (2 * |α * ax|)) ^ 2 = 4 * α ^ 2 * ax ^ 2 * w ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]; ring
      _ ≤ 4 * α ^ 2 * ax ^ 2 * (c * e * a ^ 2) := h2
      _ = e * ax ^ 2 * (4 * α ^ 2 * c * a ^ 2) := by ring
  have h3 : w * (2 * (α * ax)) ≤ w * (2 * |α * ax|) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self (α * ax)]) hw0
  linarith

lemma step_cross2 {w e c β S a : ℝ} (he0 : 0 ≤ e) (hc : 0 ≤ c)
    (hS : 0 ≤ S) (hw : w ^ 2 ≤ c * e * a ^ 2) :
    2 * (w * (β * Real.sqrt S)) ≤ e * S + β ^ 2 * c * a ^ 2 := by
  apply two_mul_le_of_sq_le (by positivity) (by positivity)
  have h0 : 0 ≤ β ^ 2 * S := by positivity
  have h2 := mul_le_mul_of_nonneg_left hw h0
  calc (w * (β * Real.sqrt S)) ^ 2 = β ^ 2 * (Real.sqrt S) ^ 2 * w ^ 2 := by ring
    _ = β ^ 2 * S * w ^ 2 := by rw [Real.sq_sqrt hS]
    _ ≤ β ^ 2 * S * (c * e * a ^ 2) := h2
    _ = e * S * (β ^ 2 * c * a ^ 2) := by ring

lemma step_cross3 {w e c γ a : ℝ} (he1 : e ≤ 1) (hc : 0 ≤ c) (hγ : 0 ≤ γ)
    (hw : w ^ 2 ≤ c * e * a ^ 2) :
    2 * (w * (γ * a)) ≤ γ * (c + 1) * a ^ 2 := by
  have h0 : w ^ 2 ≤ c * a ^ 2 := by
    have h : c * e * a ^ 2 ≤ c * 1 * a ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he1 hc) (sq_nonneg _)
    linarith
  have h1 : 2 * (w * a) ≤ w ^ 2 + a ^ 2 := by nlinarith [sq_nonneg (w - a)]
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h0 le_rfl)) hγ
  calc 2 * (w * (γ * a)) = γ * (2 * (w * a)) := by ring
    _ ≤ γ * (c * a ^ 2 + a ^ 2) := h2
    _ = γ * (c + 1) * a ^ 2 := by ring

lemma step_final {e Cm Q k X Y Z : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hCm : 0 ≤ Cm)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hQ : Cm + 1 + k ≤ Q) (hk : 0 ≤ k) :
    e * (Cm * (X + Y)) + (1 - e) * (Q * (X + Z)) + k * Y + e * X + e * Z ≤ Q * (X + (Y + Z)) := by
  have n1 : 0 ≤ X * e * (Q - Cm - 1) := mul_nonneg (mul_nonneg hX he0) (by linarith)
  have n2 : 0 ≤ Y * (Q - e * Cm - k) := by
    apply mul_nonneg hY
    have : e * Cm ≤ 1 * Cm := mul_le_mul_of_nonneg_right he1 hCm
    linarith
  have n3 : 0 ≤ Z * e * (Q - 1) := mul_nonneg (mul_nonneg hZ he0) (by linarith)
  have id : Q * (X + (Y + Z)) - (e * (Cm * (X + Y)) + (1 - e) * (Q * (X + Z)) + k * Y + e * X +
      e * Z) = X * e * (Q - Cm - 1) + Y * (Q - e * Cm - k) + Z * e * (Q - 1) := by ring
  linarith

lemma step_s {e ms Ms φs φd Δv Δd a S α ax γ β δ₁ c c₂ Cm Q : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hS : 0 ≤ S) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ₁) (hc : 0 ≤ c)
    (hc₂ : 0 ≤ c₂) (hCm : 0 ≤ Cm)
    (hms : |ms| ≤ Cm * (ax ^ 2 + a ^ 2)) (hMs : |Ms| ≤ Q * (ax ^ 2 + S))
    (hφs : |φs| ≤ c₂ * a ^ 2) (hΔv : |Δv| ≤ 2 * δ₁)
    (hΔd : |Δd| ≤ 2 * (α * ax) + β * Real.sqrt S + γ * a)
    (hφd : φd ^ 2 ≤ c * e * a ^ 2)
    (hQ : Cm + 1 + 2 * δ₁ * c₂ + 4 * α ^ 2 * c + β ^ 2 * c + γ * (c + 1) ≤ Q) :
    |e * ms + (1 - e) * Ms + φs * Δv + 2 * (φd * Δd)| ≤ Q * (ax ^ 2 + (a ^ 2 + S)) := by
  have hφ0 : (0 : ℝ) ≤ 1 - e := by linarith
  have hw : |φd| ^ 2 ≤ c * e * a ^ 2 := by rw [sq_abs]; exact hφd
  have hw0 : 0 ≤ |φd| := abs_nonneg _
  have t1 := step_cross1 (α := α) (ax := ax) hw0 he0 hc hw
  have t2 := step_cross2 (β := β) he0 hc hS hw
  have t3 := step_cross3 he1 hc hγ hw
  have b1 : |e * ms| ≤ e * (Cm * (ax ^ 2 + a ^ 2)) := by
    rw [abs_mul, abs_of_nonneg he0]; exact mul_le_mul_of_nonneg_left hms he0
  have b2 : |(1 - e) * Ms| ≤ (1 - e) * (Q * (ax ^ 2 + S)) := by
    rw [abs_mul, abs_of_nonneg hφ0]; exact mul_le_mul_of_nonneg_left hMs hφ0
  have b3 : |φs * Δv| ≤ c₂ * a ^ 2 * (2 * δ₁) := by
    rw [abs_mul]
    exact mul_le_mul hφs hΔv (abs_nonneg _) (by positivity)
  have b4 : |2 * (φd * Δd)| ≤ 2 * (|φd| * (2 * (α * ax) + β * Real.sqrt S + γ * a)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔd hw0) (by norm_num)
  have b5 : |e * ms + (1 - e) * Ms + φs * Δv + 2 * (φd * Δd)| ≤
      |e * ms| + |(1 - e) * Ms| + |φs * Δv| + |2 * (φd * Δd)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_three _ _ _) le_rfl)
  have hk0 : 0 ≤ 2 * δ₁ * c₂ + 4 * α ^ 2 * c + β ^ 2 * c + γ * (c + 1) := by positivity
  have fin := step_final (e := e) (Cm := Cm) (Q := Q)
    (k := 2 * δ₁ * c₂ + 4 * α ^ 2 * c + β ^ 2 * c + γ * (c + 1)) (X := ax ^ 2) (Y := a ^ 2)
    (Z := S) he0 he1 hCm (sq_nonneg _) (sq_nonneg _) hS (by linarith) hk0
  have expand : 2 * (|φd| * (2 * (α * ax) + β * Real.sqrt S + γ * a)) =
      2 * (|φd| * (2 * (α * ax))) + 2 * (|φd| * (β * Real.sqrt S)) +
        2 * (|φd| * (γ * a)) := by ring
  have e2 : (2 * δ₁ * c₂ + 4 * α ^ 2 * c + β ^ 2 * c + γ * (c + 1)) * a ^ 2 =
      c₂ * a ^ 2 * (2 * δ₁) + 4 * α ^ 2 * c * a ^ 2 + β ^ 2 * c * a ^ 2 +
        γ * (c + 1) * a ^ 2 := by ring
  linarith

theorem mix_bound (K : MixConsts) (l : List Stage) (fin : J2)
    (hl : ∀ st ∈ l, StageOk K st) (hf : FinOk K fin) :
    |(mix l fin).v - K.r| ≤ K.δ₁ ∧
    |(mix l fin).d| ≤ K.α * K.ax + K.β * Real.sqrt (sqSum l) ∧
    |(mix l fin).s| ≤ K.Q * (K.ax ^ 2 + sqSum l) := by
  have hQ1 : K.Cm ≤ K.Q := by
    have h1 := K.hQ
    have h2 := K.hδ
    have h3 := K.hc₂
    have h4 := K.hα
    have h5 := K.hc
    have h6 := K.hγ
    have : 0 ≤ 2 * K.δ₁ * K.c₂ + 4 * K.α ^ 2 * K.c + K.β ^ 2 * K.c + K.γ * (K.c + 1) := by
      positivity
    linarith
  induction l with
  | nil =>
    refine ⟨hf.fv, ?_, ?_⟩
    · simpa [mix, sqSum] using hf.fd
    · have h1 : K.Cm * K.ax ^ 2 ≤ K.Q * K.ax ^ 2 :=
        mul_le_mul_of_nonneg_right hQ1 (sq_nonneg _)
      simpa [mix, sqSum] using hf.fs.trans h1
  | cons st rest ih =>
    obtain ⟨ihv, ihd, ihs⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
    obtain ⟨ha, hφ0, hφ1, hφd, hφs, hmv, hmd, hms⟩ := hl st List.mem_cons_self
    have hS0 : 0 ≤ sqSum rest := sqSum_nonneg rest
    have he0 : 0 ≤ 1 - st.φ.v := by linarith
    have he1 : 1 - st.φ.v ≤ 1 := by linarith
    have hv : (mix (st :: rest) fin).v =
        (1 - st.φ.v) * st.m.v + (1 - (1 - st.φ.v)) * (mix rest fin).v := by
      simp only [mix, mixStep, J2.add, J2.mul, J2.sub]; ring
    have hd : (mix (st :: rest) fin).d =
        (1 - st.φ.v) * st.m.d + (1 - (1 - st.φ.v)) * (mix rest fin).d +
          st.φ.d * ((mix rest fin).v - st.m.v) := by
      simp only [mix, mixStep, J2.add, J2.mul, J2.sub]; ring
    have hs : (mix (st :: rest) fin).s =
        (1 - st.φ.v) * st.m.s + (1 - (1 - st.φ.v)) * (mix rest fin).s +
          st.φ.s * ((mix rest fin).v - st.m.v) +
          2 * (st.φ.d * ((mix rest fin).d - st.m.d)) := by
      simp only [mix, mixStep, J2.add, J2.mul, J2.sub]; ring
    have hΔv : |(mix rest fin).v - st.m.v| ≤ 2 * K.δ₁ := by
      have h : (mix rest fin).v - st.m.v = ((mix rest fin).v - K.r) - (st.m.v - K.r) := by ring
      rw [h]
      exact (abs_sub _ _).trans (by linarith)
    have hΔd : |(mix rest fin).d - st.m.d| ≤
        2 * (K.α * K.ax) + K.β * Real.sqrt (sqSum rest) + K.γ * st.a := by
      have := abs_sub (mix rest fin).d st.m.d
      linarith
    have hφd' : st.φ.d ^ 2 ≤ K.c * (1 - st.φ.v) * st.a ^ 2 := hφd
    refine ⟨?_, ?_, ?_⟩
    · rw [hv]
      exact step_v he0 he1 hmv ihv
    · rw [hd]
      exact step_d he0 he1 ha hS0 K.hγ K.hβ K.hδ hmd ihd hΔv hφd' K.hβ2
    · rw [hs]
      exact step_s he0 he1 hS0 K.hγ K.hδ K.hc K.hc₂ K.hCm hms ihs hφs hΔv hΔd hφd' K.hQ

def mixFrom (st : ℕ → Stage) (fin : J2) : ℕ → ℕ → J2
  | 0, _ => fin
  | n + 1, k => mixStep (st k).φ (st k).m (mixFrom st fin n (k + 1))

lemma mixFrom_eq_mix (st : ℕ → Stage) (fin : J2) :
    ∀ n k, mixFrom st fin n k = mix ((List.range' k n).map st) fin
  | 0, _ => rfl
  | n + 1, k => by
    rw [mixFrom, mixFrom_eq_mix st fin n (k + 1), List.range'_succ, List.map_cons, mix]

lemma sqSum_map_range' (st : ℕ → Stage) :
    ∀ n k, sqSum ((List.range' k n).map st) = ∑ i ∈ Finset.range n, (st (k + i)).a ^ 2
  | 0, _ => by simp [sqSum]
  | n + 1, k => by
    rw [List.range'_succ, List.map_cons, sqSum, sqSum_map_range' st n (k + 1),
      Finset.sum_range_succ', add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [show k + 1 + i = k + (i + 1) by omega]

theorem mixFrom_bound (K : MixConsts) (st : ℕ → Stage) (fin : J2) (n k : ℕ)
    (hl : ∀ i, k ≤ i → i < k + n → StageOk K (st i)) (hf : FinOk K fin) :
    |(mixFrom st fin n k).v - K.r| ≤ K.δ₁ ∧
    |(mixFrom st fin n k).d| ≤
      K.α * K.ax + K.β * Real.sqrt (∑ i ∈ Finset.range n, (st (k + i)).a ^ 2) ∧
    |(mixFrom st fin n k).s| ≤ K.Q * (K.ax ^ 2 + ∑ i ∈ Finset.range n, (st (k + i)).a ^ 2) := by
  rw [mixFrom_eq_mix, ← sqSum_map_range']
  refine mix_bound K _ fin (fun s hs => ?_) hf
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_range'_1] at hi
  exact hl i hi.1 hi.2

lemma mixFrom_valid {st : ℝ → ℕ → Stage} {fin : ℝ → J2}
    (hφ : ∀ j, Valid (fun t => (st t j).φ)) (hm : ∀ j, Valid (fun t => (st t j).m))
    (hf : Valid fin) : ∀ n k, Valid (fun t => mixFrom (st t) (fin t) n k)
  | 0, _ => hf
  | n + 1, k => (hm k).add ((hφ k).mul ((mixFrom_valid hφ hm hf n (k + 1)).sub (hm k)))

lemma mixFrom_skip (st : ℕ → Stage) (fin : J2) (j : ℕ) :
    ∀ n k, k ≤ j → j ≤ k + n → (∀ i, k ≤ i → i < j → (st i).φ = const 1) →
      mixFrom st fin n k = mixFrom st fin (k + n - j) j
  | 0, k, h1, h2, _ => by
    have : j = k := by omega
    subst this
    simp
  | n + 1, k, h1, h2, h => by
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      simp
    · rw [mixFrom, h k le_rfl e, mixStep_const_one,
        mixFrom_skip st fin j n (k + 1) e (by omega) (fun i hi => h i (by omega))]
      congr 1
      omega

lemma mixFrom_congr {st st' : ℕ → Stage} (fin : J2) :
    ∀ n k, (∀ i, k ≤ i → st i = st' i) → mixFrom st fin n k = mixFrom st' fin n k
  | 0, _, _ => rfl
  | n + 1, k, h => by
    rw [mixFrom, mixFrom, h k le_rfl, mixFrom_congr fin n (k + 1) (fun i hi => h i (by omega))]

lemma mixFrom_congr_cut {st st' : ℕ → Stage} (fin : J2) (j : ℕ)
    (h : ∀ i, i ≠ j → st i = st' i) (h0 : (st (j - 1)).φ = const 0) :
    ∀ n k, k < j → mixFrom st fin n k = mixFrom st' fin n k
  | 0, _, _ => rfl
  | n + 1, k, hk => by
    rw [mixFrom, mixFrom, ← h k (by omega)]
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hk) with e | e
    · have e' : k = j - 1 := by omega
      rw [e', h0, mixStep_const_zero, mixStep_const_zero]
    · rw [mixFrom_congr_cut fin j h h0 n (k + 1) e]

lemma mixFrom_v_congr {st st' : ℕ → Stage} {fin fin' : J2}
    (h : ∀ i, (st i).φ.v = (st' i).φ.v ∧ (st i).m.v = (st' i).m.v) (hf : fin.v = fin'.v) :
    ∀ n k, (mixFrom st fin n k).v = (mixFrom st' fin' n k).v
  | 0, _ => hf
  | n + 1, k => by
    simp only [mixFrom, mixStep, J2.add, J2.mul, J2.sub]
    rw [(h k).1, (h k).2, mixFrom_v_congr h hf n (k + 1)]

lemma mixFrom_d_zero {st : ℕ → Stage} {fin : J2} (hf : fin.d = 0) :
    ∀ n k, (∀ i, k ≤ i → (st i).φ.d = 0 ∧ (st i).m.d = 0) → (mixFrom st fin n k).d = 0
  | 0, _, _ => hf
  | n + 1, k, h => by
    simp only [mixFrom, mixStep, J2.add, J2.mul, J2.sub]
    rw [(h k le_rfl).1, (h k le_rfl).2, mixFrom_d_zero hf n (k + 1) (fun i hi => h i (by omega))]
    ring

end LongTails.Proofs.BitBudgetJets

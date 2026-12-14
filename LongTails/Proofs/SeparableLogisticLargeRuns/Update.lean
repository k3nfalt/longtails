import LongTails.Proofs.SeparableLogisticPairRuns.Scalar
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace LongTails.Proofs.SeparableLogisticLargeRuns

open Real Set SeparableLogisticPairRuns

lemma wt_hasDeriv (x : ℝ) : HasDerivAt wt (-(wt x * (1 - wt x))) x := by
  have d : HasDerivAt (fun y => (1 + exp y)⁻¹) (-(exp x) / (1 + exp x)^2) x :=
    ((hasDerivAt_exp x).const_add 1).inv (by positivity)
  have e : wt = fun y => (1 + exp y)⁻¹ := by funext y; simp [wt]
  rw [e]
  convert d using 1
  have := exp_pos x
  field_simp
  ring

lemma wt_slope {x y : ℝ} (h : x < y) :
    ∃ z ∈ Ioo x y, wt x - wt y = wt z * (1 - wt z) * (y - x) := by
  obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope wt _ h
    (fun t _ => (wt_hasDeriv t).continuousAt.continuousWithinAt) (fun t _ => wt_hasDeriv t)
  refine ⟨z, hz, ?_⟩
  rw [eq_div_iff (by linarith)] at e
  linarith

lemma wt_close {e x y : ℝ} (h : (e ≤ x ∧ e ≤ y) ∨ (x ≤ -e ∧ y ≤ -e)) :
    |wt x - wt y| ≤ exp (-e) * |x - y| := by
  wlog o : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this (by tauto) (by linarith)
  rcases o.eq_or_lt with rfl | o
  · simp
  obtain ⟨z, ⟨z0, z1⟩, s⟩ := wt_slope o
  have a := wt_pos z
  have b := wt_lt_one z
  have c : wt z * (1 - wt z) ≤ exp (-e) := by
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · have := (wt_le_exp z).trans (exp_le_exp.mpr (by linarith : -z ≤ -e))
      nlinarith
    · have := (wt_le_exp (-z)).trans (exp_le_exp.mpr (by linarith : -(-z) ≤ -e))
      rw [← wt_compl] at this
      nlinarith
  rw [s, abs_of_nonneg (mul_nonneg (mul_nonneg a.le (by linarith)) (by linarith)),
    abs_sub_comm, abs_of_pos (by linarith)]
  exact mul_le_mul_of_nonneg_right c (by linarith)

lemma wt_spread {m x y : ℝ} (m0 : 0 ≤ m) (hx : wt x ∈ Icc m (1 - m)) (hy : wt y ∈ Icc m (1 - m)) :
    m * (1 - m) * |x - y| ≤ |wt x - wt y| := by
  wlog o : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm (wt x)]
    exact this hy hx (by linarith)
  rcases o.eq_or_lt with rfl | o
  · simp
  obtain ⟨z, ⟨z0, z1⟩, s⟩ := wt_slope o
  have a := (hy.1).trans (wt_anti z1.le)
  have b := (wt_anti z0.le).trans hx.2
  have c : m * (1 - m) ≤ wt z * (1 - wt z) := by nlinarith
  rw [s, abs_of_nonneg (mul_nonneg ((mul_nonneg m0 (by linarith)).trans c) (by linarith)),
    abs_sub_comm, abs_of_pos (by linarith)]
  exact mul_le_mul_of_nonneg_right c (by linarith)

structure Par where
  B : ℝ
  δ : ℝ
  μ : ℝ
  s : ℝ
  ν : ℝ
  B_pos : 0 < B
  δ_pos : 0 < δ
  δ_le : δ ≤ 1/10^20
  μ_pos : 0 < μ
  μ_le : μ ≤ 1/10^20
  s_pos : 0 < s
  s_le : s ≤ 1/10^20
  sat : exp (-(B * (δ / 10^4))) ≤ ν
  steep : B * ν ≤ 1/10^20
  tiny : ν ≤ δ^2 / 10^10
  heat : 10^7 ≤ B * δ
  narrow : exp (B * (δ / 10^5)) ≥ 100 / δ

structure St where
  v : ℝ
  Z : ℝ
  h : ℝ

namespace Par

variable (F : Par) (θ : ℝ) (w : St)

def x : ℝ := (2 - F.δ) * w.Z - (1 - F.δ) * w.v
def y : ℝ := w.h - (3 - F.μ) * F.x w - (3 - F.μ - θ) * w.v
def S : ℝ := (7 - 2 * F.μ - θ)^2 * F.s
noncomputable def p : ℝ := wt (F.B * F.x w)
noncomputable def q : ℝ := wt (F.B * w.v)
noncomputable def r : ℝ := wt (F.B * F.y θ w)
noncomputable def next : St :=
  ⟨w.v + F.q w - (1 - F.δ) * F.p w + (θ - F.δ * (3 - F.μ)) * F.r θ w,
    w.Z + F.δ * (F.p w - (3 - F.μ) * F.r θ w), w.h + F.S θ * F.r θ w⟩

abbrev Range : Set ℝ := Icc (2/3 + 12/10 * F.δ) (2/3 + 15/10 * F.δ)

variable {F θ w}

lemma ν_pos : 0 < F.ν := (exp_pos _).trans_le F.sat

lemma ν_le : F.ν ≤ 1/10^50 := by
  have a := F.δ_pos
  have b := F.δ_le
  have c : F.δ^2 ≤ (1/10^20)^2 := pow_le_pow_left₀ a.le b 2
  have := F.tiny
  norm_num at *
  linarith

lemma ν_δ : F.ν ≤ F.δ / 10^30 := by
  have := F.tiny
  nlinarith [F.δ_pos, F.δ_le]

lemma θ_mem (h : θ ∈ F.Range) : θ ∈ Icc (66/100 : ℝ) (67/100) := by
  have a := F.δ_pos
  have b := F.δ_le
  have c := h.1
  have d := h.2
  constructor <;> norm_num at * <;> linarith

lemma S_mem (h : θ ∈ F.Range) : F.S θ ∈ Icc (39 * F.s) (41 * F.s) := by
  obtain ⟨a, b⟩ := θ_mem h
  have m0 := F.μ_pos
  have m1 := F.μ_le
  have c : 39 ≤ (7 - 2 * F.μ - θ)^2 ∧ (7 - 2 * F.μ - θ)^2 ≤ 41 := by
    norm_num at m1
    constructor <;> nlinarith
  exact ⟨mul_le_mul_of_nonneg_right c.1 F.s_pos.le, mul_le_mul_of_nonneg_right c.2 F.s_pos.le⟩

lemma S_diff {θ' : ℝ} (h : θ ∈ F.Range) (h' : θ' ∈ F.Range) :
    |F.S θ - F.S θ'| ≤ |θ - θ'| / 10^10 := by
  obtain ⟨a, b⟩ := θ_mem h
  obtain ⟨a', b'⟩ := θ_mem h'
  have m0 := F.μ_pos
  have m1 := F.μ_le
  have s0 := F.s_pos
  have s1 := F.s_le
  have e : F.S θ - F.S θ' = -((14 - 4 * F.μ - θ - θ') * F.s) * (θ - θ') := by unfold S; ring
  rw [e, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num at m1; linarith) s0.le)]
  have : (14 - 4 * F.μ - θ - θ') * F.s ≤ 1/10^10 := by
    calc
      _ ≤ 14 * (1/10^20) := mul_le_mul (by linarith) s1 s0.le (by norm_num)
      _ ≤ _ := by norm_num
  calc
    _ ≤ 1/10^10 * |θ - θ'| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
    _ = _ := by ring

lemma cold {a : ℝ} (h : F.δ / 10^4 ≤ a) : |wt (F.B * a) - 0| ≤ F.ν := by
  rw [sub_zero, abs_of_pos (wt_pos _)]
  exact (wt_le_exp _).trans ((exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left h F.B_pos.le))).trans F.sat)

lemma hot {a : ℝ} (h : a ≤ -(F.δ / 10^4)) : |wt (F.B * a) - 1| ≤ F.ν := by
  have t := cold (F := F) (a := -a) (by linarith)
  rw [sub_zero, mul_neg, ← wt_compl, abs_of_pos (by linarith [wt_lt_one (F.B * a)])] at t
  rw [abs_sub_comm, abs_of_pos (by linarith [wt_lt_one (F.B * a)])]
  exact t

lemma same {a b : ℝ} (h : (F.δ / 10^4 ≤ a ∧ F.δ / 10^4 ≤ b) ∨
    (a ≤ -(F.δ / 10^4) ∧ b ≤ -(F.δ / 10^4))) :
    |wt (F.B * a) - wt (F.B * b)| ≤ 1/10^20 * |a - b| := by
  have B0 := F.B_pos
  have t := wt_close (e := F.B * (F.δ / 10^4)) (x := F.B * a) (y := F.B * b) (by
    rcases h with ⟨c, d⟩ | ⟨c, d⟩
    · exact Or.inl ⟨mul_le_mul_of_nonneg_left c B0.le, mul_le_mul_of_nonneg_left d B0.le⟩
    · refine Or.inr ⟨?_, ?_⟩ <;> rw [← mul_neg] <;> exact mul_le_mul_of_nonneg_left ‹_› B0.le)
  rw [← mul_sub, abs_mul, abs_of_pos B0] at t
  calc
    _ ≤ F.ν * (F.B * |a - b|) := t.trans (mul_le_mul_of_nonneg_right F.sat (by positivity))
    _ = F.B * F.ν * |a - b| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right F.steep (abs_nonneg _)

lemma tested_small {a : ℝ} (h : wt (F.B * a) ∈ Icc (F.δ / 100) (1 - F.δ / 100)) :
    |a| ≤ F.δ / 10^5 := by
  have d := F.δ_pos
  have key {b : ℝ} (hb : F.δ / 100 ≤ wt (F.B * b)) : b ≤ F.δ / 10^5 := by
    by_contra! bad
    have l := mul_lt_mul_of_pos_left bad F.B_pos
    have e := exp_lt_exp.mpr l
    have n := F.narrow
    have u : wt (F.B * b) < F.δ / 100 := by
      unfold wt
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have := (div_le_iff₀ d).mp (n.le.trans e.le)
      nlinarith
    linarith
  rw [abs_le]
  refine ⟨?_, key h.1⟩
  have := key (b := -a) (by rw [mul_neg, ← wt_compl]; linarith [h.2])
  linarith

lemma tested_spread {a b : ℝ} (ha : wt (F.B * a) ∈ Icc (F.δ / 100) (1 - F.δ / 100))
    (hb : wt (F.B * b) ∈ Icc (F.δ / 100) (1 - F.δ / 100)) :
    10^4 * |a - b| ≤ |wt (F.B * a) - wt (F.B * b)| := by
  have d := F.δ_pos
  have d1 := F.δ_le
  have B0 := F.B_pos
  have t := wt_spread (by positivity) ha hb
  rw [← mul_sub, abs_mul, abs_of_pos B0] at t
  refine le_trans ?_ t
  have : 10^4 ≤ F.δ / 100 * (1 - F.δ / 100) * F.B := by
    have h := F.heat
    norm_num at d1
    nlinarith [mul_pos B0 d]
  calc
    _ ≤ F.δ / 100 * (1 - F.δ / 100) * F.B * |a - b| :=
      mul_le_mul_of_nonneg_right this (abs_nonneg _)
    _ = _ := by ring

structure Value (F : Par) (θ : ℝ) (w w' : St) (P Q R : ℝ) : Prop where
  v : |w'.v - (w.v + Q - (1 - F.δ) * P + (θ - F.δ * (3 - F.μ)) * R)| ≤ 3 * F.ν
  Z : |w'.Z - (w.Z + F.δ * (P - (3 - F.μ) * R))| ≤ 4 * F.δ * F.ν
  h : |w'.h - (w.h + F.S θ * R)| ≤ F.S θ * F.ν

lemma value (hθ : θ ∈ F.Range) {P Q R : ℝ} (hp : |F.p w - P| ≤ F.ν) (hq : |F.q w - Q| ≤ F.ν)
    (hr : |F.r θ w - R| ≤ F.ν) : Value F θ w (F.next θ w) P Q R := by
  obtain ⟨a, b⟩ := θ_mem hθ
  have d0 := F.δ_pos
  have d1 := F.δ_le
  have m0 := F.μ_pos
  have m1 := F.μ_le
  have n0 := F.ν_pos
  have S0 := (S_mem hθ).1
  have s0 := F.s_pos
  norm_num at d1 m1
  constructor
  · rw [show (F.next θ w).v - (w.v + Q - (1 - F.δ) * P + (θ - F.δ * (3 - F.μ)) * R) =
      (F.q w - Q) - (1 - F.δ) * (F.p w - P) + (θ - F.δ * (3 - F.μ)) * (F.r θ w - R) by
      unfold next; ring]
    have c1 : |(1 - F.δ) * (F.p w - P)| ≤ F.ν := by
      rw [abs_mul, abs_of_pos (by linarith)]
      nlinarith [abs_nonneg (F.p w - P)]
    have c2 : |(θ - F.δ * (3 - F.μ)) * (F.r θ w - R)| ≤ F.ν := by
      rw [abs_mul, abs_of_pos (by nlinarith)]
      exact (mul_le_mul (by nlinarith [mul_pos d0 m0] : _ ≤ (1:ℝ)) hr (abs_nonneg _)
        (by norm_num)).trans_eq (one_mul _)
    rw [abs_le] at *
    constructor <;> linarith
  · rw [show (F.next θ w).Z - (w.Z + F.δ * (P - (3 - F.μ) * R)) =
      F.δ * ((F.p w - P) - (3 - F.μ) * (F.r θ w - R)) by unfold next; ring, abs_mul,
      abs_of_pos d0, mul_comm 4, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ d0.le
    have c : |(3 - F.μ) * (F.r θ w - R)| ≤ 3 * F.ν := by
      rw [abs_mul, abs_of_pos (by linarith)]
      nlinarith [abs_nonneg (F.r θ w - R)]
    rw [abs_le] at *
    constructor <;> linarith
  · rw [show (F.next θ w).h - (w.h + F.S θ * R) = F.S θ * (F.r θ w - R) by
      unfold next; ring, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left hr (by linarith)

structure Close (K θ θ' : ℝ) (w w' : St) : Prop where
  v : |w.v - w'.v| ≤ K
  Z : |w.Z - w'.Z| ≤ K
  h : |w.h - w'.h| ≤ K
  θ : |θ - θ'| ≤ K

structure Diff (F : Par) (K θ θ' : ℝ) (w w' z z' : St) (P Q R : ℝ) : Prop where
  v : |(z.v - z'.v) - ((w.v - w'.v) + Q - (1 - F.δ) * P + R * (θ - θ'))| ≤ K / 10^9
  Z : |(z.Z - z'.Z) - ((w.Z - w'.Z) + F.δ * P)| ≤ F.δ * (K / 10^9)
  h : |(z.h - z'.h) - (w.h - w'.h)| ≤ K / 10^9

lemma Close.scores {K θ' : ℝ} {w' : St} (hθ : θ ∈ F.Range)
    (C : Close K θ θ' w w') (small : |w'.v| ≤ 2) :
    |F.x w - F.x w'| ≤ 3 * K ∧ |F.y θ w - F.y θ' w'| ≤ 15 * K := by
  obtain ⟨a, b⟩ := θ_mem hθ
  have d0 := F.δ_pos
  have d1 := F.δ_le
  have m0 := F.μ_pos
  have m1 := F.μ_le
  norm_num at d1 m1
  obtain ⟨cv, cZ, ch, cθ⟩ := C
  have K0 := (abs_nonneg _).trans cv
  have hx : |F.x w - F.x w'| ≤ 3 * K := by
    rw [show F.x w - F.x w' = (2 - F.δ) * (w.Z - w'.Z) - (1 - F.δ) * (w.v - w'.v) by
      unfold x; ring]
    have e1 : |(2 - F.δ) * (w.Z - w'.Z)| ≤ 2 * K := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact mul_le_mul (by linarith) cZ (abs_nonneg _) (by norm_num)
    have e2 : |(1 - F.δ) * (w.v - w'.v)| ≤ 1 * K := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact mul_le_mul (by linarith) cv (abs_nonneg _) (by norm_num)
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨hx, ?_⟩
  rw [show F.y θ w - F.y θ' w' = (w.h - w'.h) - (3 - F.μ) * (F.x w - F.x w') -
    (3 - F.μ - θ) * (w.v - w'.v) + (θ - θ') * w'.v by unfold y; ring]
  have e1 : |(3 - F.μ) * (F.x w - F.x w')| ≤ 3 * (3 * K) := by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul (by linarith) hx (abs_nonneg _) (by norm_num)
  have e2 : |(3 - F.μ - θ) * (w.v - w'.v)| ≤ 3 * K := by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul (by linarith) cv (abs_nonneg _) (by norm_num)
  have e3 : |(θ - θ') * w'.v| ≤ K * 2 := by
    rw [abs_mul]
    exact mul_le_mul cθ small (abs_nonneg _) K0
  rw [abs_le] at *
  constructor <;> linarith

lemma diff {K θ' : ℝ} {w' : St} (hθ : θ ∈ F.Range) (hθ' : θ' ∈ F.Range)
    (C : Close K θ θ' w w') {P Q R : ℝ}
    (hp : |F.p w - F.p w' - P| ≤ K / 10^18) (hq : |F.q w - F.q w' - Q| ≤ K / 10^18)
    (hr : |F.r θ w - F.r θ' w'| ≤ K / 10^18) (hR : |F.r θ' w' - R| ≤ F.ν) :
    Diff F K θ θ' w w' (F.next θ w) (F.next θ' w') P Q R := by
  obtain ⟨a, b⟩ := θ_mem hθ
  have d0 := F.δ_pos
  have d1 := F.δ_le
  have m0 := F.μ_pos
  have m1 := F.μ_le
  have n1 := F.ν_le
  have K0 := (abs_nonneg _).trans C.v
  norm_num at d1 m1 n1
  constructor
  · rw [show ((F.next θ w).v - (F.next θ' w').v) - ((w.v - w'.v) + Q - (1 - F.δ) * P +
        R * (θ - θ')) = (F.q w - F.q w' - Q) - (1 - F.δ) * (F.p w - F.p w' - P) +
        (θ - F.δ * (3 - F.μ)) * (F.r θ w - F.r θ' w') + (F.r θ' w' - R) * (θ - θ') by
      unfold next; ring]
    have e1 : |(1 - F.δ) * (F.p w - F.p w' - P)| ≤ 1 * (K / 10^18) := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact mul_le_mul (by linarith) hp (abs_nonneg _) (by norm_num)
    have e2 : |(θ - F.δ * (3 - F.μ)) * (F.r θ w - F.r θ' w')| ≤ 1 * (K / 10^18) := by
      rw [abs_mul, abs_of_pos (by nlinarith)]
      exact mul_le_mul (by nlinarith [mul_pos d0 m0]) hr (abs_nonneg _) (by norm_num)
    have e3 : |(F.r θ' w' - R) * (θ - θ')| ≤ 1/10^20 * K := by
      rw [abs_mul]
      exact mul_le_mul (hR.trans (by norm_num; linarith)) C.θ (abs_nonneg _) (by norm_num)
    rw [abs_le] at *
    constructor <;> linarith
  · rw [show ((F.next θ w).Z - (F.next θ' w').Z) - ((w.Z - w'.Z) + F.δ * P) =
        F.δ * ((F.p w - F.p w' - P) - (3 - F.μ) * (F.r θ w - F.r θ' w')) by
      unfold next; ring, abs_mul, abs_of_pos d0]
    refine mul_le_mul_of_nonneg_left ?_ d0.le
    have e1 : |(3 - F.μ) * (F.r θ w - F.r θ' w')| ≤ 3 * (K / 10^18) := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact mul_le_mul (by linarith) hr (abs_nonneg _) (by norm_num)
    rw [abs_le] at *
    constructor <;> linarith
  · rw [show ((F.next θ w).h - (F.next θ' w').h) - (w.h - w'.h) =
        F.S θ * (F.r θ w - F.r θ' w') + (F.S θ - F.S θ') * F.r θ' w' by unfold next; ring]
    have S1 := (S_mem hθ).2
    have S0 := (S_mem hθ).1
    have s0 := F.s_pos
    have s1 := F.s_le
    norm_num at s1
    have e1 : |F.S θ * (F.r θ w - F.r θ' w')| ≤ 1 * (K / 10^18) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul (by linarith) hr (abs_nonneg _) (by norm_num)
    have e2 : |(F.S θ - F.S θ') * F.r θ' w'| ≤ K / 10^10 * 1 := by
      rw [abs_mul, abs_of_pos (show 0 < F.r θ' w' from wt_pos _)]
      refine mul_le_mul ((S_diff hθ hθ').trans ?_) (wt_lt_one _).le (wt_pos _).le (by positivity)
      exact div_le_div_of_nonneg_right C.θ (by norm_num)
    rw [abs_le] at *
    constructor <;> linarith

end Par
end LongTails.Proofs.SeparableLogisticLargeRuns

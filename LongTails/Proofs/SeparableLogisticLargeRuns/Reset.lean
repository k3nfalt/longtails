import LongTails.Proofs.SeparableLogisticLargeRuns.Update

namespace LongTails.Proofs.SeparableLogisticLargeRuns.Par

open Real Set SeparableLogisticPairRuns

variable {F : Par} {θ θ' : ℝ} {w w' : St}

variable (F) in
def Alive (θ : ℝ) (w : St) : Prop :=
  F.δ / 100 ≤ F.p w ∨ F.δ / 100 ≤ F.q w ∨ F.δ / 100 ≤ F.r θ w

variable (F) in
def Off (a : ℝ) : Prop := F.δ / 10^4 ≤ a

variable (F) in
def On (a : ℝ) : Prop := a ≤ -(F.δ / 10^4)

lemma climbs (hθ : θ ∈ F.Range) : w.h ≤ (F.next θ w).h :=
  le_add_of_nonneg_right (mul_nonneg
    (by linarith [(S_mem hθ).1, F.s_pos] : 0 ≤ F.S θ) (wt_pos (F.B * F.y θ w)).le)

lemma heavy {a : ℝ} (h : F.On a) : F.δ / 100 ≤ wt (F.B * a) := by
  have t := (abs_le.mp (hot h)).1
  have n := F.ν_le
  have d := F.δ_le
  norm_num at n d
  linarith

lemma scores_near (hv : |w.v| ≤ 2) (hZ : |w.Z| ≤ 1/1000) :
    |F.x w + w.v| ≤ 3/1000 ∧ |F.y θ w - (w.h + θ * w.v)| ≤ 9/1000 := by
  have d0 := F.δ_pos
  have d1 := F.δ_le
  have m0 := F.μ_pos
  have m1 := F.μ_le
  norm_num at d1 m1
  have e : |F.x w + w.v| ≤ 3/1000 := by
    rw [show F.x w + w.v = 2 * w.Z + F.δ * (w.v - w.Z) by unfold x; ring]
    have : |F.δ * (w.v - w.Z)| ≤ 1/10000 := by
      rw [abs_mul, abs_of_pos d0]
      calc
        _ ≤ 1/10^5 * 3 := mul_le_mul (by norm_num; linarith)
          ((abs_sub w.v w.Z).trans (by linarith)) (abs_nonneg _) (by norm_num)
        _ ≤ _ := by norm_num
    rw [abs_le] at *
    constructor <;> linarith
  refine ⟨e, ?_⟩
  rw [show F.y θ w - (w.h + θ * w.v) = -((3 - F.μ) * (F.x w + w.v)) by unfold y; ring, abs_neg,
    abs_mul, abs_of_pos (by linarith)]
  calc
    _ ≤ 3 * (3/1000) := mul_le_mul (by linarith) e (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

lemma big {a : ℝ} (h : 1/100 ≤ a) : F.Off a := by
  have d1 := F.δ_le
  norm_num at d1
  unfold Off
  linarith

lemma big' {a : ℝ} (h : a ≤ -(1/100)) : F.On a := by
  have := big (F := F) (a := -a) (by linarith)
  unfold On
  unfold Off at this
  linarith

structure Sides (F : Par) (θ : ℝ) (w : St) (P : Prop) : Prop where
  left : P → F.On (F.x w) ∧ F.Off w.v ∧ F.Off (F.y θ w)
  right : ¬ P → F.Off (F.x w) ∧ F.On w.v ∧ F.On (F.y θ w)

lemma sides_left (hθ : θ ∈ F.Range) (hv : w.v ∈ Icc (23/100 : ℝ) (12/10)) (hZ : |w.Z| ≤ 1/1000)
    (h0 : 0 ≤ w.h) : Sides F θ w True := by
  obtain ⟨a, b⟩ := θ_mem hθ
  obtain ⟨c, d⟩ := scores_near (F := F) (θ := θ) (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩) hZ
  rw [abs_le] at c d
  have t := mul_le_mul_of_nonneg_right a (by linarith [hv.1] : 0 ≤ w.v)
  exact ⟨fun _ => ⟨big' (by linarith [hv.1]), big (by linarith [hv.1]),
    big (by linarith [hv.1])⟩, fun h => absurd trivial h⟩

lemma sides_right (hθ : θ ∈ F.Range) (hv : w.v ∈ Icc (-(8/10) : ℝ) (-(55/100)))
    (hZ : |w.Z| ≤ 1/1000) (h1 : w.h ≤ 21/100) : Sides F θ w False := by
  obtain ⟨a, b⟩ := θ_mem hθ
  obtain ⟨c, d⟩ := scores_near (F := F) (θ := θ) (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩) hZ
  rw [abs_le] at c d
  have t := mul_le_mul_of_nonneg_right a (by linarith [hv.2] : 0 ≤ -w.v)
  exact ⟨fun h => h.elim, fun _ => ⟨big (by linarith [hv.2]), big' (by linarith [hv.2]),
    big' (by linarith [hv.2])⟩⟩

lemma left_value (hθ : θ ∈ F.Range) (s : Sides F θ w True) :
    Value F θ w (F.next θ w) 1 0 0 ∧ F.Alive θ w := by
  obtain ⟨a, b, c⟩ := s.left trivial
  exact ⟨value hθ (hot a) (cold b) (cold c), Or.inl (heavy a)⟩

lemma right_value (hθ : θ ∈ F.Range) (s : Sides F θ w False) :
    Value F θ w (F.next θ w) 0 1 1 ∧ F.Alive θ w := by
  obtain ⟨a, b, c⟩ := s.right not_false
  exact ⟨value hθ (cold a) (hot b) (hot c), Or.inr (Or.inl (heavy b))⟩

lemma same_small {a b K : ℝ} (h : (F.Off a ∧ F.Off b) ∨ (F.On a ∧ F.On b))
    (d : |a - b| ≤ 15 * K) : |wt (F.B * a) - wt (F.B * b)| ≤ K / 10^18 := by
  refine (same h).trans ?_
  have := (abs_nonneg _).trans d
  calc
    _ ≤ 1/10^20 * (15 * K) := mul_le_mul_of_nonneg_left d (by norm_num)
    _ ≤ _ := by linarith

lemma quiet_diff {K : ℝ} (hθ : θ ∈ F.Range) (hθ' : θ' ∈ F.Range) (C : Close K θ θ' w w')
    (small : |w'.v| ≤ 2) {P : Prop} [Decidable P] (s : Sides F θ w P) (s' : Sides F θ' w' P) :
    Diff F K θ θ' w w' (F.next θ w) (F.next θ' w') 0 0 (if P then 0 else 1) := by
  obtain ⟨dx, dy⟩ := C.scores hθ small
  have K0 := (abs_nonneg _).trans C.v
  by_cases h : P
  · obtain ⟨a, b, c⟩ := s.left h
    obtain ⟨a', b', c'⟩ := s'.left h
    rw [ite_eq_left h]
    exact diff hθ hθ' C
      (by rw [sub_zero]; exact same_small (Or.inr ⟨a, a'⟩) (by linarith))
      (by rw [sub_zero]; exact same_small (Or.inl ⟨b, b'⟩) (by linarith [C.v]))
      (same_small (Or.inl ⟨c, c'⟩) dy) (cold c')
  · obtain ⟨a, b, c⟩ := s.right h
    obtain ⟨a', b', c'⟩ := s'.right h
    rw [ite_eq_right h]
    exact diff hθ hθ' C
      (by rw [sub_zero]; exact same_small (Or.inl ⟨a, a'⟩) (by linarith))
      (by rw [sub_zero]; exact same_small (Or.inr ⟨b, b'⟩) (by linarith [C.v]))
      (same_small (Or.inr ⟨c, c'⟩) dy) (hot c')

structure Moved (F : Par) (K θ : ℝ) (w w' : St) (V Z H : ℝ) : Prop where
  v : |w'.v - (w.v + V)| ≤ K * F.ν
  Z : |w'.Z - (w.Z + F.δ * Z)| ≤ K * F.δ * F.ν
  h : |w'.h - (w.h + F.S θ * H)| ≤ K * F.S θ * F.ν

structure Shifted (K δ : ℝ) (w w' z z' : St) (V : ℝ) : Prop where
  v : |(z.v - z'.v) - ((w.v - w'.v) + V)| ≤ K / 10^7
  Z : |(z.Z - z'.Z) - (w.Z - w'.Z)| ≤ δ * (K / 10^7)
  h : |(z.h - z'.h) - (w.h - w'.h)| ≤ K / 10^7

structure Ready (w : St) (a b c : ℝ) : Prop where
  v : w.v ∈ Icc a b
  Z : |w.Z| ≤ 1/2000
  h0 : 0 ≤ w.h
  h1 : w.h ≤ c

variable (F) in
noncomputable def back (θ : ℝ) (w : St) : St := F.next θ (F.next θ w)

lemma small_numbers (hθ : θ ∈ F.Range) : 0 < F.δ * F.ν ∧ F.δ * F.ν ≤ F.ν ∧ 0 < F.S θ * F.ν ∧
    F.S θ * F.ν ≤ F.ν ∧ F.S θ ≤ 1/1000 ∧ 0 < F.S θ ∧ 0 < F.δ * F.μ ∧ F.δ * F.μ ≤ F.δ := by
  have d0 := F.δ_pos
  have d1 := F.δ_le
  have m0 := F.μ_pos
  have m1 := F.μ_le
  have n0 := F.ν_pos
  have S0 := (S_mem hθ).1
  have S1 := (S_mem hθ).2
  have s0 := F.s_pos
  have s1 := F.s_le
  norm_num at d1 m1 s1
  have S2 : 0 < F.S θ := by linarith
  refine ⟨by positivity, by nlinarith, by positivity, by nlinarith, by linarith, S2,
    by positivity, by nlinarith⟩

lemma back_value (hθ : θ ∈ F.Range) (G : Ready w (-(77/100)) (-(56/100)) (205/1000)) :
    Moved F 10 θ w (F.back θ w) (θ - F.δ * (2 - F.μ)) (-(2 - F.μ)) 1 ∧
      F.Alive θ w ∧ F.Alive θ (F.next θ w) ∧ Sides F θ w False ∧
      Sides F θ (F.next θ w) True := by
  obtain ⟨a, b⟩ := θ_mem hθ
  have d0 := F.δ_pos
  have d1 := F.δ_le
  have n0 := F.ν_pos
  have n1 := F.ν_le
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := small_numbers hθ
  norm_num at d1 n1
  have s := sides_right hθ (w := w) ⟨by linarith [G.v.1], by linarith [G.v.2]⟩
    (by linarith [G.Z]) (by linarith [G.h1])
  obtain ⟨⟨v1, Z1, h1⟩, live⟩ := right_value hθ s
  have g0 := G.h0
  have g1 := G.h1
  have gZ := G.Z
  have gv := G.v
  rw [abs_le] at v1 Z1 h1 gZ
  have s' := sides_left hθ (w := F.next θ w) ⟨by linarith [gv.1], by linarith [gv.2]⟩
    (abs_le.mpr ⟨by linarith, by linarith⟩) (g0.trans (climbs hθ))
  obtain ⟨⟨v2, Z2, h2⟩, live'⟩ := left_value hθ s'
  rw [abs_le] at v2 Z2 h2
  refine ⟨⟨?_, ?_, ?_⟩, live, live', s, s'⟩ <;> unfold back <;> rw [abs_le] <;>
    constructor <;> linarith

lemma Diff.close {K P Q R : ℝ} {z z' : St} (D : Diff F K θ θ' w w' z z' P Q R)
    (C : Close K θ θ' w w') (hP : P = 0) (hQ : Q = 0) (hR : R ∈ Icc (0:ℝ) 1) :
    Close (3 * K) θ θ' z z' := by
  subst hP hQ
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  have K0 := (abs_nonneg _).trans C.v
  have e : |R * (θ - θ')| ≤ K := by
    rw [abs_mul, abs_of_nonneg hR.1]
    calc
      _ ≤ 1 * K := mul_le_mul hR.2 C.θ (abs_nonneg _) (by norm_num)
      _ = K := one_mul K
  have dK : F.δ * (K / 10^9) ≤ K := by nlinarith
  obtain ⟨Dv, DZ, Dh⟩ := D
  obtain ⟨Cv, CZ, Ch, Cθ⟩ := C
  constructor <;> rw [abs_le] at * <;> constructor <;> linarith

lemma back_diff {K : ℝ} (hθ : θ ∈ F.Range) (hθ' : θ' ∈ F.Range) (C : Close K θ θ' w w')
    (G : Ready w (-(77/100)) (-(56/100)) (205/1000))
    (G' : Ready w' (-(77/100)) (-(56/100)) (205/1000)) :
    Shifted K F.δ w w' (F.back θ w) (F.back θ' w') (θ - θ') := by
  obtain ⟨_, _, _, s, t⟩ := back_value hθ G
  obtain ⟨⟨v2, _, _⟩, _, _, s', t'⟩ := back_value hθ' G'
  have K0 := (abs_nonneg _).trans C.v
  have d0 := F.δ_pos
  have D := quiet_diff hθ hθ' C (abs_le.mpr ⟨by linarith [G'.v.1], by linarith [G'.v.2]⟩) s s'
  rw [ite_eq_right not_false] at D
  have C' := D.close C rfl rfl (by norm_num)
  obtain ⟨⟨v1, _, _⟩, _⟩ := right_value hθ' s'
  have small : |(F.next θ' w').v| ≤ 2 := by
    obtain ⟨a, b⟩ := θ_mem hθ'
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := small_numbers hθ'
    have d1 := F.δ_le
    have n0 := F.ν_pos
    have n1 := F.ν_le
    norm_num at d1 n1
    rw [abs_le] at v1 ⊢
    constructor <;> linarith [G'.v.1, G'.v.2]
  have E := quiet_diff hθ hθ' C' small t t'
  rw [ite_eq_left trivial] at E
  obtain ⟨Dv, DZ, Dh⟩ := D
  obtain ⟨Ev, EZ, Eh⟩ := E
  have dK : 0 ≤ F.δ * K := by positivity
  constructor <;> unfold back <;> rw [abs_le] at * <;> constructor <;> linarith

variable (F) in
noncomputable def reset (θ : ℝ) (w : St) : St := F.back θ (F.next θ w)

lemma reset_value (hθ : θ ∈ F.Range) (G : Ready w (24/100) (43/100) (202/1000))
    (tiny : |w.Z| ≤ 1/4000) :
    Moved F 20 θ w (F.reset θ w) (θ - 1 - F.δ * (1 - F.μ)) (-(1 - F.μ)) 1 ∧
      F.Alive θ w ∧ F.Alive θ (F.next θ w) ∧ F.Alive θ (F.next θ (F.next θ w)) ∧
      Sides F θ w True ∧ Ready (F.next θ w) (-(77/100)) (-(56/100)) (205/1000) := by
  obtain ⟨a, b⟩ := θ_mem hθ
  have d0 := F.δ_pos
  have d1 := F.δ_le
  have n0 := F.ν_pos
  have n1 := F.ν_le
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := small_numbers hθ
  norm_num at d1 n1
  have g0 := G.h0
  have g1 := G.h1
  have gZ := G.Z
  have gv := G.v
  rw [abs_le] at tiny
  have s := sides_left hθ (w := w) ⟨by linarith [G.v.1], by linarith [G.v.2]⟩
    (by linarith) g0
  obtain ⟨⟨v1, Z1, h1⟩, live⟩ := left_value hθ s
  rw [abs_le] at v1 Z1 h1
  have R : Ready (F.next θ w) (-(77/100)) (-(56/100)) (205/1000) :=
    ⟨⟨by linarith [gv.1], by linarith [gv.2]⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      g0.trans (climbs hθ), by linarith⟩
  obtain ⟨⟨v2, Z2, h2⟩, l1, l2, _, _⟩ := back_value hθ R
  rw [abs_le] at v2 Z2 h2
  refine ⟨⟨?_, ?_, ?_⟩, live, l1, l2, s, R⟩ <;> unfold reset <;> rw [abs_le] <;>
    constructor <;> linarith

lemma reset_diff {K : ℝ} (hθ : θ ∈ F.Range) (hθ' : θ' ∈ F.Range) (C : Close K θ θ' w w')
    (G : Ready w (24/100) (43/100) (202/1000)) (G' : Ready w' (24/100) (43/100) (202/1000))
    (z : |w.Z| ≤ 1/4000) (z' : |w'.Z| ≤ 1/4000) :
    Shifted (4 * K) F.δ w w' (F.reset θ w) (F.reset θ' w') (θ - θ') := by
  obtain ⟨_, _, _, _, s, R⟩ := reset_value hθ G z
  obtain ⟨_, _, _, _, s', R'⟩ := reset_value hθ' G' z'
  have K0 := (abs_nonneg _).trans C.v
  have d0 := F.δ_pos
  have D := quiet_diff hθ hθ' C (abs_le.mpr ⟨by linarith [G'.v.1], by linarith [G'.v.2]⟩) s s'
  rw [ite_eq_left trivial] at D
  have E := back_diff hθ hθ' (D.close C rfl rfl (by norm_num)) R R'
  obtain ⟨Dv, DZ, Dh⟩ := D
  obtain ⟨Ev, EZ, Eh⟩ := E
  have dK : 0 ≤ F.δ * K := by positivity
  constructor <;> unfold reset <;> rw [abs_le] at * <;> constructor <;> linarith

end LongTails.Proofs.SeparableLogisticLargeRuns.Par

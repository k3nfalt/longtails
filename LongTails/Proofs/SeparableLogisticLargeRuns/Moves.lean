import LongTails.Proofs.SeparableLogisticLargeRuns.Macro

namespace LongTails.Proofs.SeparableLogisticLargeRuns.Par

open Real Set SeparableLogisticPairRuns

variable {F : Par} {t : ℕ} {l r : ℝ}

structure Step (F : Par) (t m : ℕ) (l r Z H : ℝ) : Prop where
  Z : ∀ θ ∈ Icc l r, |(F.orb (t + m) θ).Z - ((F.orb t θ).Z + F.δ * Z)| ≤ 30 * F.δ * F.ν
  h : ∀ θ ∈ Icc l r, |(F.orb (t + m) θ).h - ((F.orb t θ).h + F.S θ * H)| ≤ 30 * F.S θ * F.ν
  flat : ∀ θ ∈ Icc l r, ∀ θ' ∈ Icc l r, |(F.orb t θ).Z - (F.orb t θ').Z| ≤ F.δ^2 / 10^4

lemma Phase.ready {w : St} {zl zu : ℝ} (H : Phase F w zl zu 0 (15/100)) (a : -10 ≤ zl)
    (b : zu ≤ 10) : |w.Z| ≤ 1/10000 ∧ 0 ≤ w.h ∧ w.h ≤ 15/100 := by
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  obtain ⟨z0, z1⟩ := H.Z
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, H.h.1, H.h.2⟩

lemma Phase.high {w : St} {zl zu : ℝ} (H : Phase F w zl zu (30 * F.δ) (15/100)) :
    Phase F w zl zu 0 (15/100) :=
  ⟨H.Z, ⟨by linarith [H.h.1, F.δ_pos], H.h.2⟩⟩

lemma small_v {a : ℝ} (h : |a| ≤ F.δ / 10^5) : |a| ≤ 1/10^20 := by
  have d1 := F.δ_le
  have d0 := F.δ_pos
  linarith

lemma far_lower {a Q : ℝ} (h : |a - Q| ≤ |Q| / 10) : 9/10 * |Q| ≤ |a| := by
  have := abs_sub_abs_le_abs_sub Q a
  rw [abs_sub_comm Q a] at this
  linarith

lemma far_lower' {a Q : ℝ} (h : |a + Q| ≤ |Q| / 10) : 9/10 * |Q| ≤ |a| := by
  have := far_lower (a := a) (Q := -Q) (by rwa [sub_neg_eq_add, abs_neg])
  rwa [abs_neg] at this

lemma one_est {θ θ' : ℝ} {w w' z z' : St} {Q : ℝ}
    (K : Close (|Q| / 10^3) θ θ' w w') (KZ : |w.Z - w'.Z| ≤ F.δ * (|Q| / 10^3))
    (D : Diff F (|Q| / 10^3) θ θ' w w' z z' 0 Q 0) :
    9/10 * |Q| ≤ |z.v - z'.v| ∧ |z.Z - z'.Z| ≤ 11/10 * F.δ * |Q| ∧ |z.h - z'.h| ≤ |Q| / 10 := by
  have d0 := F.δ_pos
  have Q0 := abs_nonneg Q
  have dQ := mul_nonneg d0.le Q0
  obtain ⟨Kv, _, Kh, _⟩ := K
  obtain ⟨Dv, DZ, Dh⟩ := D
  refine ⟨?_, ?_, ?_⟩
  · have far : |z.v - z'.v - Q| ≤ |Q| / 10 := by
      rw [abs_le] at *
      constructor <;> linarith
    exact far_lower far
  · rw [abs_le] at *
    constructor <;> linarith
  · rw [abs_le] at *
    constructor <;> linarith

lemma one_est_x {θ θ' : ℝ} {w w' z z' : St} {Q : ℝ}
    (K : Close (|Q| / 10^3) θ θ' w w') (KZ : |w.Z - w'.Z| ≤ F.δ * (|Q| / 10^3))
    (D : Diff F (|Q| / 10^3) θ θ' w w' z z' 0 Q 0) :
    9/10 * |Q| ≤ |F.x z - F.x z'| ∧ |z.Z - z'.Z| ≤ 11/10 * F.δ * |Q| ∧
      |z.h - z'.h| ≤ |Q| / 10 := by
  obtain ⟨_, eZ, eh⟩ := one_est K KZ D
  refine ⟨?_, eZ, eh⟩
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  have Q0 := abs_nonneg Q
  have dQ : F.δ * |Q| ≤ |Q| / 1000 := by nlinarith
  obtain ⟨Kv, _, _, _⟩ := K
  obtain ⟨Dv, _, _⟩ := D
  have near : |z.v - z'.v - Q| ≤ |Q| / 100 := by
    rw [abs_le] at *
    constructor <;> linarith
  have e1 : |F.δ * ((z.v - z'.v) - (z.Z - z'.Z))| ≤ |Q| / 100 := by
    rw [abs_mul, abs_of_pos d0]
    have : |(z.v - z'.v) - (z.Z - z'.Z)| ≤ 2 * |Q| := by
      have q := abs_le.mp (le_refl |Q|)
      rw [abs_le] at *
      constructor <;> linarith
    nlinarith
  have far : |(F.x z - F.x z') + Q| ≤ |Q| / 10 := by
    rw [show F.x z - F.x z' = 2 * (z.Z - z'.Z) - (z.v - z'.v) +
      F.δ * ((z.v - z'.v) - (z.Z - z'.Z)) by unfold x; ring]
    rw [abs_le] at *
    constructor <;> linarith
  exact far_lower' far

lemma one_est_p {θ θ' : ℝ} {w w' z z' : St} {P : ℝ}
    (K : Close (|P| / 10^3) θ θ' w w') (KZ : |w.Z - w'.Z| ≤ F.δ * (|P| / 10^3))
    (D : Diff F (|P| / 10^3) θ θ' w w' z z' P 0 0) :
    9/10 * |P| ≤ |z.v - z'.v| ∧ |z.Z - z'.Z| ≤ 11/10 * F.δ * |P| ∧ |z.h - z'.h| ≤ |P| / 10 := by
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  have Q0 := abs_nonneg P
  have dQ := mul_nonneg d0.le Q0
  have dP : |F.δ * P| = F.δ * |P| := by rw [abs_mul, abs_of_pos d0]
  have dP' : F.δ * |P| ≤ |P| / 1000 := by nlinarith
  have e := abs_le.mp dP.le
  obtain ⟨Kv, _, Kh, _⟩ := K
  obtain ⟨Dv, DZ, Dh⟩ := D
  refine ⟨?_, ?_, ?_⟩
  · have far : |z.v - z'.v + P| ≤ |P| / 10 := by
      rw [abs_le] at *
      constructor <;> linarith
    exact far_lower' far
  · rw [abs_le] at *
    constructor <;> linarith
  · rw [abs_le] at *
    constructor <;> linarith

lemma tail_est {θ θ' : ℝ} {w w' z z' : St} {Q : ℝ} (hθ : θ ∈ F.Range) (hθ' : θ' ∈ F.Range)
    (K : Close (|Q| / 10^3) θ θ' w w') (KZ : |w.Z - w'.Z| ≤ F.δ * (|Q| / 10^3))
    (D : Diff F (|Q| / 10^3) θ θ' w w' z z' 0 Q 0)
    (G : Ready z (-(77/100)) (-(56/100)) (205/1000))
    (G' : Ready z' (-(77/100)) (-(56/100)) (205/1000)) :
    9/10 * |Q| ≤ |(F.back θ z).v - (F.back θ' z').v| ∧
      |(F.back θ z).Z - (F.back θ' z').Z| ≤ 11/10 * F.δ * |Q| ∧
      |(F.back θ z).h - (F.back θ' z').h| ≤ |Q| / 10 := by
  have d0 := F.δ_pos
  have Q0 := abs_nonneg Q
  have dQ := mul_nonneg d0.le Q0
  have d1 := F.δ_le
  norm_num at d1
  have dQ' : F.δ * |Q| ≤ |Q| := by nlinarith
  obtain ⟨Kv, KZ', Kh, Kθ⟩ := K
  obtain ⟨Dv, DZ, Dh⟩ := D
  have C : Close (2 * |Q|) θ θ' z z' := by
    have q := abs_le.mp (le_refl |Q|)
    constructor <;> rw [abs_le] at * <;> constructor <;> linarith
  obtain ⟨Sv, SZ, Sh⟩ := back_diff hθ hθ' C G G'
  refine ⟨?_, ?_, ?_⟩
  · have far : |(F.back θ z).v - (F.back θ' z').v - Q| ≤ |Q| / 10 := by
      rw [abs_le] at *
      constructor <;> linarith
    exact far_lower far
  · rw [abs_le] at *
    constructor <;> linarith
  · rw [abs_le] at *
    constructor <;> linarith

lemma Stage.triple (A : Stage F t false l r)
    (H : ∀ θ ∈ Icc l r, Phase F (F.orb t θ) (-(31/10)) (-(7/10)) 0 (15/100)) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Stage F (t + 3) false l' r' ∧
      Step F t 3 l' r' (-(1 - F.μ)) 1 := by
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  have n0 := F.ν_pos
  have n1 := F.ν_le
  norm_num at n1
  obtain ⟨l', r', s, C⟩ := A.cut (α := 25/100) (β := 42/100) (by linarith) (by norm_num)
    (by linarith)
  have V := fun θ (m : θ ∈ Icc l' r') => by
    have hθ := A.sub (s m)
    have R := row2_low hθ (C.small θ m) (H θ (s m))
    have v := R.value hθ
    have g := (H θ (s m)).ready (by norm_num) (by norm_num)
    have q := C.cross.inside θ m
    have c := small_v (C.small θ m)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := small_numbers hθ
    change F.q (F.orb t θ) ∈ _ at q
    change |(F.orb t θ).v| ≤ _ at c
    obtain ⟨v1, Z1, h1⟩ := v
    have G : Ready (F.next θ (F.orb t θ)) (-(77/100)) (-(56/100)) (205/1000) := by
      rw [abs_le] at v1 Z1 h1 c
      obtain ⟨g1, g2, g3⟩ := g
      rw [abs_le] at g1
      refine ⟨⟨by linarith [q.1], by linarith [q.2]⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
        ?_, by linarith⟩
      exact g2.trans (climbs hθ)
    exact (⟨R, ⟨v1, Z1, h1⟩, G, back_value hθ G⟩ :
      Row2 F θ (F.orb t θ) 1 ∧ Value F θ (F.orb t θ) (F.next θ (F.orb t θ)) 1
        (F.q (F.orb t θ)) 0 ∧ Ready (F.next θ (F.orb t θ)) (-(77/100)) (-(56/100)) (205/1000) ∧ _)
  have three (θ : ℝ) : F.orb (t + 3) θ = F.back θ (F.next θ (F.orb t θ)) := by
    rw [show t + 3 = t + 1 + 1 + 1 by ring, orb_succ, orb_succ, orb_succ]; rfl
  refine ⟨l', r', s, A.advance s C (Or.inl fun θ m => ?_) (fun θ m θ' m' => ?_)
    (fun θ m i hi => ?_), ⟨fun θ m => ?_, fun θ m => ?_, fun θ m θ' m' => (A.close s C m m').2.2⟩⟩
  · obtain ⟨_, ⟨v1, _, _⟩, _, ⟨v2, _, _⟩, _⟩ := V θ m
    have hθ := A.sub (s m)
    have a := hθ.1
    have b := hθ.2
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := small_numbers hθ
    have c := small_v (C.small θ m)
    change |(F.orb t θ).v| ≤ _ at c
    rw [three]
    rw [abs_le] at v1 v2 c
    constructor <;> intro e <;> change F.q (F.orb t θ) = _ at e <;> rw [e] at v1
    · exact big' (by change (F.back θ _).v ≤ _; linarith)
    · exact big (by change _ ≤ (F.back θ _).v; linarith)
  · obtain ⟨R, _, G, _⟩ := V θ m
    obtain ⟨R', _, G', _⟩ := V θ' m'
    obtain ⟨K, KZ, _⟩ := A.close s C m m'
    have hθ := A.sub (s m)
    have hθ' := A.sub (s m')
    have c := small_v (C.small θ' m')
    have D := R.diff hθ hθ' K (c.trans (by norm_num)) R'
    rw [three, three]
    change 9/10 * |F.q (F.orb t θ) - F.q (F.orb t θ')| ≤ |(F.back θ _).v - (F.back θ' _).v| ∧
      _ ≤ 11/10 * F.δ * |F.q (F.orb t θ) - F.q (F.orb t θ')| ∧
      _ ≤ |F.q (F.orb t θ) - F.q (F.orb t θ')| / 10
    change Close (|F.q (F.orb t θ) - F.q (F.orb t θ')| / 10^3) _ _ _ _ at K
    change _ ≤ F.δ * (|F.q (F.orb t θ) - F.q (F.orb t θ')| / 10^3) at KZ
    change Diff F (|F.q (F.orb t θ) - F.q (F.orb t θ')| / 10^3) _ _ _ _ _ _ _ _ _ at D
    exact tail_est hθ hθ' K KZ D G G'
  · obtain ⟨R, _, _, _, l1, l2, _⟩ := V θ m
    have q := C.cross.inside θ m
    change F.q (F.orb t θ) ∈ _ at q
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact Or.inr (Or.inl (by rw [add_zero]; linarith [q.1]))
    · rw [orb_succ]; exact l1
    · rw [show t + 2 = t + 1 + 1 by ring, orb_succ, orb_succ]; exact l2
  · obtain ⟨_, ⟨_, Z1, _⟩, _, ⟨_, Z2, _⟩, _⟩ := V θ m
    rw [three]
    have := mul_pos d0 n0
    rw [abs_le] at *
    constructor <;> linarith
  · obtain ⟨_, ⟨_, _, h1⟩, _, ⟨_, _, h2⟩, _⟩ := V θ m
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := small_numbers (A.sub (s m))
    rw [three]
    rw [abs_le] at *
    constructor <;> linarith

lemma Stage.single (A : Stage F t false l r)
    (H : ∀ θ ∈ Icc l r, Phase F (F.orb t θ) (-(31/10)) (-(7/10)) 0 (15/100)) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Stage F (t + 1) false l' r' ∧ Step F t 1 l' r' 1 0 := by
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  have n0 := F.ν_pos
  have n1 := F.ν_δ
  obtain ⟨l', r', s, C⟩ := A.cut (α := 1 - 15/10 * F.δ) (β := 1 - 2/100 * F.δ) (by linarith)
    (by linarith) (by linarith)
  have V := fun θ (m : θ ∈ Icc l' r') =>
    (row2_low (A.sub (s m)) (C.small θ m) (H θ (s m))).value (A.sub (s m))
  have W := fun θ (m : θ ∈ Icc l' r') => row2_low (A.sub (s m)) (C.small θ m) (H θ (s m))
  refine ⟨l', r', s, A.advance s C (Or.inl fun θ m => ?_) (fun θ m θ' m' => ?_)
    (fun θ m i hi => ?_), ⟨fun θ m => ?_, fun θ m => ?_, fun θ m θ' m' => (A.close s C m m').2.2⟩⟩
  · obtain ⟨v1, _, _⟩ := V θ m
    have c := C.small θ m
    change |(F.orb t θ).v| ≤ _ at c
    rw [orb_succ]
    rw [abs_le] at v1 c
    constructor <;> intro e <;> change F.q (F.orb t θ) = _ at e <;> rw [e] at v1
    · change (F.next θ _).v ≤ _; linarith
    · change _ ≤ (F.next θ _).v; linarith
  · obtain ⟨K, KZ, _⟩ := A.close s C m m'
    have D := (W θ m).diff (A.sub (s m)) (A.sub (s m')) K
      ((small_v (C.small θ' m')).trans (by norm_num)) (W θ' m')
    rw [orb_succ, orb_succ]
    exact one_est K KZ D
  · obtain rfl : i = 0 := by omega
    have q := C.cross.inside θ m
    change F.q (F.orb t θ) ∈ _ at q
    exact Or.inr (Or.inl (by rw [add_zero]; linarith [q.1]))
  · obtain ⟨_, Z1, _⟩ := V θ m
    rw [orb_succ]
    have := mul_pos d0 n0
    rw [abs_le] at *
    constructor <;> linarith
  · obtain ⟨_, _, h1⟩ := V θ m
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := small_numbers (A.sub (s m))
    rw [orb_succ]
    rw [abs_le] at *
    constructor <;> linarith

lemma Stage.half_two (A : Stage F t false l r)
    (H : ∀ θ ∈ Icc l r, Phase F (F.orb t θ) (1/10) (13/10) (30 * F.δ) (15/100))
    {α β : ℝ} (hα : F.δ / 100 ≤ α) (hβ : β ≤ 3 * F.δ)
    (fit : ∀ θ ∈ Icc l r, α ≤ 195/100 * (F.orb t θ).Z ∧ 205/100 * (F.orb t θ).Z ≤ β) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Stage F (t + 1) true l' r' ∧ Step F t 1 l' r' 0 0 := by
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  have n0 := F.ν_pos
  have n1 := F.ν_δ
  have dn := mul_pos d0 n0
  have dn' : F.δ * F.ν ≤ F.ν := by nlinarith
  have αβ : α ≤ β := by
    have f := fit l ⟨le_rfl, A.order⟩
    have z := (H l ⟨le_rfl, A.order⟩).Z.1
    linarith
  obtain ⟨l', r', s, C⟩ := A.cut hα αβ (by linarith)
  have W := fun θ (m : θ ∈ Icc l' r') => row2_high (A.sub (s m)) (C.small θ m) (H θ (s m))
  have V := fun θ (m : θ ∈ Icc l' r') => (W θ m).value (A.sub (s m))
  refine ⟨l', r', s, A.advance s C (Or.inr fun θ m => ?_) (fun θ m θ' m' => ?_)
    (fun θ m i hi => ?_), ⟨fun θ m => ?_, fun θ m => ?_, fun θ m θ' m' => (A.close s C m m').2.2⟩⟩
  · obtain ⟨v1, Z1, _⟩ := V θ m
    have c := C.small θ m
    change |(F.orb t θ).v| ≤ _ at c
    obtain ⟨f1, f2⟩ := fit θ (s m)
    obtain ⟨z1, z2⟩ := (H θ (s m)).Z
    rw [orb_succ]
    have q := C.cross.inside θ m
    change F.q (F.orb t θ) ∈ _ at q
    have near : |F.x (F.next θ (F.orb t θ)) - (2 * (F.orb t θ).Z - F.q (F.orb t θ))| ≤
        F.δ / 10^4 := by
      rw [show F.x (F.next θ (F.orb t θ)) = 2 * (F.next θ (F.orb t θ)).Z -
        (F.next θ (F.orb t θ)).v + F.δ * ((F.next θ (F.orb t θ)).v -
          (F.next θ (F.orb t θ)).Z) by unfold x; ring]
      have e : |F.δ * ((F.next θ (F.orb t θ)).v - (F.next θ (F.orb t θ)).Z)| ≤ F.δ / 10^6 := by
        rw [abs_mul, abs_of_pos d0]
        have : |(F.next θ (F.orb t θ)).v - (F.next θ (F.orb t θ)).Z| ≤ 1/10^6 := by
          rw [abs_le] at *
          constructor <;> linarith [q.1, q.2]
        nlinarith
      rw [abs_le] at *
      constructor <;> linarith
    rw [abs_le] at near
    constructor <;> intro e <;> change F.q (F.orb t θ) = _ at e <;> rw [e] at near
    · change _ ≤ F.x (F.next θ _); linarith
    · change F.x (F.next θ _) ≤ _; linarith
  · obtain ⟨K, KZ, _⟩ := A.close s C m m'
    have D := (W θ m).diff (A.sub (s m)) (A.sub (s m')) K
      ((small_v (C.small θ' m')).trans (by norm_num)) (W θ' m')
    rw [orb_succ, orb_succ]
    exact one_est_x K KZ D
  · obtain rfl : i = 0 := by omega
    have q := C.cross.inside θ m
    change F.q (F.orb t θ) ∈ _ at q
    exact Or.inr (Or.inl (by rw [add_zero]; linarith [q.1]))
  · obtain ⟨_, Z1, _⟩ := V θ m
    rw [orb_succ]
    rw [abs_le] at *
    constructor <;> linarith
  · obtain ⟨_, _, h1⟩ := V θ m
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := small_numbers (A.sub (s m))
    rw [orb_succ]
    rw [abs_le] at *
    constructor <;> linarith

lemma Stage.half_one (A : Stage F t true l r)
    (H : ∀ θ ∈ Icc l r, Phase F (F.orb t θ) (1/10) (13/10) (30 * F.δ) (15/100))
    {α β : ℝ} (hα : F.δ / 100 ≤ α) (hβ : β ≤ 3 * F.δ)
    (fit : ∀ θ ∈ Icc l r, α ≤ 195/100 * (F.orb t θ).Z ∧ 205/100 * (F.orb t θ).Z ≤ β) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Stage F (t + 1) false l' r' ∧
      (∀ θ ∈ Icc l' r', F.p (F.orb t θ) ∈ Icc α β ∧
        |(F.orb (t + 1) θ).Z - ((F.orb t θ).Z + F.δ * F.p (F.orb t θ))| ≤ 30 * F.δ * F.ν ∧
        |(F.orb (t + 1) θ).h - (F.orb t θ).h| ≤ 30 * F.S θ * F.ν) ∧
      ∀ θ ∈ Icc l' r', ∀ θ' ∈ Icc l' r', |(F.orb t θ).Z - (F.orb t θ').Z| ≤ F.δ^2 / 10^4 := by
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  have n0 := F.ν_pos
  have n1 := F.ν_δ
  have dn := mul_pos d0 n0
  have dn' : F.δ * F.ν ≤ F.ν := by nlinarith
  have αβ : α ≤ β := by
    have f := fit l ⟨le_rfl, A.order⟩
    have z := (H l ⟨le_rfl, A.order⟩).Z.1
    linarith
  obtain ⟨l', r', s, C⟩ := A.cut hα αβ (by linarith)
  have X : ∀ θ ∈ Icc l' r', |F.x (F.orb t θ)| ≤ F.δ / 10^5 := fun θ m => C.small θ m
  have W := fun θ (m : θ ∈ Icc l' r') => row1 (A.sub (s m)) (X θ m) (H θ (s m))
  have V := fun θ (m : θ ∈ Icc l' r') => (W θ m).value (A.sub (s m))
  have Q : ∀ θ ∈ Icc l' r', F.p (F.orb t θ) ∈ Icc α β := fun θ m => C.cross.inside θ m
  refine ⟨l', r', s, A.advance s C (Or.inr fun θ m => ?_) (fun θ m θ' m' => ?_)
    (fun θ m i hi => ?_), fun θ m => ⟨Q θ m, ?_, ?_⟩, fun θ m θ' m' => (A.close s C m m').2.2⟩
  · obtain ⟨v1, _, _⟩ := V θ m
    have c := v_of_x (X θ m) (H θ (s m)).Z
    obtain ⟨f1, f2⟩ := fit θ (s m)
    obtain ⟨z1, z2⟩ := (H θ (s m)).Z
    have q := Q θ m
    have e : F.δ * F.p (F.orb t θ) ≤ F.δ * (1/10^6) :=
      mul_le_mul_of_nonneg_left (by linarith [q.2]) d0.le
    have e0 : 0 ≤ F.δ * F.p (F.orb t θ) := mul_nonneg d0.le (wt_pos _).le
    rw [orb_succ]
    rw [abs_le] at v1 c
    constructor <;> intro e' <;> change F.p (F.orb t θ) = _ at e'
    · change _ ≤ (F.next θ _).v; linarith
    · change (F.next θ _).v ≤ _; linarith
  · obtain ⟨K, KZ, _⟩ := A.close s C m m'
    have c := v_of_x (X θ' m') (H θ' (s m')).Z
    obtain ⟨z1, z2⟩ := (H θ' (s m')).Z
    have D := (W θ m).diff (A.sub (s m)) (A.sub (s m')) K
      (by rw [abs_le] at *; constructor <;> linarith) (W θ' m')
    rw [orb_succ, orb_succ]
    exact one_est_p K KZ D
  · obtain rfl : i = 0 := by omega
    exact Or.inl (by rw [add_zero]; linarith [(Q θ m).1])
  · obtain ⟨_, Z1, _⟩ := V θ m
    rw [orb_succ]
    rw [abs_le] at *
    constructor <;> linarith
  · obtain ⟨_, _, h1⟩ := V θ m
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := small_numbers (A.sub (s m))
    rw [orb_succ]
    rw [abs_le] at *
    constructor <;> linarith

end LongTails.Proofs.SeparableLogisticLargeRuns.Par

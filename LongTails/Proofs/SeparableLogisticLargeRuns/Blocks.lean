import LongTails.Proofs.SeparableLogisticLargeRuns.Moves

namespace LongTails.Proofs.SeparableLogisticLargeRuns.Par

open Real Set SeparableLogisticPairRuns

variable {F : Par} {t : ℕ} {l r : ℝ}

lemma first_close {θ θ' : ℝ} {w w' z z' : St} {Q : ℝ}
    (K : Close (|Q| / 10^3) θ θ' w w') (KZ : |w.Z - w'.Z| ≤ F.δ * (|Q| / 10^3))
    (D : Diff F (|Q| / 10^3) θ θ' w w' z z' 0 Q 0) : Close (2 * |Q|) θ θ' z z' := by
  have d0 := F.δ_pos
  have Q0 := abs_nonneg Q
  have d1 := F.δ_le
  norm_num at d1
  have dQ := mul_nonneg d0.le Q0
  have dQ' : F.δ * |Q| ≤ |Q| := by nlinarith
  have q := abs_le.mp (le_refl |Q|)
  obtain ⟨Kv, KZ', Kh, Kθ⟩ := K
  obtain ⟨Dv, DZ, Dh⟩ := D
  constructor <;> rw [abs_le] at * <;> constructor <;> linarith

lemma settle_est {θ θ' : ℝ} {w w' z z' u u' : St} {Q : ℝ}
    (K : Close (|Q| / 10^3) θ θ' w w') (KZ : |w.Z - w'.Z| ≤ F.δ * (|Q| / 10^3))
    (D : Diff F (|Q| / 10^3) θ θ' w w' z z' 0 Q 0)
    (S : Shifted (4 * (2 * |Q|)) F.δ z z' u u' (θ - θ')) :
    9/10 * |Q| ≤ |u.v - u'.v| ∧ |u.Z - u'.Z| ≤ 11/10 * F.δ * |Q| ∧
      |u.h - u'.h| ≤ |Q| / 10 := by
  have d0 := F.δ_pos
  have Q0 := abs_nonneg Q
  have dQ := mul_nonneg d0.le Q0
  obtain ⟨Kv, _, Kh, Kθ⟩ := K
  obtain ⟨Dv, DZ, Dh⟩ := D
  obtain ⟨Sv, SZ, Sh⟩ := S
  refine ⟨?_, ?_, ?_⟩
  · have far : |u.v - u'.v - Q| ≤ |Q| / 10 := by
      rw [abs_le] at *
      constructor <;> linarith
    exact far_lower far
  · rw [abs_le] at *
    constructor <;> linarith
  · rw [abs_le] at *
    constructor <;> linarith

lemma Stage.return (A : Stage F t false l r)
    (H : ∀ θ ∈ Icc l r, Phase F (F.orb t θ) (1/10) (13/10) (30 * F.δ) (15/100)) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Stage F (t + 4) false l' r' ∧
      Step F t 4 l' r' (-(1 - F.μ)) 1 := by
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
    have R := row2_high hθ (C.small θ m) (H θ (s m))
    have v := R.value hθ
    have g := (H θ (s m)).high.ready (by norm_num) (by norm_num)
    have q := C.cross.inside θ m
    have c := small_v (C.small θ m)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := small_numbers hθ
    change F.q (F.orb t θ) ∈ _ at q
    change |(F.orb t θ).v| ≤ _ at c
    obtain ⟨v1, Z1, h1⟩ := v
    have G : Ready (F.next θ (F.orb t θ)) (24/100) (43/100) (202/1000) ∧
        |(F.next θ (F.orb t θ)).Z| ≤ 1/4000 := by
      rw [abs_le] at v1 Z1 h1 c
      obtain ⟨g1, g2, g3⟩ := g
      rw [abs_le] at g1
      refine ⟨⟨⟨by linarith [q.1], by linarith [q.2]⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
        ?_, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      exact g2.trans (climbs hθ)
    exact (⟨R, ⟨v1, Z1, h1⟩, G, reset_value hθ G.1 G.2⟩ :
      Row2 F θ (F.orb t θ) 0 ∧ Value F θ (F.orb t θ) (F.next θ (F.orb t θ)) 0
        (F.q (F.orb t θ)) 0 ∧ (Ready (F.next θ (F.orb t θ)) (24/100) (43/100) (202/1000) ∧
        |(F.next θ (F.orb t θ)).Z| ≤ 1/4000) ∧ _)
  have four (θ : ℝ) : F.orb (t + 4) θ = F.reset θ (F.next θ (F.orb t θ)) := by
    rw [show t + 4 = t + 1 + 1 + 1 + 1 by ring, orb_succ, orb_succ, orb_succ, orb_succ]; rfl
  refine ⟨l', r', s, A.advance s C (Or.inl fun θ m => ?_) (fun θ m θ' m' => ?_)
    (fun θ m i hi => ?_), ⟨fun θ m => ?_, fun θ m => ?_, fun θ m θ' m' => (A.close s C m m').2.2⟩⟩
  · obtain ⟨_, ⟨v1, _, _⟩, _, ⟨v2, _, _⟩, _⟩ := V θ m
    have hθ := A.sub (s m)
    have a := hθ.1
    have b := hθ.2
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := small_numbers hθ
    have c := small_v (C.small θ m)
    change |(F.orb t θ).v| ≤ _ at c
    rw [four]
    rw [abs_le] at v1 v2 c
    constructor <;> intro e <;> change F.q (F.orb t θ) = _ at e <;> rw [e] at v1
    · exact big' (by change (F.reset θ _).v ≤ _; linarith)
    · exact big (by change _ ≤ (F.reset θ _).v; linarith)
  · obtain ⟨R, _, G, _⟩ := V θ m
    obtain ⟨R', _, G', _⟩ := V θ' m'
    obtain ⟨K, KZ, _⟩ := A.close s C m m'
    have hθ := A.sub (s m)
    have hθ' := A.sub (s m')
    have c := small_v (C.small θ' m')
    have D := R.diff hθ hθ' K (c.trans (by norm_num)) R'
    rw [four, four]
    have S := reset_diff hθ hθ' (first_close K KZ D) G.1 G'.1 G.2 G'.2
    exact settle_est K KZ D S
  · obtain ⟨_, _, _, _, l1, l2, l3, _⟩ := V θ m
    have q := C.cross.inside θ m
    change F.q (F.orb t θ) ∈ _ at q
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact Or.inr (Or.inl (by rw [add_zero]; linarith [q.1]))
    · rw [orb_succ]; exact l1
    · rw [show t + 2 = t + 1 + 1 by ring, orb_succ, orb_succ]; exact l2
    · rw [show t + 3 = t + 1 + 1 + 1 by ring, orb_succ, orb_succ, orb_succ]; exact l3
  · obtain ⟨_, ⟨_, Z1, _⟩, _, ⟨_, Z2, _⟩, _⟩ := V θ m
    rw [four]
    have := mul_pos d0 n0
    rw [abs_le] at *
    constructor <;> linarith
  · obtain ⟨_, ⟨_, _, h1⟩, _, ⟨_, _, h2⟩, _⟩ := V θ m
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := small_numbers (A.sub (s m))
    rw [four]
    rw [abs_le] at *
    constructor <;> linarith

structure Begin (F : Par) (t : ℕ) (l r zl zu hl hu : ℝ) : Prop where
  stage : Stage F t false l r
  Z : ∀ θ ∈ Icc l r, (F.orb t θ).Z ∈ Icc zl zu
  h : ∀ θ ∈ Icc l r, (F.orb t θ).h ∈ Icc hl hu
  flat : ∀ θ ∈ Icc l r, |(F.orb t θ).Z - (F.orb t l).Z| ≤ F.δ^2

lemma S_small {θ : ℝ} (hθ : θ ∈ F.Range) : F.S θ * F.ν ≤ 41 * F.s * F.ν :=
  mul_le_mul_of_nonneg_right (S_mem hθ).2 F.ν_pos.le

lemma Begin.pair {zl zu hl hu : ℝ} (A : Begin F t l r zl zu hl hu) (a : 15/100 * F.δ ≤ zl)
    (b : (F.orb t l).Z ≤ 12/10 * F.δ) (c : 31 * F.δ ≤ hl) (e : hu ≤ 14/100) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Begin F (t + 2) l' r' (zl + F.δ * zl)
      (zu + 3 * F.δ^2) (hl - 10^4 * F.s * F.ν) (hu + 10^4 * F.s * F.ν) ∧
      ∀ θ ∈ Icc l' r', (F.orb (t + 2) θ).Z ≤ (F.orb t l).Z + 4 * F.δ^2 := by
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  have n0 := F.ν_pos
  have nt := F.tiny
  have s0 := F.s_pos
  have s1 := F.s_le
  have sn := mul_pos s0 n0
  have sn' : F.s * F.ν ≤ F.δ / 10^40 := by
    have := F.ν_δ
    nlinarith
  have dd : F.δ^2 ≤ F.δ / 10^10 := by nlinarith
  have d2 : 0 < F.δ^2 := by positivity
  have nd : F.δ * F.ν ≤ F.δ^2 / 10^10 := by nlinarith [F.ν_le]
  have dn := mul_pos d0 n0
  set z := (F.orb t l).Z with hz
  have zl0 := (A.Z l ⟨le_rfl, A.stage.order⟩).1
  rw [← hz] at zl0
  have P0 : ∀ θ ∈ Icc l r, Phase F (F.orb t θ) (1/10) (13/10) (30 * F.δ) (15/100) ∧
      19/10 * z ≤ 195/100 * (F.orb t θ).Z ∧ 205/100 * (F.orb t θ).Z ≤ 21/10 * z := by
    intro θ m
    obtain ⟨f1, f2⟩ := abs_le.mp (A.flat θ m)
    have h := A.h θ m
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith [h.1], by linarith [h.2]⟩⟩,
      by linarith, by linarith⟩
  obtain ⟨l₁, r₁, s₁, A₁, M₁⟩ := A.stage.half_two (fun θ m => (P0 θ m).1) (α := 19/10 * z)
    (β := 21/10 * z) (by linarith) (by linarith) (fun θ m => (P0 θ m).2)
  have Z₁ : ∀ θ ∈ Icc l₁ r₁, |(F.orb (t + 1) θ).Z - (F.orb t θ).Z| ≤ 30 * F.δ * F.ν := by
    intro θ m
    have := M₁.Z θ m
    rwa [mul_zero, add_zero] at this
  have h₁ : ∀ θ ∈ Icc l₁ r₁, |(F.orb (t + 1) θ).h - (F.orb t θ).h| ≤ 30 * (41 * F.s * F.ν) := by
    intro θ m
    have := M₁.h θ m
    rw [mul_zero, add_zero] at this
    linarith [S_small (A.stage.sub (s₁ m))]
  have P1 : ∀ θ ∈ Icc l₁ r₁, Phase F (F.orb (t + 1) θ) (1/10) (13/10) (30 * F.δ) (15/100) ∧
      19/10 * z ≤ 195/100 * (F.orb (t + 1) θ).Z ∧
      205/100 * (F.orb (t + 1) θ).Z ≤ 21/10 * z := by
    intro θ m
    obtain ⟨f1, f2⟩ := abs_le.mp (A.flat θ (s₁ m))
    obtain ⟨g1, g2⟩ := abs_le.mp (Z₁ θ m)
    obtain ⟨k1, k2⟩ := abs_le.mp (h₁ θ m)
    have h := A.h θ (s₁ m)
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith [h.1], by linarith [h.2]⟩⟩,
      by linarith, by linarith⟩
  obtain ⟨l₂, r₂, s₂, A₂, M₂, flat⟩ := A₁.half_one (fun θ m => (P1 θ m).1) (α := 19/10 * z)
    (β := 21/10 * z) (by linarith) (by linarith) (fun θ m => (P1 θ m).2)
  have lm : l₂ ∈ Icc l₂ r₂ := ⟨le_rfl, A₂.order⟩
  refine ⟨l₂, r₂, s₂.trans s₁, ⟨A₂, fun θ m => ?_, fun θ m => ?_, fun θ m => ?_⟩,
    fun θ m => ?_⟩
  · obtain ⟨p, Z2, _⟩ := M₂ θ m
    have zz := A.Z θ (s₁ (s₂ m))
    obtain ⟨g1, g2⟩ := abs_le.mp (Z₁ θ (s₂ m))
    obtain ⟨k1, k2⟩ := abs_le.mp Z2
    have p1 := mul_le_mul_of_nonneg_left p.1 d0.le
    have p2 := mul_le_mul_of_nonneg_left p.2 d0.le
    have u1 := mul_le_mul_of_nonneg_left b d0.le
    have u2 := mul_le_mul_of_nonneg_left zl0 d0.le
    have u3 := mul_le_mul_of_nonneg_left a d0.le
    change _ ≤ (F.orb (t + 1 + 1) θ).Z ∧ (F.orb (t + 1 + 1) θ).Z ≤ _
    constructor <;> nlinarith [zz.1, zz.2]
  · obtain ⟨_, _, h2⟩ := M₂ θ m
    have hh := A.h θ (s₁ (s₂ m))
    obtain ⟨g1, g2⟩ := abs_le.mp (h₁ θ (s₂ m))
    obtain ⟨k1, k2⟩ := abs_le.mp h2
    have := S_small (A₂.sub m)
    change _ ≤ (F.orb (t + 1 + 1) θ).h ∧ (F.orb (t + 1 + 1) θ).h ≤ _
    constructor <;> linarith [hh.1, hh.2]
  · obtain ⟨p, Z2, _⟩ := M₂ θ m
    obtain ⟨p', Z2', _⟩ := M₂ l₂ lm
    obtain ⟨g1, g2⟩ := abs_le.mp Z2
    obtain ⟨k1, k2⟩ := abs_le.mp Z2'
    obtain ⟨f1, f2⟩ := abs_le.mp (flat θ m l₂ lm)
    have p1 := mul_le_mul_of_nonneg_left p.1 d0.le
    have p2 := mul_le_mul_of_nonneg_left p.2 d0.le
    have q1 := mul_le_mul_of_nonneg_left p'.1 d0.le
    have q2 := mul_le_mul_of_nonneg_left p'.2 d0.le
    have u1 := mul_le_mul_of_nonneg_left b d0.le
    change |(F.orb (t + 1 + 1) θ).Z - (F.orb (t + 1 + 1) l₂).Z| ≤ _
    rw [abs_le]
    constructor <;> nlinarith
  · obtain ⟨p, Z2, _⟩ := M₂ θ m
    obtain ⟨g1, g2⟩ := abs_le.mp (Z₁ θ (s₂ m))
    obtain ⟨k1, k2⟩ := abs_le.mp Z2
    obtain ⟨f1, f2⟩ := abs_le.mp (A.flat θ (s₁ (s₂ m)))
    have p2 := mul_le_mul_of_nonneg_left p.2 d0.le
    have u1 := mul_le_mul_of_nonneg_left b d0.le
    change (F.orb (t + 1 + 1) θ).Z ≤ _
    nlinarith

lemma Begin.climb {hl hu : ℝ}
    (A : Begin F t l r (19/100 * F.δ) (21/100 * F.δ) hl hu) (c : 32 * F.δ ≤ hl)
    (e : hu ≤ 13/100) (n : ℕ) (cost : 10^4 * F.s * F.ν * n ≤ F.δ / 10^3) :
    (∃ m ≤ n, ∃ l' r', Icc l' r' ⊆ Icc l r ∧
      Begin F (t + 2 * m) l' r' (12/10 * F.δ - F.δ^2) (12/10 * F.δ + 5 * F.δ^2)
        (hl - 10^4 * F.s * F.ν * m) (hu + 10^4 * F.s * F.ν * m) ∧ 98/100 ≤ 3 * F.δ * m) ∨
    (∃ l' r', Icc l' r' ⊆ Icc l r ∧
      Begin F (t + 2 * n) l' r' (19/100 * F.δ + 19/100 * F.δ^2 * n)
        (21/100 * F.δ + 3 * F.δ^2 * n)
        (hl - 10^4 * F.s * F.ν * n) (hu + 10^4 * F.s * F.ν * n) ∧
        (F.orb (t + 2 * n) l').Z < 12/10 * F.δ) := by
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  have d2 : 0 < F.δ^2 := by positivity
  have dd : F.δ^2 ≤ F.δ / 10^10 := by nlinarith
  have sn := mul_pos F.s_pos F.ν_pos
  induction n with
  | zero =>
    refine Or.inr ⟨l, r, subset_rfl, ⟨A.stage, ?_, ?_, A.flat⟩, ?_⟩
    · simpa using A.Z
    · simpa using A.h
    · have := (A.Z l ⟨le_rfl, A.stage.order⟩).2
      simp only [mul_zero, add_zero]
      linarith
  | succ n ih =>
    push_cast at cost
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rcases ih (by linarith) with ⟨m, hm, x⟩ | ⟨l₁, r₁, s₁, A₁, low⟩
    · exact Or.inl ⟨m, by omega, x⟩
    have nn := mul_nonneg d2.le n0
    obtain ⟨l₂, r₂, s₂, A₂, rise⟩ := A₁.pair (by linarith) low.le (by linarith) (by linarith)
    have lm : l₂ ∈ Icc l₂ r₂ := ⟨le_rfl, A₂.stage.order⟩
    have step : t + 2 * (n + 1) = t + 2 * n + 2 := by ring
    by_cases top : 12/10 * F.δ ≤ (F.orb (t + 2 * (n + 1)) l₂).Z
    · refine Or.inl ⟨n + 1, le_rfl, l₂, r₂, s₂.trans s₁, ?_, ?_⟩
      · rw [step] at top ⊢
        have up : ∀ θ ∈ Icc l₂ r₂, (F.orb (t + 2 * n + 2) θ).Z ≤ 12/10 * F.δ + 5 * F.δ^2 := by
          intro θ m
          linarith [rise θ m]
        refine ⟨A₂.stage, fun θ m => ⟨?_, up θ m⟩, fun θ m => ?_, A₂.flat⟩
        · linarith [(abs_le.mp (A₂.flat θ m)).1]
        · have := A₂.h θ m
          push_cast
          constructor <;> linarith [this.1, this.2]
      · have u := (A₂.Z l₂ lm).2
        rw [step] at top
        push_cast
        have : 98/100 * F.δ ≤ 3 * F.δ * (n + 1) * F.δ := by nlinarith
        exact le_of_mul_le_mul_right this d0
    · push Not at top
      refine Or.inr ⟨l₂, r₂, s₂.trans s₁, ?_, top⟩
      rw [step]
      refine ⟨A₂.stage, fun θ m => ?_, fun θ m => ?_, A₂.flat⟩
      · have := A₂.Z θ m
        push_cast
        constructor <;> nlinarith [this.1, this.2, mul_nonneg d0.le nn]
      · have := A₂.h θ m
        push_cast
        constructor <;> linarith [this.1, this.2]

end LongTails.Proofs.SeparableLogisticLargeRuns.Par

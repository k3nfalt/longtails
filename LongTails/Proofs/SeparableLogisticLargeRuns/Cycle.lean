import LongTails.Proofs.SeparableLogisticLargeRuns.Blocks

namespace LongTails.Proofs.SeparableLogisticLargeRuns.Par

open Real Set SeparableLogisticPairRuns

variable {F : Par} {θ θ' : ℝ} {t : ℕ} {l r : ℝ}

lemma first_step (θ : ℝ) : (F.orb 1 θ).v = (θ - F.δ * (2 - F.μ)) / 2 ∧
    (F.orb 1 θ).Z = -(F.δ * (1 - F.μ / 2)) ∧ (F.orb 1 θ).h = F.S θ / 2 := by
  have half : wt 0 = 1/2 := by norm_num [wt]
  have e : F.orb 1 θ = F.next θ ⟨0, 0, 0⟩ := rfl
  rw [e]
  simp only [next, p, q, r, x, y, mul_zero, sub_zero, half]
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma start_ready (hθ : θ ∈ F.Range) :
    Ready (F.orb 1 θ) (24/100) (43/100) (202/1000) ∧ |(F.orb 1 θ).Z| ≤ 1/4000 := by
  obtain ⟨a, b⟩ := θ_mem hθ
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := small_numbers hθ
  obtain ⟨v, Z, h⟩ := F.first_step θ
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  have z : |(F.orb 1 θ).Z| ≤ 1/4000 := by
    rw [Z, abs_le]
    constructor <;> linarith
  refine ⟨⟨⟨?_, ?_⟩, by linarith, ?_, ?_⟩, z⟩
  · rw [v]; linarith
  · rw [v]; linarith
  · rw [h]; linarith
  · rw [h]; linarith

lemma start_orbit (θ : ℝ) : F.orb 4 θ = F.reset θ (F.orb 1 θ) := by
  rw [show 4 = 1 + 1 + 1 + 1 by norm_num, orb_succ, orb_succ, orb_succ]; rfl

lemma start_value (hθ : θ ∈ F.Range) :
    |(F.orb 4 θ).v - (3/2 * θ - 1 - F.δ * (2 - 3/2 * F.μ))| ≤ 20 * F.ν ∧
      |(F.orb 4 θ).Z - F.δ * (-2 + 3/2 * F.μ)| ≤ 20 * F.δ * F.ν ∧
      |(F.orb 4 θ).h - 3/2 * F.S θ| ≤ 20 * F.S θ * F.ν := by
  obtain ⟨G, z⟩ := F.start_ready hθ
  obtain ⟨⟨v, Z, h⟩, _⟩ := reset_value hθ G z
  obtain ⟨v1, Z1, h1⟩ := F.first_step θ
  rw [start_orbit]
  rw [v1] at v
  rw [Z1] at Z
  rw [h1] at h
  refine ⟨?_, ?_, ?_⟩
  · convert v using 2; ring
  · convert Z using 2; ring
  · convert h using 2; ring

lemma start_tight (hθ : θ ∈ F.Range) (hθ' : θ' ∈ F.Range) :
    Tight F.δ θ θ' (F.orb 4 θ).v (F.orb 4 θ').v (F.orb 4 θ) (F.orb 4 θ') := by
  obtain ⟨G, z⟩ := F.start_ready hθ
  obtain ⟨G', z'⟩ := F.start_ready hθ'
  obtain ⟨v1, Z1, h1⟩ := F.first_step θ
  obtain ⟨v2, Z2, h2⟩ := F.first_step θ'
  have d0 := F.δ_pos
  have K0 := abs_nonneg (θ - θ')
  have dK := mul_nonneg d0.le K0
  have S := S_diff hθ hθ'
  have q := abs_le.mp (le_refl |θ - θ'|)
  have ev : (F.orb 1 θ).v - (F.orb 1 θ').v = (θ - θ') / 2 := by rw [v1, v2]; ring
  have eZ : (F.orb 1 θ).Z - (F.orb 1 θ').Z = 0 := by rw [Z1, Z2]; ring
  have eh : |(F.orb 1 θ).h - (F.orb 1 θ').h| ≤ |θ - θ'| / 10^10 := by
    rw [h1, h2]
    rw [abs_le] at *
    constructor <;> linarith
  have C : Close |θ - θ'| θ θ' (F.orb 1 θ) (F.orb 1 θ') := by
    refine ⟨?_, ?_, eh.trans (by linarith), le_rfl⟩
    · rw [ev, abs_le]; constructor <;> linarith
    · rw [eZ, abs_zero]; exact K0
  obtain ⟨Sv, SZ, Sh⟩ := reset_diff hθ hθ' C G G' z z'
  rw [← start_orbit, ← start_orbit] at Sv SZ Sh
  have big : |θ - θ'| ≤ |(F.orb 4 θ).v - (F.orb 4 θ').v| := by
    have far : |((F.orb 4 θ).v - (F.orb 4 θ').v) - 3/2 * (θ - θ')| ≤ |θ - θ'| / 10 := by
      rw [ev] at Sv
      rw [abs_le] at *
      constructor <;> linarith
    have := abs_sub_abs_le_abs_sub (3/2 * (θ - θ')) ((F.orb 4 θ).v - (F.orb 4 θ').v)
    rw [abs_sub_comm (3/2 * (θ - θ')), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3/2)] at this
    linarith
  have dbig := mul_le_mul_of_nonneg_left big d0.le
  refine ⟨?_, ?_, big⟩
  · rw [eZ] at SZ
    rw [abs_le] at *
    constructor <;> linarith
  · refine le_trans ?_ big
    rw [abs_le] at *
    constructor <;> linarith

variable (F) in
lemma start : Stage F 4 false (2/3 + 12/10 * F.δ) (2/3 + 15/10 * F.δ) := by
  have d0 := F.δ_pos
  have n := F.ν_δ
  have m0 := F.μ_pos
  have m1 := F.μ_le
  norm_num at m1
  have dm := mul_pos d0 m0
  have dm' : F.δ * F.μ ≤ F.δ / 1000 := by nlinarith
  have o : 2/3 + 12/10 * F.δ ≤ 2/3 + 15/10 * F.δ := by linarith
  refine ⟨subset_rfl, o, Or.inl ⟨?_, ?_⟩, fun θ m θ' m' => start_tight m m', fun θ m i hi => ?_⟩
  · have v := abs_le.mp (start_value (F := F) ⟨le_rfl, o⟩).1
    change (F.orb 4 _).v ≤ _
    linarith [v.2]
  · have v := abs_le.mp (start_value (F := F) ⟨o, le_rfl⟩).1
    change _ ≤ (F.orb 4 _).v
    linarith [v.1]
  · obtain ⟨G, z⟩ := F.start_ready m
    obtain ⟨_, l1, l2, l3, _⟩ := reset_value m G z
    have d1 := F.δ_le
    norm_num at d1
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · refine Or.inl ?_
      have : F.p (F.orb 0 θ) = 1/2 := by norm_num [orb, p, x, wt]
      rw [this]; linarith
    · exact l1
    · rw [show 2 = 1 + 1 by norm_num, orb_succ]; exact l2
    · rw [show 3 = 1 + 1 + 1 by norm_num, orb_succ, orb_succ]; exact l3

structure Count (F : Par) (j N : ℕ) : Prop where
  rounds : F.μ * j = 12/10
  tall : F.δ ≤ F.s * j
  low : F.s * (j + 2) ≤ 1/10^4
  quiet : F.ν * (j + 2) ≤ 1/10^10
  room : F.s * N ≤ 1/10^4

variable {j N : ℕ}

structure Prep (F : Par) (n : ℕ) (l r : ℝ) : Prop where
  stage : Stage F (4 + 4 * n) false l r
  Z : ∀ θ ∈ Icc l r, |(F.orb (4 + 4 * n) θ).Z - F.δ * (-2 + 3/2 * F.μ + F.μ * n)| ≤
    60 * F.δ * (F.ν * (n + 1))
  h : ∀ θ ∈ Icc l r, (F.orb (4 + 4 * n) θ).h ∈ Icc (38 * F.s * (n + 1)) (42 * F.s * (n + 2))

lemma Prep.phase {n : ℕ} (C : Count F j N) (A : Prep F n l r) (hn : n ≤ j) :
    (∀ θ ∈ Icc l r, Phase F (F.orb (4 + 4 * n) θ) (-(201/100)) (-(79/100)) 0 (1/100)) ∧
      60 * F.δ * (F.ν * (n + 1)) ≤ F.δ / 10^8 := by
  have d0 := F.δ_pos
  have m0 := F.μ_pos
  have m1 := F.μ_le
  norm_num at m1
  have s0 := F.s_pos
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have nj : (n:ℝ) ≤ j := by exact_mod_cast hn
  have e1 : F.μ * n ≤ 12/10 := (mul_le_mul_of_nonneg_left nj m0.le).trans C.rounds.le
  have e0 : 0 ≤ F.μ * n := by positivity
  have q : F.ν * (n + 1) ≤ 1/10^10 :=
    (mul_le_mul_of_nonneg_left (by linarith) F.ν_pos.le).trans C.quiet
  have err : 60 * F.δ * (F.ν * (n + 1)) ≤ F.δ / 10^8 := by
    calc
      _ ≤ 60 * F.δ * (1/10^10) := mul_le_mul_of_nonneg_left q (by positivity)
      _ ≤ _ := by linarith
  have top : F.s * (n + 2) ≤ 1/10^4 :=
    (mul_le_mul_of_nonneg_left (by linarith) s0.le).trans C.low
  refine ⟨fun θ m => ⟨?_, ?_⟩, err⟩
  · obtain ⟨z0, z1⟩ := abs_le.mp ((A.Z θ m).trans err)
    have a := mul_le_mul_of_nonneg_left
      (by linarith : -2 + 3/2 * F.μ + F.μ * n ≤ -(795/1000)) d0.le
    have b := mul_le_mul_of_nonneg_left
      (by linarith : (-2:ℝ) ≤ -2 + 3/2 * F.μ + F.μ * n) d0.le
    constructor <;> linarith
  · obtain ⟨h0, h1⟩ := A.h θ m
    refine ⟨le_trans (by positivity) h0, ?_⟩
    linarith

lemma prepared (C : Count F j N) (n : ℕ) (hn : n ≤ j) : ∃ l r, Prep F n l r := by
  have d0 := F.δ_pos
  have n0 := F.ν_pos
  have n1 := F.ν_le
  norm_num at n1
  have dn := mul_pos d0 n0
  have s0 := F.s_pos
  have sn : F.s * F.ν ≤ F.s / 10^10 := by nlinarith
  have sn0 := mul_pos s0 n0
  induction n with
  | zero =>
    refine ⟨_, _, F.start, fun θ m => ?_, fun θ m => ?_⟩
    · have := (start_value m).2.1
      simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, mul_one]
      linarith
    · obtain ⟨a, b⟩ := S_mem m
      have e := mul_le_mul_of_nonneg_right b n0.le
      have h := abs_le.mp (start_value m).2.2
      simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, mul_one]
      constructor <;> linarith [h.1, h.2]
  | succ n ih =>
    obtain ⟨l, r, A⟩ := ih (by omega)
    obtain ⟨P, err⟩ := A.phase C (by omega)
    have d1 := F.δ_le
    norm_num at d1
    obtain ⟨l₁, r₁, s₁, A₁, M₁⟩ := A.stage.triple (fun θ m =>
      ⟨⟨by linarith [(P θ m).Z.1], by linarith [(P θ m).Z.2]⟩,
        ⟨(P θ m).h.1, by linarith [(P θ m).h.2]⟩⟩)
    have m0 := F.μ_pos
    have m1 := F.μ_le
    norm_num at m1
    have dm := mul_pos d0 m0
    have dm' : F.δ * F.μ ≤ F.δ / 1000 := by nlinarith
    have dn' : F.δ * F.ν ≤ F.δ / 10^10 := by nlinarith
    have s1 := F.s_le
    norm_num at s1
    have P₁ : ∀ θ ∈ Icc l₁ r₁,
        Phase F (F.orb (4 + 4 * n + 3) θ) (-(31/10)) (-(7/10)) 0 (15/100) := by
      intro θ m
      have p := P θ (s₁ m)
      obtain ⟨z0, z1⟩ := abs_le.mp (M₁.Z θ m)
      obtain ⟨h0, h1⟩ := abs_le.mp (M₁.h θ m)
      obtain ⟨a, b⟩ := S_mem (A₁.sub m)
      have e := mul_le_mul_of_nonneg_right b n0.le
      exact ⟨⟨by linarith [p.Z.1], by linarith [p.Z.2]⟩,
        ⟨by linarith [p.h.1], by linarith [p.h.2]⟩⟩
    obtain ⟨l₂, r₂, s₂, A₂, M₂⟩ := A₁.single P₁
    refine ⟨l₂, r₂, A₂, fun θ m => ?_, fun θ m => ?_⟩
    · have z := abs_le.mp (A.Z θ (s₁ (s₂ m)))
      have z' := abs_le.mp (M₁.Z θ (s₂ m))
      have z'' := abs_le.mp (M₂.Z θ m)
      change |(F.orb (4 + 4 * n + 3 + 1) θ).Z - _| ≤ _
      push_cast
      rw [abs_le]
      constructor <;> linarith [z.1, z.2, z'.1, z'.2, z''.1, z''.2]
    · have h := A.h θ (s₁ (s₂ m))
      have h' := abs_le.mp (M₁.h θ (s₂ m))
      have h'' := abs_le.mp (M₂.h θ m)
      obtain ⟨a, b⟩ := S_mem (A₂.sub m)
      have e := mul_le_mul_of_nonneg_right b n0.le
      change (F.orb (4 + 4 * n + 3 + 1) θ).h ∈ _
      push_cast
      constructor <;> linarith [h.1, h.2, h'.1, h'.2, h''.1, h''.2]

lemma opening (C : Count F j N) : ∃ t l r,
    Begin F t l r (19/100 * F.δ) (21/100 * F.δ) (33 * F.δ) (1/10) := by
  obtain ⟨l, r, A⟩ := prepared C j le_rfl
  obtain ⟨P, err⟩ := A.phase C le_rfl
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  have n0 := F.ν_pos
  have n1 := F.ν_le
  have n2 := F.tiny
  norm_num at n1
  have dn := mul_pos d0 n0
  have dn' : F.δ * F.ν ≤ F.δ / 10^10 := by nlinarith
  have d2 : 0 < F.δ^2 := by positivity
  have dt : F.δ * F.ν ≤ F.δ^2 / 10^10 := by nlinarith
  have m0 := F.μ_pos
  have m1 := F.μ_le
  norm_num at m1
  have dm := mul_pos d0 m0
  have dm' : F.δ * F.μ ≤ F.δ / 1000 := by nlinarith
  have s0 := F.s_pos
  have sn : F.s * F.ν ≤ F.δ / 10^10 := by
    have := F.ν_δ
    have := F.s_le
    norm_num at this
    nlinarith
  obtain ⟨l₁, r₁, s₁, A₁, M₁⟩ := A.stage.single (fun θ m =>
    ⟨⟨by linarith [(P θ m).Z.1], by linarith [(P θ m).Z.2]⟩,
      ⟨(P θ m).h.1, by linarith [(P θ m).h.2]⟩⟩)
  have round : F.δ * (F.μ * j) = F.δ * (12/10) := by rw [C.rounds]
  refine ⟨_, l₁, r₁, A₁, fun θ m => ?_, fun θ m => ?_, fun θ m => ?_⟩
  · have z := abs_le.mp ((A.Z θ (s₁ m)).trans err)
    have z' := abs_le.mp (M₁.Z θ m)
    constructor <;> linarith [z.1, z.2, z'.1, z'.2]
  · have h := A.h θ (s₁ m)
    have h' := abs_le.mp (M₁.h θ m)
    obtain ⟨a, b⟩ := S_mem (A₁.sub m)
    have e := mul_le_mul_of_nonneg_right b n0.le
    have t := C.tall
    have u := C.low
    constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  · have f := abs_le.mp (M₁.flat θ m l₁ ⟨le_rfl, A₁.order⟩)
    have z := abs_le.mp (M₁.Z θ m)
    have z' := abs_le.mp (M₁.Z l₁ ⟨le_rfl, A₁.order⟩)
    rw [abs_le]
    constructor <;> linarith [f.1, f.2, z.1, z.2, z'.1, z'.2]

lemma Begin.block {u : ℝ}
    (A : Begin F t l r (19/100 * F.δ) (21/100 * F.δ) (33 * F.δ) u) (hu : u ≤ 12/100) :
    ∃ t' l' r', Begin F t' l' r' (19/100 * F.δ) (21/100 * F.δ) (33 * F.δ) (u + 43 * F.s) ∧
      (t:ℝ) + 6/10 / F.δ ≤ t' := by
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  have n0 := F.ν_pos
  have n1 := F.ν_le
  have n2 := F.tiny
  norm_num at n1
  have s0 := F.s_pos
  have s1 := F.s_le
  norm_num at s1
  have sn0 := mul_pos s0 n0
  have dn := mul_pos d0 n0
  have d2 : 0 < F.δ^2 := by positivity
  have dd : F.δ^2 ≤ F.δ / 10^10 := by nlinarith
  have dt : F.δ * F.ν ≤ F.δ^2 / 10^10 := by nlinarith
  have dn' : F.δ * F.ν ≤ F.δ / 10^10 := by linarith
  have m0 := F.μ_pos
  have m1 := F.μ_le
  norm_num at m1
  have dm := mul_pos d0 m0
  have dm' : F.δ * F.μ ≤ F.δ / 1000 := by nlinarith
  obtain ⟨n, hn⟩ : ∃ n, n = ⌈7 / F.δ⌉₊ := ⟨_, rfl⟩
  have lo : 7 ≤ F.δ * n := by
    have := Nat.le_ceil (7 / F.δ)
    rw [← hn, div_le_iff₀ d0] at this
    linarith
  have hi : F.δ * n ≤ 8 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 7 / F.δ)).le
    rw [← hn] at this
    have e := mul_le_mul_of_nonneg_left this d0.le
    rw [mul_add, mul_div_cancel₀ _ d0.ne'] at e
    linarith
  have drift : F.ν * n ≤ F.δ / 10^9 := by
    have e := mul_le_mul_of_nonneg_right n2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have : F.δ^2 / 10^10 * n = F.δ * (F.δ * n) / 10^10 := by ring
    nlinarith
  have drift' : 10^4 * F.s * F.ν * n ≤ F.s * F.δ / 10^5 := by
    have e := mul_le_mul_of_nonneg_left drift s0.le
    linarith
  have sd : F.s * F.δ ≤ F.δ := by nlinarith
  have sd' : F.s * F.δ ≤ F.s := by nlinarith
  rcases A.climb (by linarith) (by linarith) n (by linarith) with
    ⟨m, hm, l₁, r₁, _, A₁, long⟩ | ⟨l₁, r₁, _, A₁, low⟩
  · have mn : (m:ℝ) ≤ n := by exact_mod_cast hm
    have cost : 10^4 * F.s * F.ν * m ≤ F.s * F.δ / 10^5 :=
      (mul_le_mul_of_nonneg_left mn (by positivity)).trans drift'
    have cost0 : 0 ≤ 10^4 * F.s * F.ν * m := by positivity
    obtain ⟨l₂, r₂, s₂, A₂, M⟩ := A₁.stage.return (fun θ m => by
      have z := A₁.Z θ m
      have h := A₁.h θ m
      exact ⟨⟨by linarith [z.1], by linarith [z.2]⟩, ⟨by linarith [h.1], by linarith [h.2]⟩⟩)
    refine ⟨_, l₂, r₂, ⟨A₂, fun θ m => ?_, fun θ m => ?_, fun θ m => ?_⟩, ?_⟩
    · have z := A₁.Z θ (s₂ m)
      have z' := abs_le.mp (M.Z θ m)
      constructor <;> linarith [z.1, z.2, z'.1, z'.2]
    · have h := A₁.h θ (s₂ m)
      have h' := abs_le.mp (M.h θ m)
      obtain ⟨a, b⟩ := S_mem (A₂.sub m)
      have e := mul_le_mul_of_nonneg_right b n0.le
      have sn : F.s * F.ν ≤ F.s / 10^10 := by nlinarith
      constructor <;> linarith [h.1, h.2, h'.1, h'.2]
    · have f := abs_le.mp (M.flat θ m l₂ ⟨le_rfl, A₂.order⟩)
      have z := abs_le.mp (M.Z θ m)
      have z' := abs_le.mp (M.Z l₂ ⟨le_rfl, A₂.order⟩)
      rw [abs_le]
      constructor <;> linarith [f.1, f.2, z.1, z.2, z'.1, z'.2]
    · push_cast
      have : 6/10 / F.δ ≤ 2 * m := by rw [div_le_iff₀ d0]; linarith
      linarith
  · have z := (A₁.Z l₁ ⟨le_rfl, A₁.stage.order⟩).1
    have e := mul_le_mul_of_nonneg_left lo d0.le
    have : F.δ^2 * n = F.δ * (F.δ * n) := by ring
    linarith

lemma blocks (C : Count F j N) (i : ℕ) (hi : i ≤ N) : ∃ t l r,
    Begin F t l r (19/100 * F.δ) (21/100 * F.δ) (33 * F.δ) (1/10 + 43 * F.s * i) ∧
      6/10 / F.δ * i ≤ t := by
  induction i with
  | zero =>
    obtain ⟨t, l, r, A⟩ := opening C
    exact ⟨t, l, r, by simpa using A, by simp⟩
  | succ i ih =>
    obtain ⟨t, l, r, A, long⟩ := ih (by omega)
    have iN : (i:ℝ) ≤ N := by exact_mod_cast (by omega : i ≤ N)
    have := (mul_le_mul_of_nonneg_left iN F.s_pos.le).trans C.room
    obtain ⟨t', l', r', A', more⟩ := A.block (by linarith)
    refine ⟨t', l', r', ?_, ?_⟩
    · convert A' using 1
      push_cast
      ring
    · push_cast
      linarith

theorem alive (C : Count F j N) : ∃ θ ∈ F.Range, ∀ t : ℕ, (t:ℝ) < 6/10 / F.δ * N →
    F.Alive θ (F.orb t θ) := by
  obtain ⟨t, l, r, A, long⟩ := blocks C N le_rfl
  have m : l ∈ Icc l r := ⟨le_rfl, A.stage.order⟩
  exact ⟨l, A.stage.sub m, fun i hi => A.stage.past l m i (by exact_mod_cast hi.trans_le long)⟩

end LongTails.Proofs.SeparableLogisticLargeRuns.Par

import LongTails.Proofs.EnvelopeDescent

namespace LongTails.Proofs.EnvelopeSearch

open LongTails.Setups.EnvelopeSaddle LongTails.Algorithms.AdaptiveSaddle EnvelopeScale

noncomputable section

variable {p : Params} {Δ c : ℝ}

lemma regular (hp : Shape p.toProfile) (hd : 0 < Δ) (hc : 0 < c) :
    Regular (instanceBounds p Δ c) := by
  refine ⟨⟨hp.grad, hp.curv, hp.risk, hp.half, mul_nonneg hc.le hp.nonneg,
    fun s hs => mul_pos hc (hp.pos s hs),
    fun _ hx _ hy h => mul_le_mul_of_nonneg_left (hp.mono hx hy h) hc.le, ?_⟩, hd⟩
  intro s r hs hr
  change s * (c * p.ℓ r) ≤ r * (c * p.ℓ s)
  linarith [mul_le_mul_of_nonneg_left (hp.ratio s r hs hr) hc.le]

def depth (p : Params) : ℕ := Nat.size p.K + p.B + 13

lemma depth_bound (p : Params) : p.K + p.B + 13 ≤ 2 ^ depth p := by
  have h (n : ℕ) : p.K + n ≤ 2 ^ (Nat.size p.K + n) := by
    induction n with
    | zero => simpa using (Nat.lt_size_self p.K).le
    | succ n ih =>
      rw [← Nat.add_assoc (Nat.size p.K) n 1, pow_succ]
      have hpos : 0 < 2 ^ (Nat.size p.K + n) := by positivity
      omega
  simpa [depth, Nat.add_assoc] using h (p.B + 13)

lemma scale_pos (hp : Shape p.toProfile) (j : ℤ) : 0 < scale p.toPublic j := by
  have h := hp.grad
  have h' := hp.curv
  unfold scale
  positivity

lemma gap_pos (hp : Shape p.toProfile) (hb : band p Δ) : 0 < Δ := by
  have h := hp.grad
  have h' := hp.curv
  exact lt_of_lt_of_le (by positivity) hb.1

lemma cap_high (hp : Shape p.toProfile) (hb : band p Δ) :
    4096 * Δ < scale p.toPublic (2 ^ depth p) := by
  have hg := hp.grad
  have hd := hp.curv
  have ha : 0 < p.ε ^ 2 / p.δ := by positivity
  have hk : (p.K + 13 : ℕ) ≤ 2 ^ depth p := by have := depth_bound p; omega
  have he := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  rw [pow_add] at he
  unfold scale
  rw [show (2 : ℤ) ^ depth p = ((2 ^ depth p : ℕ) : ℤ) by norm_cast, zpow_natCast]
  have h := mul_le_mul_of_nonneg_left he ha.le
  linarith [hb.2, gap_pos hp hb]

private lemma castpow (n : ℕ) : (2 : ℤ) ^ n = ((2 ^ n : ℕ) : ℤ) := by norm_cast

set_option maxHeartbeats 600000 in
lemma cap_low (hp : Shape p.toProfile) (hb : band p Δ) (hB : 0 < p.B) :
    scale p.toPublic (-(2 ^ depth p)) ≤ Δ / p.B := by
  have hg := hp.grad
  have hd := hp.curv
  have hk : p.K + p.B ≤ 2 ^ depth p := by have := depth_bound p; omega
  have hpow : (p.B : ℝ) ≤ 2 ^ p.B := by exact_mod_cast (Nat.lt_two_pow_self (n := p.B)).le
  have hA := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  rw [pow_add] at hA
  have hmul := (mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 ^ p.K)).trans hA
  unfold scale
  rw [zpow_neg, ← div_eq_mul_inv, castpow, zpow_natCast]
  refine le_trans ?_ (div_le_div_of_nonneg_right hb.1 (by positivity : (0 : ℝ) ≤ p.B))
  rw [div_div (p.ε ^ 2 / p.δ) (2 ^ p.K) (p.B : ℝ)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hmul

def ready (p : Params) (Δ : ℝ) : Phase p.toPublic → Prop
  | .high k => k ≤ depth p
  | .low k => k ≤ depth p ∧ Δ / p.B < scale p.toPublic (2 ^ k)
  | .bisect j k => k ≤ depth p ∧ scale p.toPublic j ≤ 4096 * Δ ∧
      Δ / p.B < scale p.toPublic (j + 2 ^ (k + 1))
  | .work _ h => Δ / p.B / 2 ≤ h

def effort (p : Params) : Phase p.toPublic → ℕ
  | .high k => 2 * (depth p - k) + depth p + 3
  | .low k => 2 * (depth p - k) + depth p + 2
  | .bisect _ k => k + 1
  | .work _ _ => 0

def potential (p : Params) (Δ : ℝ) (f : Point p.toPublic → ℝ) (a : Phase p.toPublic) : ℝ :=
  match a with
  | .work x h => f x - f 0 + Δ + h / 4096
  | _ => 2 * Δ + effort p a * (Δ / p.B / 8192)

lemma stake_pos (hp : Shape p.toProfile) (hb : band p Δ) (hB : 0 < p.B)
    {a : Phase p.toPublic} (ha : ready p Δ a) : 0 < stake a := by
  cases a with
  | high | low | bisect => exact scale_pos hp _
  | work x h =>
    have hd := gap_pos hp hb
    exact lt_of_lt_of_le (by positivity : 0 < Δ / p.B / 2) ha

lemma positive (hp : Shape p.toProfile) (hb : band p Δ) (hB : 0 < p.B)
    {f : Point p.toPublic → ℝ} (hgap : ∀ x, f 0 - f x ≤ Δ)
    {a : Phase p.toPublic} (ha : ready p Δ a) : 0 < potential p Δ f a := by
  have hd := gap_pos hp hb
  have hs := stake_pos hp hb hB ha
  cases a with
  | high | low | bisect => simp only [potential]; positivity
  | work x h =>
    change 0 < h at hs
    simp only [potential]
    linarith [hgap x]

lemma narrow_ready {j : ℤ} {k : ℕ} (hk : k ≤ depth p)
    (hl : scale p.toPublic j ≤ 4096 * Δ)
    (hr : Δ / p.B < scale p.toPublic (j + 2 ^ k)) (f : Point p.toPublic → ℝ) :
    ready p Δ (narrow p.toPublic j k) ∧
    potential p Δ f (narrow p.toPublic j k) ≤ 2 * Δ + k * (Δ / p.B / 8192) := by
  cases k with
  | zero =>
    have he : scale p.toPublic (j + 2 ^ 0) = 2 * scale p.toPublic j := by
      unfold scale
      rw [pow_zero, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    rw [he] at hr
    simp only [narrow, ready, potential, Nat.cast_zero, zero_mul]
    constructor <;> linarith
  | succ k =>
    exact ⟨⟨by omega, hl, hr⟩, le_rfl⟩

private lemma no {q : Prop} [Decidable q] (h : ¬ decide q = true) : ¬ q :=
  fun hh => h (decide_eq_true hh)

lemma progress (hp : Shape p.toProfile) (hb : band p Δ) (hB : 0 < p.B)
    {f : Point p.toPublic → ℝ} (hgap : ∀ x, f 0 - f x ≤ Δ)
    {a : Phase p.toPublic} (ha : ready p Δ a) {z : Point p.toPublic}
    (hbad : ¬ f z + stake a / 4096 ≤ f (anchor a) → Δ / p.B < stake a) :
    let a' := advance (p := p.toPublic) z (decide (f z + stake a / 4096 ≤ f (anchor a))) a
    ready p Δ a' ∧ potential p Δ f a' + Δ / p.B / 8192 ≤ potential p Δ f a := by
  have hd := gap_pos hp hb
  have hd' : 0 < Δ / p.B / 8192 := by positivity
  have rank {n m : ℕ} (h : n < m) :
      2 * Δ + n * (Δ / p.B / 8192) + Δ / p.B / 8192 ≤ 2 * Δ + m * (Δ / p.B / 8192) := by
    have hh : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hh hd'.le]
  dsimp only
  cases a with
  | high k =>
    change k ≤ depth p at ha
    simp only [advance, anchor, stake] at hbad ⊢
    split_ifs with h <;> first | replace h := of_decide_eq_true h | replace h := no h
    · have hk : k < depth p := lt_of_le_of_ne ha (by
        intro he
        subst k
        linarith [cap_high hp hb, hgap z])
      exact ⟨hk, rank (show 2 * (depth p - (k + 1)) + depth p + 3 <
        2 * (depth p - k) + depth p + 3 by omega)⟩
    · exact ⟨⟨ha, hbad h⟩, rank (show 2 * (depth p - k) + depth p + 2 <
        2 * (depth p - k) + depth p + 3 by omega)⟩
  | low k =>
    obtain ⟨hk, hu⟩ := ha
    simp only [advance, anchor, stake] at hbad ⊢
    split_ifs with h <;> first | replace h := of_decide_eq_true h | replace h := no h
    · have he : -(2 ^ k : ℤ) + 2 ^ (k + 1) = 2 ^ k := by ring
      refine ⟨⟨hk, by linarith [hgap z], by rw [he]; exact hu⟩,
        rank (show k + 1 < 2 * (depth p - k) + depth p + 2 by omega)⟩
    · have hlt : k < depth p := lt_of_le_of_ne hk (by
        intro he
        subst k
        exact (hbad h).not_ge (cap_low hp hb hB))
      exact ⟨hlt, rank (show 2 * (depth p - (k + 1)) + depth p + 3 <
        2 * (depth p - k) + depth p + 2 by omega)⟩
  | bisect j k =>
    obtain ⟨hk, hl, hr⟩ := ha
    simp only [advance, anchor, stake] at hbad ⊢
    have hn (i : ℤ) (hi : scale p.toPublic i ≤ 4096 * Δ)
        (hi' : Δ / p.B < scale p.toPublic (i + 2 ^ k)) :
        ready p Δ (narrow p.toPublic i k) ∧
        potential p Δ f (narrow p.toPublic i k) + Δ / p.B / 8192 ≤
          potential p Δ f (.bisect j k) := by
      obtain ⟨h₁, h₂⟩ := narrow_ready hk hi hi' f
      exact ⟨h₁, (add_le_add h₂ le_rfl).trans (rank (Nat.lt_succ_self k))⟩
    split_ifs with h <;> first | replace h := of_decide_eq_true h | replace h := no h
    · exact hn _ (by linarith [hgap z]) (by rw [show j + (2 : ℤ) ^ k + 2 ^ k = j + 2 ^ (k + 1) by ring]; exact hr)
    · exact hn _ hl (hbad h)
  | work x h =>
    change Δ / p.B / 2 ≤ h at ha
    simp only [advance, stake, anchor] at hbad ⊢
    split_ifs with hi <;> first | replace hi := of_decide_eq_true hi | replace hi := no hi
    · exact ⟨ha, by simp only [potential]; linarith⟩
    · specialize hbad hi
      exact ⟨by change Δ / p.B / 2 ≤ h / 2; linarith, by simp only [potential]; linarith⟩

end

end LongTails.Proofs.EnvelopeSearch

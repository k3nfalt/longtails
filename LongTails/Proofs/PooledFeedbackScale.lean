import LongTails.Proofs.PooledFeedbackFacets

open LongTails.Setups.PooledErrorFeedback

namespace LongTails.Proofs.PooledFeedback

variable {k b m : ℕ}

lemma choose_shape (p : Params) (hp : valid p)
    (hk : k+1 = ⌊Real.sqrt (p.L * p.R ^ 2 / p.ε) / 128⌋₊)
    (hm : m = 1 + ⌊p.D * p.R / (64 * p.ε * Real.sqrt (k+1 : ℕ))⌋₊) :
    ∃ a : Shape k, a.L = p.L ∧ a.R = p.R ∧ 4 * p.ε < a.c * a.a ∧
      ((m : ℝ)-1) * (4*a.c) ≤ p.D := by
  obtain ⟨hL,hR,hD,he⟩ := hp
  let K : ℝ := (k : ℝ) + 1
  have hK : 0 < K := by unfold K; positivity
  have hkh : K = ((k+1 : ℕ) : ℝ) := by simp [K]
  have hs := Real.sq_sqrt hK.le
  have hn : K ≤ Real.sqrt (p.L * p.R ^ 2 / p.ε) / 128 := by
    rw [hkh, hk]
    exact Nat.floor_le (by positivity)
  have hx := pow_le_pow_left₀ hK.le hn 2
  rw [div_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by norm_num),
    le_div_iff₀ he] at hx
  let a := p.R / (2 * Real.sqrt K)
  let δ := a / (16 * K)
  let c := 16 * p.ε * Real.sqrt K / p.R
  have ha : 0 < a := by unfold a; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hc : 0 < c := by unfold c; positivity
  have hr : K * a ^ 2 = (p.R / 2) ^ 2 := by
    unfold a
    rw [div_pow, mul_pow, hs]
    field_simp
  have ht : K * δ = a / 16 := by unfold δ; field_simp
  have hw : 16 * c ≤ p.L * δ := by
    unfold c δ a
    field_simp
    nlinarith only [hx, congrArg (fun x => p.ε * K * x) hs, mul_pos he (sq_pos_of_pos hK)]
  refine ⟨⟨p.L,p.R,a,δ,c,hL,hR,ha,hδ,hc,hr,ht,hw⟩,rfl,rfl,?_,?_⟩
  · change 4 * p.ε < c * a
    have hh : c * a = 8 * p.ε := by unfold a c; field_simp; ring
    linarith
  · change ((m : ℝ)-1) * (4*c) ≤ p.D
    rw [hm, Nat.cast_add, Nat.cast_one, add_comm, add_sub_cancel_right, ← hkh]
    have hh := Nat.floor_le (by positivity : 0 ≤ p.D * p.R / (64 * p.ε * Real.sqrt K))
    apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 4*c))
    unfold c
    field_simp
    linarith

lemma count_bound (a : Shape k) {d : ℕ} (hb : b < (k+1)*m)
    (hd : 2 ^ 20 * ((k+1)*m + 1) * (k+1) ^ 5 ≤ d) :
    k+1 ≤ d ∧ 2 * (((k+1)*(b+1) : ℕ) : ℝ) * (k+1 : ℕ) *
        ((3*a.R)^2 / a.δ^2) + (k+1 : ℕ) ≤ d := by
  let K : ℝ := (k : ℝ) + 1
  have hK : 1 ≤ K := by simp [K]
  have hδ := a.hδ
  have hr := a.radius
  have hs := a.spacing
  have he : (3*a.R)^2 / a.δ^2 = 9216*K^3 := by
    apply (div_eq_iff (by positivity)).mpr
    unfold K
    linarith only [hr, congrArg (fun x => ((k : ℝ)+1) * x ^ 2) hs]
  have hl : 2 ^ 20 * (b+1) * (k+1) ^ 5 ≤ d := by
    apply le_trans _ hd
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hl' : (2:ℝ)^20 * (b+1) * K^5 ≤ d := by unfold K; exact_mod_cast hl
  have ht : K ≤ K ^ 5 := by simpa using pow_le_pow_right₀ hK (by decide : 1 ≤ 5)
  have hg : K ≤ (b+1) * K^5 := by
    linarith only [ht, mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (pow_nonneg (by linarith : 0 ≤ K) 5)]
  constructor
  · have h : (k : ℝ)+1 ≤ d := by
      change K ≤ _
      linarith only [hK,hg,hl']
    exact_mod_cast h
  · rw [he]
    push_cast
    unfold K at *
    linarith only [hg,hl',hK]

end LongTails.Proofs.PooledFeedback

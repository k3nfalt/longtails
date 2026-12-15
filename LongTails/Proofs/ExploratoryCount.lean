import LongTails.Proofs.ExploratoryAccuracy

open Matrix LongTails.Setups.AdaptiveNormMixture LongTails.Algorithms.ExploratoryAcceleration
open LongTails.Proofs.BFGSMatrix LongTails.Proofs.BFGSLogPotential LongTails.Proofs.BFGSLogDet

namespace LongTails.Proofs.ExploratoryAcceleration

variable {p : Params} {f : Vec p.d → ℝ} {g : Vec p.d → Vec p.d} {U : Vec p.d}

noncomputable def spent (p : Params) (m : Fin p.k → ℝ) :=
  ∑ i, Real.log (m i / p.a i)

noncomputable def corrections (p : Params) :=
  ∑ i, Real.log (1 + 12 * price p * Real.sqrt (p.L i) / p.a i)

lemma spent_update (ha : ∀ i, 0 < p.a i) {T : ℕ} {m : Fin p.k → ℝ} (hm : Range p T m)
    (i : Fin p.k) :
    1 + 2 * spent p m ≤ 2 * spent p (Function.update m i (2 * m i)) := by
  have hs : spent p (Function.update m i (2 * m i)) = spent p m + Real.log 2 := by
    unfold spent
    rw [← Finset.sum_ite_eq' Finset.univ i (fun _ => Real.log 2) |>.trans
      (ite_eq_left (Finset.mem_univ i)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases he : i = j
    · subst j
      simp only [Function.update_self, ↓reduceIte]
      rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos (hm i).1 (ha i)).ne', add_comm]
    · simp [Ne.symm he]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

lemma spent_bound (hp : Valid p) (ha : ∀ i, 0 < p.a i) {T : ℕ} {m : Fin p.k → ℝ}
    (hm : Range p T m) (ht : (T : ℝ) < 256 * price p / Real.sqrt p.ε) :
    spent p m ≤ corrections p := by
  have he := hp.2.1
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr he)] at ht
  have h1 : Real.sqrt (scale p.toPublic T) ≤ 6 * price p := by
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg (by norm_num) (price_nn hp), ?_⟩
    have h2 := pow_le_pow_left₀ (show 0 ≤ (T : ℝ) * Real.sqrt p.ε by positivity) ht.le 2
    rw [mul_pow, Real.sq_sqrt he.le] at h2
    unfold scale
    linarith [sq_nonneg (price p)]
  refine Finset.sum_le_sum fun i _ => Real.log_le_log (div_pos (hm i).1 (ha i)) ?_
  rw [div_le_iff₀ (ha i), add_mul, div_mul_cancel₀ _ (ha i).ne']
  linarith [(hm i).2, mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (p.L i))]

lemma range_grow (hp : Valid p) {T : ℕ} {m : Fin p.k → ℝ} (hm : Range p T m) :
    Range p (2 * T) m := by
  intro i
  refine ⟨(hm i).1, (hm i).2.trans ?_⟩
  have he := hp.2.1
  have ht : T ≤ 2 * T := by omega
  unfold scale
  gcongr

lemma range_update (hp : Valid p) (h : Model p f g U) (ha : ∀ i, 0 < p.a i)
    (s : State p.toPublic) (hm : Range p s.T s.m) (ht : 0 < s.T)
    (x y : Vec p.d) (i : Fin p.k)
    (hv : violation s (g x - g y) ((g x - g y) ⬝ᵥ (x - y)) i) :
    Range p s.T (Function.update s.m i (2 * s.m i)) := by
  intro j
  by_cases he : j = i
  · subst j
    rw [Function.update_self]
    have hs := scale_pos hp ht
    have h1 := mul_le_mul_of_nonneg_left (list_secant hp h x y i) hs.le
    have hq := secant_nonneg h x y
    have h2 : s.m i ^ 2 < scale p.toPublic s.T * p.L i := by
      apply lt_of_mul_lt_mul_right _ hq
      rw [mul_assoc]
      exact lt_of_lt_of_le hv h1
    have hL := (hp.2.2.2.2.2.2 i).1
    have hc : s.m i ≤ Real.sqrt (scale p.toPublic s.T) * Real.sqrt (p.L i) := by
      rw [← Real.sqrt_mul hs.le, Real.le_sqrt (hm i).1.le (mul_nonneg hs.le hL.le)]
      exact h2.le
    exact ⟨mul_pos (by norm_num) (hm i).1, by linarith [ha i]⟩
  rw [Function.update_of_ne he]
  exact hm j

structure Bound (p : Params) (f : Vec p.d → ℝ) (g : Vec p.d → Vec p.d) (U u : Vec p.d)
    (n : ℕ) (s : State p.toPublic) : Prop where
  ht : s.t < s.T
  hb : s.b ≤ s.T
  hm : Range p s.T s.m
  pd : s.F.PosDef
  lower : LeQ ((scale p.toPublic s.T / p.R ^ 2) • 1) s.F
  track : Tracks p f g u s.T s.b s.F
  energy : Energy p f U s
  count : (n : ℝ) + 2 ≤ 2 * s.T + s.t + s.b + 2 * spent p s.m
  last : 256 * price p / Real.sqrt p.ε ≤ s.T → f s.output - f U ≤ p.ε

lemma restart (hp : Valid p) {u : Vec p.d} (hx : Extra p f g u)
    {T n : ℕ} (ht : 0 < T) {m : Fin p.k → ℝ} (hm : Range p T m)
    {Y : Vec p.d} (hc : (n : ℝ) + 2 ≤ 2 * T + 2 * spent p m)
    (hy : 256 * price p / Real.sqrt p.ε ≤ T → f Y - f U ≤ p.ε) :
    Bound p f g U u n (start p.toPublic T m Y) := by
  have hW := scale_pos hp ht
  have hσ := div_pos hW (sq_pos_of_pos hp.2.2.1)
  refine ⟨ht, Nat.zero_le _, hm, PosDef.one.smul hσ, fun _ => le_rfl,
    tracks_start hp hx hσ rfl, ?_, ?_, hy⟩
  · simpa [Energy, start, mass, potential, charge] using pool_initial hp.1 hW m
  · simpa [start] using hc

lemma init_bound (hp : Valid p) (h : Model p f g U) (hg : g 0 ≠ 0)
    {u : Vec p.d} (hx : Extra p f g u) :
    Bound p f g U u 0 (initial p.toPublic (g 0)) := by
  have ha := a_pos h hg
  have hE : (fun i => dual (p.H i) (g 0)) = p.a := funext h.initial
  unfold initial
  rw [hE]
  apply restart hp hx Nat.zero_lt_one
  · intro i
    exact ⟨ha i, le_add_of_nonneg_right (by positivity)⟩
  · simp [spent, fun i => div_self (ha i).ne']
  · intro ht
    have hh : 128 * price p / Real.sqrt p.ε ≤ (1 : ℕ) := by
      have he := hp.2.1
      apply le_trans _ ht
      gcongr
      · exact price_nn hp
      · norm_num
    have hb := (scale_large hp hh).1
    have hl := base_bound hp h
    have hn : 0 ≤ -(g 0 ⬝ᵥ U) := by simpa [at_min hp h] using secant_nonneg h 0 U
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
    rw [Real.sq_sqrt hn] at h2
    have h3 := h.tangent 0 U
    rw [sub_zero] at h3
    simp only [scale, Nat.cast_one, one_pow] at hb
    linarith [hp.2.1]

end LongTails.Proofs.ExploratoryAcceleration

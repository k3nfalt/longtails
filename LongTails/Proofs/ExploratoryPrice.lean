import LongTails.Proofs.ExploratorySecant

open Matrix LongTails.Setups.AdaptiveNormMixture LongTails.Algorithms.ExploratoryAcceleration

namespace LongTails.Proofs.ExploratoryAcceleration

variable {p : Params} {f : Vec p.d → ℝ} {g : Vec p.d → Vec p.d} {U : Vec p.d}

noncomputable def listed (p : Params) :=
  ∑ i, factor p.toPublic i * Real.sqrt (p.L i) * p.r i

noncomputable def extra (p : Params) := Real.sqrt (p.ρ * p.R ^ 2 + (1 + p.J) * p.B)

noncomputable def price (p : Params) := listed p + extra p + p.J * Real.sqrt p.ε

lemma listed_eq (hp : Valid p) :
    (∑ i, Real.sqrt ((1 + Real.log p.k + p.c i) * p.L i) * p.r i) = listed p := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sqrt_mul' _ (hp.2.2.2.2.2.2 i).1.le]
  rfl

lemma listed_nn (hp : Valid p) : 0 ≤ listed p := by
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (mul_nonneg (factor_pos _).le (Real.sqrt_nonneg _)) (hp.2.2.2.2.2.2 i).2

lemma extra_sq (hp : Valid p) : extra p ^ 2 = p.ρ * p.R ^ 2 + (1 + p.J) * p.B := by
  obtain ⟨_, _, _, hρ, hB, hJ, _⟩ := hp
  exact Real.sq_sqrt (by positivity)

lemma extra_le (hp : Valid p) : extra p ≤ price p := by
  unfold price
  linarith [listed_nn hp, mul_nonneg hp.2.2.2.2.2.1 (Real.sqrt_nonneg p.ε)]

lemma listed_le (hp : Valid p) : listed p ≤ price p := by
  have h : 0 ≤ extra p := Real.sqrt_nonneg _
  linarith [listed_nn hp, show 0 ≤ p.J * Real.sqrt p.ε from
    mul_nonneg hp.2.2.2.2.2.1 (Real.sqrt_nonneg _),
    show price p = listed p + extra p + p.J * Real.sqrt p.ε by rfl]

lemma price_nn (hp : Valid p) : 0 ≤ price p := (listed_nn hp).trans (listed_le hp)

lemma factor_one (hp : Valid p) (i : Fin p.k) : 1 ≤ factor p.toPublic i := by
  have ht : 1 ≤ factor p.toPublic i ^ 2 := by
    rw [factor_sq]
    exact (beta_one _ hp.1).trans (le_add_of_nonneg_right (c_nn i))
  nlinarith [factor_pos i]

lemma base_bound (hp : Valid p) (h : Model p f g U) :
    Real.sqrt (-(g 0 ⬝ᵥ U)) ≤ price p := by
  obtain ⟨u, z, hU, he, hz⟩ := h.split
  let r := Real.sqrt (-(g 0 ⬝ᵥ U))
  have ht : 0 ≤ -(g 0 ⬝ᵥ U) := by
    simpa [at_min hp h] using secant_nonneg h 0 U
  have hr : r ^ 2 = -(g 0 ⬝ᵥ U) := Real.sq_sqrt ht
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have h1 : -(g 0 ⬝ᵥ u) ≤ extra p * r := by
    have hn : 0 ≤ extra p := Real.sqrt_nonneg _
    have hb : p.B ≤ extra p ^ 2 := by
      rw [extra_sq hp]
      linarith [mul_nonneg hp.2.2.2.1 (sq_nonneg p.R),
        mul_nonneg hp.2.2.2.2.2.1 hp.2.2.2.2.1]
    have hh := (extra_bound hp h he).trans (mul_le_mul_of_nonneg_right hb ht)
    rw [← hr, ← mul_pow] at hh
    nlinarith [mul_nonneg hn hr0]
  have h2 : ∀ i, -(g 0 ⬝ᵥ z i) ≤
      factor p.toPublic i * Real.sqrt (p.L i) * p.r i * r := by
    intro i
    have hL := (hp.2.2.2.2.2.2 i).1
    have ha : p.a i ≤ Real.sqrt (p.L i) * r := by
      have hh := initial_bound hp h i
      rw [← hr] at hh
      have hx : (Real.sqrt (p.L i) * r) ^ 2 = p.L i * r ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hL.le]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (p.L i)) hr0]
    have hd := dot_le_dual (p.H i) (g 0) (-z i)
    rw [dotProduct_neg, h.initial, map_neg_eq_map] at hd
    have hh := mul_le_mul ha (hz i) (apply_nonneg _ _)
      (mul_nonneg (Real.sqrt_nonneg _) hr0)
    linarith [mul_le_mul_of_nonneg_right (factor_one hp i)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (p.L i)) (hp.2.2.2.2.2.2 i).2) hr0)]
  have h3 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h2 i
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at h3
  have h4 : r ^ 2 ≤ price p * r := by
    have hx : U = u + ∑ i, z i := hU
    have hy : -(g 0 ⬝ᵥ U) = -(g 0 ⬝ᵥ u) - ∑ i, g 0 ⬝ᵥ z i := by
      rw [hx, dotProduct_add, dotProduct_sum]; ring
    unfold price listed
    linarith [mul_nonneg (mul_nonneg hp.2.2.2.2.2.1 (Real.sqrt_nonneg p.ε)) hr0]
  change r ≤ _
  nlinarith [price_nn hp]

lemma a_bound (hp : Valid p) (h : Model p f g U) (i : Fin p.k) :
    p.a i ≤ Real.sqrt (p.L i) * price p := by
  have ht : 0 ≤ -(g 0 ⬝ᵥ U) := by simpa [at_min hp h] using secant_nonneg h 0 U
  have hL := (hp.2.2.2.2.2.2 i).1.le
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) (base_bound hp h) 2
  rw [Real.sq_sqrt ht] at hs
  have hh : p.a i ^ 2 ≤ (Real.sqrt (p.L i) * price p) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hL]
    exact (initial_bound hp h i).trans (mul_le_mul_of_nonneg_left hs hL)
  nlinarith [mul_nonneg (Real.sqrt_nonneg (p.L i)) (price_nn hp)]

lemma a_pos (h : Model p f g U) (hg : g 0 ≠ 0) (i : Fin p.k) : 0 < p.a i := by
  rw [← h.initial]
  exact dual_pos _ hg

lemma scale_pos (hp : Valid p) {T : ℕ} (ht : 0 < T) : 0 < scale p.toPublic T := by
  have he := hp.2.1
  unfold scale
  positivity

lemma scale_large (hp : Valid p) {T : ℕ}
    (ht : 128 * price p / Real.sqrt p.ε ≤ T) :
    8 * price p ^ 2 ≤ scale p.toPublic T ∧ 8 * p.J ≤ T := by
  have he := hp.2.1
  rw [div_le_iff₀ (Real.sqrt_pos.mpr he)] at ht
  constructor
  · have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (price_nn hp)) ht 2
    rw [mul_pow (T : ℝ), Real.sq_sqrt he.le] at h
    unfold scale
    linarith
  · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr he)
    have hn : 0 ≤ extra p := Real.sqrt_nonneg _
    unfold price at ht
    linarith [listed_nn hp, mul_nonneg hp.2.2.2.2.2.1 (Real.sqrt_nonneg p.ε)]

end LongTails.Proofs.ExploratoryAcceleration

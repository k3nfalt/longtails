import LongTails.Proofs.SeparatorLogisticGDFlow

open OracleTemplate MeasureTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparatorLogisticGDShortPoint

open LongTails.Setups.SeparatorLogisticGD LongTails.Proofs.SeparatorLogisticGDUpper
  LongTails.Proofs.SeparatorLogisticGDFlow

variable {p : Params}

structure Gate8 (p : Params) : Prop where
  n8 : 8 ≤ (p.n : ℕ)
  d2 : 2 ≤ (p.d : ℕ)
  γpos : 0 < p.γ
  ηpos : 0 < p.η
  γR : 16 * p.γ ^ 2 ≤ p.R ^ 2
  R0 : 0 ≤ p.R

lemma Gate8.toGate (h : Gate8 p) : Gate p :=
  ⟨by have := h.n8; omega, h.d2, h.γpos, h.ηpos, by nlinarith [h.γR, sq_nonneg p.γ], h.R0⟩

noncomputable def dir (h : Gate8 p) : Point p := e0 h.toGate - e1 h.toGate

noncomputable def xs (h : Gate8 p) : Point p := p.γ • dir h

noncomputable def data (h : Gate8 p) : Data p := fun i => if (i : ℕ) = 0 then xs h else ra h.toGate

lemma q_ge (h : Gate8 p) : 9 * p.R / 10 ≤ q p := by
  have hq := q_sq h.toGate
  have hq0 : 0 ≤ q p := Real.sqrt_nonneg _
  have := h.γR
  have := h.R0
  nlinarith

lemma γ_le (h : Gate8 p) : p.γ ≤ p.R / 4 := by
  have := h.γR
  have := h.R0
  have := h.γpos
  nlinarith

lemma inner_dir_dir (h : Gate8 p) : ⟪dir h, dir h⟫ = 2 := by
  simp only [dir, inner_sub_left, inner_sub_right, e00, e11, e01, e10]
  norm_num

lemma inner_xs_dir (h : Gate8 p) : ⟪xs h, dir h⟫ = 2 * p.γ := by
  rw [xs, real_inner_smul_left, inner_dir_dir]; ring

lemma inner_ra_dir (h : Gate8 p) : ⟪ra h.toGate, dir h⟫ = p.γ - q p := by
  simp only [ra, dir, inner_add_left, inner_sub_right, real_inner_smul_left, e00, e11, e01, e10]
  ring

lemma data_i0 (h : Gate8 p) : data h (i0 h.toGate) = xs h := by simp [data, i0]
lemma data_i1 (h : Gate8 p) : data h (i1 h.toGate) = ra h.toGate := by simp [data, i1]

lemma sum_data {M : Type*} [AddCommGroup M] [Module ℝ M] (h : Gate8 p) (F : Point p → M) :
    ∑ i, F (data h i) = F (xs h) + ((p.n : ℝ) - 1) • F (ra h.toGate) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i0 h.toGate)), data_i0]
  congr 1
  have hrest : ∀ i ∈ Finset.univ.erase (i0 h.toGate), F (data h i) = F (ra h.toGate) := by
    intro i hi
    have hne : i ≠ i0 h.toGate := Finset.ne_of_mem_erase hi
    have : (i : ℕ) ≠ 0 := fun h0 => hne (Fin.ext (by simp [i0, h0]))
    simp [data, this]
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  congr 1
  have : 1 ≤ (p.n : ℕ) := p.n.pos
  push_cast [Nat.cast_sub this]
  ring

lemma norm_xs_sq (h : Gate8 p) : ‖xs h‖ ^ 2 = 2 * p.γ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, xs, real_inner_smul_left, real_inner_smul_right,
    inner_dir_dir]; ring

lemma norm_xs_le (h : Gate8 p) : ‖xs h‖ ≤ p.R := by
  have h2 := norm_xs_sq h
  have := h.γR
  have := h.R0
  nlinarith [norm_nonneg (xs h)]

lemma radius_data (h : Gate8 p) : radius (data h) = p.R := by
  unfold radius
  have hb : BddAbove (Set.range fun i => ‖data h i‖) := (Set.finite_range _).bddAbove
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    unfold data
    split_ifs
    · exact norm_xs_le h
    · exact (norm_ra h.toGate).le
  · refine le_ciSup_of_le hb (i1 h.toGate) ?_
    rw [data_i1, norm_ra]

lemma inner_u_bound (h : Gate8 p) (u : Point p) (hu : ‖u‖ = 1) :
    ⨅ i, ⟪u, data h i⟫ ≤ p.γ := by
  have hb : BddBelow (Set.range fun i => ⟪u, data h i⟫) := (Set.finite_range _).bddBelow
  have h0 := ciInf_le hb (i0 h.toGate)
  have h1 := ciInf_le hb (i1 h.toGate)
  simp only [data_i0, data_i1] at h0 h1
  have hsum : q p * ⟪u, xs h⟫ + p.γ * ⟪u, ra h.toGate⟫ = p.γ * (q p + p.γ) * ⟪u, e0 h.toGate⟫ := by
    simp only [xs, dir, ra, inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  have he : ⟪u, e0 h.toGate⟫ ≤ 1 := by
    have := real_inner_le_norm u (e0 h.toGate)
    rw [hu, norm_e0, one_mul] at this; exact this
  have hγ := h.γpos
  have hq := q_ge h
  have hR := h.R0
  have hq0 : 0 ≤ q p := by linarith
  set m := ⨅ i, ⟪u, data h i⟫
  have key : (q p + p.γ) * m ≤ p.γ * (q p + p.γ) := by
    nlinarith [mul_le_mul_of_nonneg_left h0 hq0, mul_le_mul_of_nonneg_left h1 hγ.le,
      mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ p.γ * (q p + p.γ))]
  refine le_of_not_gt fun hc => ?_
  nlinarith [mul_lt_mul_of_pos_left hc (by linarith : 0 < q p + p.γ)]

lemma margin_data (h : Gate8 p) : margin (data h) = p.γ := by
  unfold margin
  apply le_antisymm
  · have hne : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨e0 h.toGate, norm_e0 _⟩⟩
    exact ciSup_le fun u => inner_u_bound h u.val u.property
  · have hbdd : BddAbove (Set.range fun u : {u : Point p // ‖u‖ = 1} => ⨅ i, ⟪u.val, data h i⟫) :=
      ⟨p.γ, by rintro _ ⟨u, rfl⟩; exact inner_u_bound h u.val u.property⟩
    refine le_ciSup_of_le hbdd ⟨e0 h.toGate, norm_e0 _⟩ ?_
    refine le_ciInf fun i => ?_
    unfold data
    split_ifs
    · simp [xs, dir, inner_sub_right, real_inner_smul_right, e01, norm_e0]
    · simp [ra, inner_add_right, real_inner_smul_right, e01, norm_e0]

noncomputable def inst (h : Gate8 p) : Instance p := ⟨data h, margin_data h, radius_data h⟩

noncomputable def D (h : Gate8 p) (w : Point p) : ℝ := ⟪w, dir h⟫

lemma score_xs (h : Gate8 p) (w : Point p) : ⟪w, xs h⟫ = p.γ * D h w := by
  rw [xs, real_inner_smul_right, D]

lemma inner_data_dir_le (h : Gate8 p) (i : Fin p.n) :
    ⟪data h i, dir h⟫ ≤ if i = i0 h.toGate then 2 * p.γ else 0 := by
  have hq := q_ge h
  have hγ := γ_le h
  have hR := h.R0
  unfold data
  split_ifs with h1 h2 h2
  · exact (inner_xs_dir h).le
  · exact absurd (Fin.ext (by simp [i0, h1])) h2
  · exact absurd (by simp [h2, i0]) h1
  · rw [inner_ra_dir]; linarith

lemma D_step_le (h : Gate8 p) (w : Point p) :
    D h (step (data h) w) ≤ D h w + 2 * p.η * p.γ / p.n := by
  have hn := n_pos (p := p)
  have hη := h.ηpos
  have hγ := h.γpos
  by_cases hs : Separates (data h) w
  · rw [step_of_separates hs]
    have : 0 ≤ 2 * p.η * p.γ / p.n := by positivity
    linarith
  · rw [step_not_eq hs, D, inner_add_left, real_inner_smul_left, ← D]
    have hpush : ⟪push (data h) w, dir h⟫ ≤ 2 * p.γ / p.n := by
      unfold push
      rw [real_inner_smul_left, sum_inner]
      have hle : ∑ i, ⟪weight (data h) w i • data h i, dir h⟫ ≤ 2 * p.γ := by
        calc ∑ i, ⟪weight (data h) w i • data h i, dir h⟫
            ≤ ∑ i, (if i = i0 h.toGate then 2 * p.γ else 0) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [real_inner_smul_left]
              have hw0 := weight_nonneg (data h) w i
              have hw1 : weight (data h) w i ≤ 1 := Real.sigmoid_le_one _
              have hd := inner_data_dir_le h i
              split_ifs at hd ⊢ with hi
              · nlinarith
              · nlinarith
          _ = 2 * p.γ := by simp
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hn.le)
    have : p.η * ⟪push (data h) w, dir h⟫ ≤ p.η * (2 * p.γ / p.n) :=
      mul_le_mul_of_nonneg_left hpush hη.le
    have e : p.η * (2 * p.γ / p.n) = 2 * p.η * p.γ / p.n := by ring
    linarith

noncomputable def D1 (p : Params) : ℝ := p.η / (2 * p.n) * (2 * p.γ - ((p.n : ℝ) - 1) * (q p - p.γ))

lemma D_one (h : Gate8 p) : D h (step (data h) 0) = D1 p := by
  have hs : ¬ Separates (data h) 0 := zero_not_separates _
  rw [step_not_eq hs, zero_add, D, real_inner_smul_left]
  unfold push weight
  rw [sum_data h (fun v => Real.sigmoid (-⟪(0 : Point p), v⟫) • v)]
  simp only [inner_zero_left, neg_zero, Real.sigmoid_zero, real_inner_smul_left, inner_add_left,
    inner_xs_dir, inner_ra_dir]
  unfold D1
  have hn := n_pos (p := p)
  field_simp
  ring

lemma D_iter (h : Gate8 p) (t : ℕ) :
    D h ((step (data h))^[t + 1] 0) ≤ D1 p + 2 * p.η * p.γ / p.n * t := by
  induction t with
  | zero => simp [D_one]
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      have := D_step_le h ((step (data h))^[t + 1] 0)
      push_cast
      linarith

lemma no_separation (h : Gate8 p) (t : ℕ) (ht : (t : ℝ) ≤ p.n * p.R / (8 * p.γ)) :
    ¬ Separates (data h) ((step (data h))^[t] 0) := by
  rcases t with _ | s
  · exact zero_not_separates _
  · intro hsep
    have hpos := hsep (i0 h.toGate)
    rw [data_i0, score_xs] at hpos
    have hD := D_iter h s
    have hγ := h.γpos
    have hη := h.ηpos
    have hn := n_pos (p := p)
    have hq := q_ge h
    have hγR := γ_le h
    have hR := h.R0
    have hn8 : (8 : ℝ) ≤ p.n := by exact_mod_cast h.n8
    have hs : (s : ℝ) + 1 ≤ p.n * p.R / (8 * p.γ) := by push_cast at ht; linarith
    rw [le_div_iff₀ (by positivity)] at hs
    have hkey : D1 p + 2 * p.η * p.γ / p.n * s < 0 := by
      unfold D1
      have h1 : (2 * p.γ - ((p.n : ℝ) - 1) * (q p - p.γ)) + 4 * p.γ * s < 0 := by
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : 13 * p.R / 20 ≤ q p - p.γ)
          (by linarith : (0 : ℝ) ≤ p.n - 1)]
      have h2 : p.η / (2 * p.n) * (2 * p.γ - ((p.n : ℝ) - 1) * (q p - p.γ)) +
          2 * p.η * p.γ / p.n * s =
          p.η / (2 * p.n) * ((2 * p.γ - ((p.n : ℝ) - 1) * (q p - p.γ)) + 4 * p.γ * s) := by
        field_simp; ring
      rw [h2]
      exact mul_neg_of_pos_of_neg (by positivity) h1
    have : p.γ * D h ((step (data h))^[s + 1] 0) < 0 :=
      mul_neg_of_pos_of_neg hγ (lt_of_le_of_lt hD hkey)
    linarith

lemma sqrt_c (h : Gate8 p) : Real.sqrt (p.R ^ 2 / p.γ ^ 2) = p.R / p.γ := by
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h.R0, Real.sqrt_sq h.γpos.le]

lemma nonConvergence :
    NonConvergence spec (fun p _ =>
      let c := p.R ^ 2 / p.γ ^ 2
      if 8 ≤ (p.n : ℕ) ∧ 2 ≤ (p.d : ℕ) ∧ 16 ≤ c then
        max ⌊p.n * Real.sqrt c / 8⌋₊
          ⌊3 * p.n * c * (Real.log ((p.n - 3) / 2) - p.η * p.R ^ 2 / p.n) / (16 * p.η * p.R ^ 2)⌋₊
      else 0) := by
  intro p hv A hA b hb
  change A = gd p at hA
  subst hA
  obtain ⟨hγ, hη, ⟨z0⟩⟩ := hv
  have hb0 := hb ⟨0, by show 0 < 1; norm_num⟩
  dsimp only at hb0
  by_cases hg : 8 ≤ (p.n : ℕ) ∧ 2 ≤ (p.d : ℕ) ∧ 16 ≤ p.R ^ 2 / p.γ ^ 2
  · have hγ16 : 16 * p.γ ^ 2 ≤ p.R ^ 2 := by
      have := hg.2.2; rwa [le_div_iff₀ (by positivity)] at this
    have h : Gate8 p := ⟨hg.1, hg.2.1, hγ, hη, hγ16, R_nonneg_of_instance z0⟩
    simp only [hg, and_self, ↓reduceIte] at hb0
    rcases le_max_iff.1 hb0 with hS | hF
    · refine ⟨inst h, detOracle (data h), fun _ _ _ => rfl, fails_of_iterate (inst h) b ?_⟩
      change ¬ Separates (data h) ((step (data h))^[b ⟨0, by show 0 < 1; norm_num⟩] 0)
      apply no_separation h
      rw [sqrt_c h] at hS
      have hx : 0 ≤ (p.n : ℝ) * (p.R / p.γ) / 8 := by
        have := h.R0; positivity
      have := (Nat.le_floor_iff hx).1 hS
      calc (b ⟨0, by show 0 < 1; norm_num⟩ : ℝ) ≤ (p.n : ℝ) * (p.R / p.γ) / 8 := this
        _ = p.n * p.R / (8 * p.γ) := by field_simp
    · have g := h.toGate
      rw [← horizon_eq g] at hF
      refine ⟨LongTails.Proofs.SeparatorLogisticGDFlow.inst g,
        detOracle (LongTails.Proofs.SeparatorLogisticGDFlow.data g), fun _ _ _ => rfl,
        fails_of_iterate (LongTails.Proofs.SeparatorLogisticGDFlow.inst g) b ?_⟩
      change ¬ Separates (LongTails.Proofs.SeparatorLogisticGDFlow.data g)
        ((step (LongTails.Proofs.SeparatorLogisticGDFlow.data g))^[b ⟨0, by show 0 < 1; norm_num⟩] 0)
      by_cases hx : 0 ≤ horizon p
      · exact LongTails.Proofs.SeparatorLogisticGDFlow.no_separation g _ ((Nat.le_floor_iff hx).1 hF)
      · have : ⌊horizon p⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt (not_le.1 hx))
        have hb00 : b ⟨0, by show 0 < 1; norm_num⟩ = 0 := by
          have h2 : b ⟨0, by show 0 < 1; norm_num⟩ ≤ ⌊horizon p⌋₊ := hF
          omega
        rw [hb00]
        exact zero_not_separates _
  · simp only [hg, ↓reduceIte] at hb0
    refine ⟨z0, detOracle z0.val, fun _ _ _ => rfl, fails_of_iterate z0 b ?_⟩
    change ¬ Separates z0.val ((step z0.val)^[b ⟨0, by show 0 < 1; norm_num⟩] 0)
    rw [Nat.le_zero.1 hb0]
    exact zero_not_separates _

end LongTails.Proofs.SeparatorLogisticGDShortPoint

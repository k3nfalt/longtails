import LongTails.Proofs.PlanarSeparatorTwoCluster

open OracleTemplate MeasureTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PlanarSeparatorShortPoint

open LongTails.Setups.TunedSeparatorGD LongTails.Proofs.TunedSeparatorGDUpper
  LongTails.Proofs.PlanarSeparatorTwoCluster

variable {p : Params} {η : ℝ}

structure Gate8 (p : Params) (η : ℝ) : Prop where
  n8 : 8 ≤ (p.n : ℕ)
  d2 : 2 ≤ (p.d : ℕ)
  γpos : 0 < p.γ
  ηpos : 0 < η
  γR : 16 * p.γ ^ 2 ≤ p.R ^ 2
  R0 : 0 ≤ p.R

lemma Gate8.toGate (h : Gate8 p η) : Gate p η :=
  ⟨by have := h.n8; omega, h.d2, h.γpos, h.ηpos, by nlinarith [h.γR, sq_nonneg p.γ], h.R0⟩

noncomputable def dir (h : Gate8 p η) : Point p := e0 h.toGate - e1 h.toGate

noncomputable def xs (h : Gate8 p η) : Point p := p.γ • dir h

noncomputable def data (h : Gate8 p η) : Data p := fun i => if (i : ℕ) = 0 then xs h else ra h.toGate

lemma q_ge (h : Gate8 p η) : 9 * p.R / 10 ≤ q p := by
  have hq := q_sq h.toGate
  have hq0 : 0 ≤ q p := Real.sqrt_nonneg _
  have := h.γR
  have := h.R0
  nlinarith

lemma γ_le (h : Gate8 p η) : p.γ ≤ p.R / 4 := by
  have := h.γR
  have := h.R0
  have := h.γpos
  nlinarith

lemma inner_dir_dir (h : Gate8 p η) : ⟪dir h, dir h⟫ = 2 := by
  simp only [dir, inner_sub_left, inner_sub_right, e00, e11, e01, e10]
  norm_num

lemma inner_xs_dir (h : Gate8 p η) : ⟪xs h, dir h⟫ = 2 * p.γ := by
  rw [xs, real_inner_smul_left, inner_dir_dir]; ring

lemma inner_ra_dir (h : Gate8 p η) : ⟪ra h.toGate, dir h⟫ = p.γ - q p := by
  simp only [ra, dir, inner_add_left, inner_sub_right, real_inner_smul_left, e00, e11, e01, e10]
  ring

lemma data_i0 (h : Gate8 p η) : data h (i0 h.toGate) = xs h := by simp [data, i0]
lemma data_i1 (h : Gate8 p η) : data h (i1 h.toGate) = ra h.toGate := by simp [data, i1]

lemma sum_data {M : Type*} [AddCommGroup M] [Module ℝ M] (h : Gate8 p η) (F : Point p → M) :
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

lemma norm_xs_sq (h : Gate8 p η) : ‖xs h‖ ^ 2 = 2 * p.γ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, xs, real_inner_smul_left, real_inner_smul_right,
    inner_dir_dir]; ring

lemma norm_xs_le (h : Gate8 p η) : ‖xs h‖ ≤ p.R := by
  have h2 := norm_xs_sq h
  have := h.γR
  have := h.R0
  nlinarith [norm_nonneg (xs h)]

lemma radius_data (h : Gate8 p η) : radius (data h) = p.R := by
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

lemma inner_u_bound (h : Gate8 p η) (u : Point p) (hu : ‖u‖ = 1) :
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

lemma margin_data (h : Gate8 p η) : margin (data h) = p.γ := by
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

noncomputable def inst (h : Gate8 p η) : Instance p := ⟨data h, margin_data h, radius_data h⟩

noncomputable def D (h : Gate8 p η) (w : Point p) : ℝ := ⟪w, dir h⟫

lemma score_xs (h : Gate8 p η) (w : Point p) : ⟪w, xs h⟫ = p.γ * D h w := by
  rw [xs, real_inner_smul_right, D]

lemma inner_data_dir_le (h : Gate8 p η) (i : Fin p.n) :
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

lemma D_step_le (h : Gate8 p η) (w : Point p) :
    D h (step η (data h) w) ≤ D h w + 2 * η * p.γ / p.n := by
  have hn := n_pos (p := p)
  have hη := h.ηpos
  have hγ := h.γpos
  by_cases hs : Separates (data h) w
  · rw [step_of_separates hs]
    have : 0 ≤ 2 * η * p.γ / p.n := by positivity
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
    have : η * ⟪push (data h) w, dir h⟫ ≤ η * (2 * p.γ / p.n) :=
      mul_le_mul_of_nonneg_left hpush hη.le
    have e : η * (2 * p.γ / p.n) = 2 * η * p.γ / p.n := by ring
    linarith

noncomputable def D1 (p : Params) (η : ℝ) : ℝ := η / (2 * p.n) * (2 * p.γ - ((p.n : ℝ) - 1) * (q p - p.γ))

lemma D_one (h : Gate8 p η) : D h (step η (data h) 0) = D1 p η := by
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

lemma D_iter (h : Gate8 p η) (t : ℕ) :
    D h ((step η (data h))^[t + 1] 0) ≤ D1 p η + 2 * η * p.γ / p.n * t := by
  induction t with
  | zero => simp [D_one]
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      have := D_step_le h ((step η (data h))^[t + 1] 0)
      push_cast
      linarith

lemma no_separation (h : Gate8 p η) (t : ℕ) (ht : (t : ℝ) ≤ p.n * p.R / (8 * p.γ)) :
    ¬ Separates (data h) ((step η (data h))^[t] 0) := by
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
    have hkey : D1 p η + 2 * η * p.γ / p.n * s < 0 := by
      unfold D1
      have h1 : (2 * p.γ - ((p.n : ℝ) - 1) * (q p - p.γ)) + 4 * p.γ * s < 0 := by
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : 13 * p.R / 20 ≤ q p - p.γ)
          (by linarith : (0 : ℝ) ≤ p.n - 1)]
      have h2 : η / (2 * p.n) * (2 * p.γ - ((p.n : ℝ) - 1) * (q p - p.γ)) +
          2 * η * p.γ / p.n * s =
          η / (2 * p.n) * ((2 * p.γ - ((p.n : ℝ) - 1) * (q p - p.γ)) + 4 * p.γ * s) := by
        field_simp; ring
      rw [h2]
      exact mul_neg_of_pos_of_neg (by positivity) h1
    have : p.γ * D h ((step η (data h))^[s + 1] 0) < 0 :=
      mul_neg_of_pos_of_neg hγ (lt_of_le_of_lt hD hkey)
    linarith

end LongTails.Proofs.PlanarSeparatorShortPoint

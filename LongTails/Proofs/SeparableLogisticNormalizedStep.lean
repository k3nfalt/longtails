import LongTails.Algorithms.SeparableLogisticNormalizedStep
import LongTails.Proofs.Execution
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

open MeasureTheory OracleTemplate Filter Topology
open LongTails.Setups.SeparableLogisticStepPolicy
open LongTails.Algorithms.SeparableLogisticNormalizedStep
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticNormalizedStep

variable {p : Params}

noncomputable def weight (D : Data p) (w : Point p) (i : Fin p.n) : ℝ :=
  Real.sigmoid (-⟪w, signed D i⟫)

noncomputable def mass (D : Data p) (w : Point p) : ℝ := ∑ i, (p.n : ℝ)⁻¹ * weight D w i

noncomputable def ascent (D : Data p) (w : Point p) : Point p :=
  (p.n : ℝ)⁻¹ • ∑ i, weight D w i • signed D i

lemma gradient_eq (D : Data p) (w : Point p) : gradient D w = -ascent D w := rfl

lemma n_pos : (0 : ℝ) < p.n := by exact_mod_cast p.n.pos

lemma weight_pos (D : Data p) (w : Point p) (i : Fin p.n) : 0 < weight D w i :=
  Real.sigmoid_pos _

lemma inner_lower (D : Data p) {u : Point p} {γ' : ℝ} (hu : ∀ i, γ' ≤ ⟪u, signed D i⟫)
    (w : Point p) : γ' * mass D w ≤ ⟪ascent D w, u⟫ := by
  rw [ascent, real_inner_smul_left, sum_inner, mass, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_inner_smul_left, real_inner_comm]
  have := weight_pos D w i
  have hn := (inv_pos.2 (n_pos (p := p))).le
  nlinarith [hu i, mul_nonneg hn this.le]

lemma norm_upper (D : Data p) {R : ℝ} (hR : ∀ i, ‖signed D i‖ ≤ R) (w : Point p) :
    ‖ascent D w‖ ≤ R * mass D w := by
  rw [ascent, norm_smul, Real.norm_of_nonneg (inv_pos.2 n_pos).le, mass, Finset.mul_sum]
  have hs : ‖∑ i, weight D w i • signed D i‖ ≤ ∑ i, weight D w i * R :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_of_nonneg (weight_pos D w i).le]
      exact mul_le_mul_of_nonneg_left (hR i) (weight_pos D w i).le)
  calc (p.n : ℝ)⁻¹ * ‖∑ i, weight D w i • signed D i‖ ≤ (p.n : ℝ)⁻¹ * ∑ i, weight D w i * R :=
        mul_le_mul_of_nonneg_left hs (inv_pos.2 n_pos).le
    _ = ∑ i, R * ((p.n : ℝ)⁻¹ * weight D w i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

lemma term_upper (m : ℝ) : Real.sigmoid (-m) * m ≤ Real.negMulLog (Real.sigmoid (-m)) := by
  have hs : Real.sigmoid (-m) = (1 + Real.exp m)⁻¹ := by simp [Real.sigmoid_def]
  rw [Real.negMulLog, hs, Real.log_inv]
  have hpos : 0 < (1 + Real.exp m)⁻¹ := inv_pos.2 (by positivity)
  have : m ≤ Real.log (1 + Real.exp m) := by
    calc m = Real.log (Real.exp m) := (Real.log_exp m).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos m) (by linarith)
  nlinarith

lemma inner_self_upper (D : Data p) (w : Point p) :
    ⟪w, ascent D w⟫ ≤ Real.negMulLog (mass D w) := by
  have hw : ⟪w, ascent D w⟫ = ∑ i, (p.n : ℝ)⁻¹ • (weight D w i * ⟪w, signed D i⟫) := by
    rw [ascent, real_inner_smul_right, inner_sum, Finset.mul_sum]
    simp [real_inner_smul_right, smul_eq_mul]
  have jensen := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : Fin p.n => (p.n : ℝ)⁻¹) (p := weight D w)
    (fun _ _ => (inv_pos.2 n_pos).le)
    (by simp)
    (fun i _ => (weight_pos D w i).le)
  rw [hw]
  refine le_trans ?_ (le_of_le_of_eq jensen (by simp [mass, smul_eq_mul]))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (term_upper _) (inv_pos.2 n_pos).le

lemma mass_lower (D : Data p) (w : Point p) (hε : 0 < p.ε) (hε1 : p.ε ≤ 1)
    (hloss : p.ε < loss D w) : p.ε / (2 * p.n) ≤ mass D w := by
  have hn := n_pos (p := p)
  by_cases hneg : ∃ i, ⟪w, signed D i⟫ ≤ 0
  · obtain ⟨i, hi⟩ := hneg
    have hhalf : (1 : ℝ) / 2 ≤ weight D w i := by
      have := Real.sigmoid_le (show (0 : ℝ) ≤ -⟪w, signed D i⟫ by linarith)
      rw [Real.sigmoid_zero] at this
      simpa [weight] using this
    have hsingle : (p.n : ℝ)⁻¹ * weight D w i ≤ mass D w :=
      Finset.single_le_sum (f := fun j => (p.n : ℝ)⁻¹ * weight D w j)
        (fun j _ => mul_nonneg (inv_pos.2 hn).le (weight_pos D w j).le) (Finset.mem_univ i)
    calc p.ε / (2 * p.n) ≤ 1 / (2 * p.n) := by gcongr
      _ = (p.n : ℝ)⁻¹ * (1 / 2) := by field_simp
      _ ≤ (p.n : ℝ)⁻¹ * weight D w i := by gcongr
      _ ≤ mass D w := hsingle
  · simp only [not_exists, not_le] at hneg
    have hterm : ∀ i, Real.log (1 + Real.exp (-⟪w, signed D i⟫)) / 2 ≤ weight D w i := by
      intro i
      set m := ⟪w, signed D i⟫
      have hm := hneg i
      have h1 : Real.log (1 + Real.exp (-m)) ≤ Real.exp (-m) := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-m) by positivity)
        linarith
      have h2 : Real.exp (-m) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hs : weight D w i = (1 + Real.exp m)⁻¹ := by simp [weight, Real.sigmoid_def, m]
      have he : (1 + Real.exp m) * Real.exp (-m) = Real.exp (-m) + 1 := by
        rw [add_mul, one_mul, ← Real.exp_add]; simp [add_comm]
      have key : Real.exp (-m) / 2 ≤ (1 + Real.exp m)⁻¹ := by
        rw [le_inv_comm₀ (by positivity) (by positivity), inv_div, le_div_iff₀ (Real.exp_pos _)]
        nlinarith
      rw [hs]
      linarith
    have : loss D w / 2 ≤ mass D w := by
      have e : loss D w / 2 =
          ∑ i, (p.n : ℝ)⁻¹ * (Real.log (1 + Real.exp (-⟪w, signed D i⟫)) / 2) := by
        rw [loss, ← Finset.mul_sum, ← Finset.sum_div]; field_simp
      rw [e, mass]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (inv_pos.2 hn).le
    calc p.ε / (2 * p.n) ≤ p.ε / 2 := by
          apply div_le_div_of_nonneg_left hε.le (by norm_num)
          have : (1 : ℝ) ≤ p.n := by exact_mod_cast p.n.pos
          linarith
      _ ≤ loss D w / 2 := by linarith
      _ ≤ mass D w := this


noncomputable def logTerm (p : Params) : ℝ := Real.log (2 * p.n / p.ε)

lemma ratio_upper (D : Data p) {u : Point p} {γ' : ℝ} (hγ' : 0 < γ') (hu1 : ‖u‖ = 1)
    (hu : ∀ i, γ' ≤ ⟪u, signed D i⟫) (w : Point p) (hε : 0 < p.ε) (hε1 : p.ε ≤ 1)
    (hloss : p.ε < loss D w) :
    0 < ‖ascent D w‖ ∧ ⟪w, ascent D w⟫ / ‖ascent D w‖ ≤ logTerm p / γ' := by
  have hn := n_pos (p := p)
  have hQ := mass_lower D w hε hε1 hloss
  have hQpos : 0 < mass D w := lt_of_lt_of_le (by positivity) hQ
  have hg : γ' * mass D w ≤ ‖ascent D w‖ := by
    refine (inner_lower D hu w).trans ?_
    simpa [hu1] using real_inner_le_norm (ascent D w) u
  have hgpos : 0 < ‖ascent D w‖ := lt_of_lt_of_le (mul_pos hγ' hQpos) hg
  refine ⟨hgpos, ?_⟩
  have hlog : Real.log (mass D w)⁻¹ ≤ logTerm p := by
    apply Real.log_le_log (inv_pos.2 hQpos)
    rw [inv_le_comm₀ hQpos (by positivity), inv_div]
    exact hQ
  have hL : 0 ≤ logTerm p := le_trans (Real.log_nonneg (one_le_inv₀ hQpos |>.2 (by
    have := (mass_lower D w hε hε1 hloss)
    have : mass D w ≤ 1 := by
      rw [mass]
      calc ∑ i, (p.n : ℝ)⁻¹ * weight D w i ≤ ∑ _i : Fin p.n, (p.n : ℝ)⁻¹ * 1 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (Real.sigmoid_le_one _) (inv_pos.2 hn).le
        _ = 1 := by simp
    exact this))) hlog
  have hupper : ⟪w, ascent D w⟫ ≤ mass D w * logTerm p := by
    refine (inner_self_upper D w).trans ?_
    rw [Real.negMulLog, neg_mul, ← mul_neg, ← Real.log_inv]
    exact mul_le_mul_of_nonneg_left hlog hQpos.le
  calc ⟪w, ascent D w⟫ / ‖ascent D w‖ ≤ mass D w * logTerm p / ‖ascent D w‖ :=
        div_le_div_of_nonneg_right hupper hgpos.le
    _ ≤ mass D w * logTerm p / (γ' * mass D w) :=
        div_le_div_of_nonneg_left (mul_nonneg hQpos.le hL) (mul_pos hγ' hQpos) hg
    _ = logTerm p / γ' := by field_simp

noncomputable def nstep (D : Data p) (η : ℝ) (w : Point p) : Point p :=
  w - (η / ‖gradient D w‖) • gradient D w

lemma nstep_eq (D : Data p) (η : ℝ) (w : Point p) :
    nstep D η w = w + (η / ‖ascent D w‖) • ascent D w := by
  simp [nstep, gradient_eq, norm_neg, sub_eq_add_neg]

lemma count (D : Data p) {u : Point p} {γ' R η : ℝ} (hγ' : 0 < γ') (hu1 : ‖u‖ = 1)
    (hu : ∀ i, γ' ≤ ⟪u, signed D i⟫) (hR : ∀ i, ‖signed D i‖ ≤ R) (hη : 0 < η)
    (hε : 0 < p.ε) (hε1 : p.ε ≤ 1) (T : ℕ)
    (hT : ∀ t < T, p.ε < loss D ((nstep D η)^[t] 0)) :
    (T * η * γ' / R) ^ 2 ≤ T * (η ^ 2 + 2 * η * logTerm p / γ') := by
  have hRpos : 0 < R := by
    have h0 := hR 0
    have := (hu 0).trans (real_inner_le_norm u (signed D 0))
    rw [hu1, one_mul] at this
    linarith
  have inv : ∀ k ≤ T, k * η * γ' / R ≤ ⟪(nstep D η)^[k] 0, u⟫ ∧
      ‖(nstep D η)^[k] 0‖ ^ 2 ≤ k * (η ^ 2 + 2 * η * logTerm p / γ') := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', nstep_eq]
      set w := (nstep D η)^[k] 0
      have hl := hT k (by omega)
      obtain ⟨hgpos, hratio⟩ := ratio_upper D hγ' hu1 hu w hε hε1 hl
      have hQpos : 0 < mass D w := lt_of_lt_of_le (by have := n_pos (p := p); positivity)
        (mass_lower D w hε hε1 hl)
      constructor
      · rw [inner_add_left, real_inner_smul_left]
        have hgu : γ' / R ≤ ⟪ascent D w, u⟫ / ‖ascent D w‖ := by
          rw [div_le_div_iff₀ hRpos hgpos]
          have h1 := inner_lower D hu w
          have h2 := norm_upper D hR w
          nlinarith
        have : η * (γ' / R) ≤ η / ‖ascent D w‖ * ⟪ascent D w, u⟫ := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hgu hη.le
        push_cast
        have e : ((k : ℝ) + 1) * η * γ' / R = k * η * γ' / R + η * (γ' / R) := by ring
        linarith
      · rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_of_nonneg
          (div_pos hη hgpos).le, div_mul_cancel₀ _ hgpos.ne']
        have : η / ‖ascent D w‖ * ⟪w, ascent D w⟫ ≤ η * (logTerm p / γ') := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hratio hη.le
        have e : 2 * η * logTerm p / γ' = 2 * (η * (logTerm p / γ')) := by ring
        push_cast
        nlinarith
  obtain ⟨h1, h2⟩ := inv T le_rfl
  have hnn : 0 ≤ T * η * γ' / R := by positivity
  calc (T * η * γ' / R) ^ 2 ≤ ⟪(nstep D η)^[T] 0, u⟫ ^ 2 := pow_le_pow_left₀ hnn h1 2
    _ ≤ ‖(nstep D η)^[T] 0‖ ^ 2 := by
        have := abs_real_inner_le_norm ((nstep D η)^[T] 0) u
        rw [hu1, mul_one] at this
        exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
    _ ≤ _ := h2


lemma radius_bound (D : Data p) (i : Fin p.n) : ‖signed D i‖ ≤ radius D := by
  have : ‖signed D i‖ = ‖D.x i‖ := by unfold signed; split_ifs <;> simp
  rw [this]
  exact le_ciSup (f := fun j => ‖D.x j‖) (Set.finite_range _).bddAbove i

lemma exists_direction (D : Data p) {γ' : ℝ} (h : γ' < margin D) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, γ' ≤ ⟪u, signed D i⟫ := by
  have : Nonempty {u : Point p // ‖u‖ = 1} :=
    ⟨⟨EuclideanSpace.single ⟨0, p.d.pos⟩ 1, by simp⟩⟩
  obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup h
  exact ⟨u.val, u.property, fun i => hu.le.trans (ciInf_le (Set.finite_range _).bddBelow i)⟩

lemma log_two_lt_one : Real.log 2 < 1 := by
  have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
  linarith

lemma logTerm_pos (hε : 0 < p.ε) (hε1 : p.ε < 1) : 0 < logTerm p := by
  apply Real.log_pos
  have : (1 : ℝ) ≤ p.n := by exact_mod_cast p.n.pos
  rw [lt_div_iff₀ hε]
  linarith

lemma miss_bound (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (hε1 : p.ε < 1) (T : ℕ)
    (hT : ∀ t < T, p.ε < loss D.val ((nstep D.val (stepLength p))^[t] 0)) :
    (T : ℝ) ≤ (p.R / p.γ) ^ 2 + 1 := by
  obtain ⟨hm, hr⟩ := D.property
  have hR := fun i => (radius_bound D.val i).trans_eq hr
  have hL := logTerm_pos hε hε1
  have hRpos : 0 < p.R := by
    obtain ⟨u, hu1, hu⟩ := exists_direction D.val (show p.γ / 2 < margin D.val by rw [hm]; linarith)
    have := (hu 0).trans (real_inner_le_norm u (signed D.val 0))
    rw [hu1, one_mul] at this
    linarith [hR 0]
  have hη : stepLength p = 2 * logTerm p * p.R ^ 2 / p.γ ^ 3 := by
    simp only [stepLength, logTerm]; field_simp
  have hηpos : 0 < stepLength p := by rw [hη]; positivity
  have key : ∀ γ' ∈ Set.Ioo 0 p.γ, (T : ℝ) * γ' ^ 3 ≤ p.R ^ 2 * γ' + p.γ ^ 3 := by
    rintro γ' ⟨h0, h1⟩
    obtain ⟨u, hu1, hu⟩ := exists_direction D.val (show γ' < margin D.val by rw [hm]; exact h1)
    have hc := count D.val h0 hu1 hu hR hηpos hε hε1.le T hT
    set η := stepLength p
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    rcases hT0.lt_or_eq with hTp | hT0
    · have h2 : (T : ℝ) * η ^ 2 * γ' ^ 2 / p.R ^ 2 ≤ η ^ 2 + 2 * η * logTerm p / γ' := by
        have : (T * η * γ' / p.R) ^ 2 = T * (T * η ^ 2 * γ' ^ 2 / p.R ^ 2) := by
          field_simp
        rw [this] at hc
        exact le_of_mul_le_mul_left hc hTp
      have hηe : 2 * logTerm p = η * p.γ ^ 3 / p.R ^ 2 := by rw [hη]; field_simp
      have h3 : (T : ℝ) * η ^ 2 * γ' ^ 2 / p.R ^ 2 ≤ η ^ 2 + η * (η * p.γ ^ 3 / p.R ^ 2) / γ' := by
        have : η * (η * p.γ ^ 3 / p.R ^ 2) / γ' = 2 * η * logTerm p / γ' := by rw [← hηe]; ring
        linarith
      have h4 : (T : ℝ) * γ' ^ 3 * (η ^ 2 / (p.R ^ 2 * γ')) ≤
          (p.R ^ 2 * γ' + p.γ ^ 3) * (η ^ 2 / (p.R ^ 2 * γ')) := by
        have e1 : (T : ℝ) * γ' ^ 3 * (η ^ 2 / (p.R ^ 2 * γ')) =
            (T : ℝ) * η ^ 2 * γ' ^ 2 / p.R ^ 2 := by field_simp
        have e2 : (p.R ^ 2 * γ' + p.γ ^ 3) * (η ^ 2 / (p.R ^ 2 * γ')) =
            η ^ 2 + η * (η * p.γ ^ 3 / p.R ^ 2) / γ' := by field_simp
        rw [e1, e2]; exact h3
      exact le_of_mul_le_mul_right h4 (by positivity)
    · rw [← hT0, zero_mul]; positivity
  have hlim : Tendsto (fun γ' : ℝ => p.R ^ 2 * γ' + p.γ ^ 3 - (T : ℝ) * γ' ^ 3) (𝓝[<] p.γ)
      (𝓝 (p.R ^ 2 * p.γ + p.γ ^ 3 - (T : ℝ) * p.γ ^ 3)) :=
    ((by fun_prop : Continuous fun γ' : ℝ => p.R ^ 2 * γ' + p.γ ^ 3 - (T : ℝ) * γ' ^ 3).tendsto
      _).mono_left nhdsWithin_le_nhds
  have hge := ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsLT hγ) fun γ' h =>
    (show (0 : ℝ) ≤ p.R ^ 2 * γ' + p.γ ^ 3 - (T : ℝ) * γ' ^ 3 by linarith [key γ' h]))
  have : (T : ℝ) * p.γ ^ 3 ≤ (p.R ^ 2 / p.γ ^ 2 + 1) * p.γ ^ 3 := by
    have e : (p.R ^ 2 / p.γ ^ 2 + 1) * p.γ ^ 3 = p.R ^ 2 * p.γ + p.γ ^ 3 := by field_simp
    rw [e]; linarith
  rw [div_pow]
  exact le_of_mul_le_mul_right this (by positivity)

noncomputable def stopped (D : Data p) (w : Point p) : Point p := by
  classical
  exact if loss D w ≤ p.ε then w else nstep D (stepLength p) w

lemma execute_stopped (p : Params) (D : Instance p)
    (O : Oracle (Point p) (Point p × ℝ)) (hO : spec.admissible p D O)
    (K : ℕ) (s : (normalizedGd p).Seed) (ξ : (k : ℕ) → O.Seed k) :
    execute O (normalizedGd p) (fun _ => K) s ξ = (stopped D.val)^[K] 0 := by
  classical
  rw [execute_eq_of_answer_eq O (answer D.val) (fun h q ω => hO h (0, q) ω), execute_iterate]
  have gen : ∀ (st : (normalizedGd p).State) K,
      ((fun st => (normalizedGd p).update st (answer D.val ((normalizedGd p).query st).2))^[K]
        st).1 = (stopped D.val)^[K] st.1 := by
    intro st K
    induction K generalizing st with
    | zero => rfl
    | succ K ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      congr 1
      change (if (answer D.val st.1).2 ≤ p.ε then st else
        (st.1 - policy p (st.2 ++ [answer D.val st.1]) • (answer D.val st.1).1,
          st.2 ++ [answer D.val st.1])).1 = _
      simp only [stopped, answer, policy, List.getLast?_concat, nstep]
      by_cases h : loss D.val st.1 ≤ p.ε <;> simp [h]
  exact gen _ K

lemma stopped_reaches (D : Data p) {w : Point p} {m K : ℕ}
    (hm : m ≤ K) (hhit : loss D ((nstep D (stepLength p))^[m] w) ≤ p.ε) :
    loss D ((stopped D)^[K] w) ≤ p.ε := by
  classical
  have stay (x : Point p) (hx : loss D x ≤ p.ε) (k : ℕ) : (stopped D)^[k] x = x :=
    Function.iterate_fixed (by simp [stopped, hx]) k
  induction m generalizing w K with
  | zero => rwa [stay w hhit K]
  | succ m ih =>
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    by_cases hw : loss D w ≤ p.ε
    · rwa [stay w hw _]
    · rw [Function.iterate_succ_apply, show stopped D w = nstep D (stepLength p) w by simp [stopped, hw]]
      exact ih (by omega) (by simpa only [Function.iterate_succ_apply] using hhit)

lemma output_success (p : Params) (hp : spec.valid p) (D : Instance p)
    (O : Oracle (Point p) (Point p × ℝ)) (hO : spec.admissible p D O)
    (s : (normalizedGd p).Seed) (ξ : (k : ℕ) → O.Seed k) :
    loss D.val (execute O (normalizedGd p) (fun _ => ⌊(p.R / p.γ) ^ 2⌋₊ + 1) s ξ) ≤ p.ε := by
  obtain ⟨hγ, -, hε, hε2⟩ := hp
  have hε1 : p.ε < 1 := hε2.trans log_two_lt_one
  rw [execute_stopped p D O hO]
  set K := ⌊(p.R / p.γ) ^ 2⌋₊ + 1
  by_contra hfail
  have hmiss : ∀ t < K + 1, p.ε < loss D.val ((nstep D.val (stepLength p))^[t] 0) := by
    intro t ht
    by_contra h
    exact hfail (stopped_reaches D.val (by omega) (not_lt.1 h))
  have hb := miss_bound D hγ hε hε1 (K + 1) hmiss
  have hfl := Nat.lt_floor_add_one ((p.R / p.γ) ^ 2)
  push_cast [K] at hb
  linarith

end LongTails.Proofs.SeparableLogisticNormalizedStep

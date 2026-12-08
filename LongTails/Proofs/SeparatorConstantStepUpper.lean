import LongTails.Setups.SeparatorConstantStep
import LongTails.Proofs.Execution

open OracleTemplate Filter Topology
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparatorConstantStepUpper

open LongTails.Setups.SeparatorConstantStep

variable {p : Params} {η : ℝ}

noncomputable def step (η : ℝ) (z : Data p) (w : Point p) : Point p := (gd p η).update w (answer z w)

lemma step_of_separates {z : Data p} {w : Point p} (h : Separates z w) : step η z w = w := by
  classical
  simp [step, gd, answer, h]

lemma step_of_not {z : Data p} {w : Point p} (h : ¬ Separates z w) :
    step η z w = w - η • gradient z w := by
  classical
  simp [step, gd, answer, h]

lemma sigmoid_neg_le_exp (x : ℝ) : Real.sigmoid (-x) ≤ Real.exp (-x) := by
  rw [Real.sigmoid_def, neg_neg, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos x) (by linarith [Real.exp_pos x])

lemma mul_exp_neg_le {a x : ℝ} (ha : 1 ≤ a) (hx : a ≤ x) :
    x * Real.exp (-x) ≤ a * Real.exp (-a) := by
  have he := Real.add_one_le_exp (x - a)
  have h1 : x ≤ a * Real.exp (x - a) := by
    have : a * (x - a + 1) ≤ a * Real.exp (x - a) :=
      mul_le_mul_of_nonneg_left he (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hx)]
  have h2 : Real.exp (x - a) * Real.exp (-x) = Real.exp (-a) := by
    rw [← Real.exp_add]; ring_nf
  calc x * Real.exp (-x) ≤ a * Real.exp (x - a) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = a * Real.exp (-a) := by rw [mul_assoc, h2]

lemma sigmoid_mul_le {a : ℝ} (ha : 1 ≤ a) (x : ℝ) :
    Real.sigmoid (-x) * x ≤ Real.sigmoid (-x) * a + a * Real.exp (-a) := by
  have hea : 0 ≤ a * Real.exp (-a) := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hs := Real.sigmoid_nonneg (-x)
  rcases le_or_gt x a with h | h
  · nlinarith
  · calc Real.sigmoid (-x) * x ≤ Real.exp (-x) * x :=
          mul_le_mul_of_nonneg_right (sigmoid_neg_le_exp x) (by linarith)
      _ = x * Real.exp (-x) := mul_comm _ _
      _ ≤ a * Real.exp (-a) := mul_exp_neg_le ha h.le
      _ ≤ _ := by nlinarith

noncomputable def weight (z : Data p) (w : Point p) (i : Fin p.n) : ℝ :=
  Real.sigmoid (-⟪w, z i⟫)

noncomputable def mass (z : Data p) (w : Point p) : ℝ :=
  (p.n : ℝ)⁻¹ * ∑ i, weight z w i

noncomputable def push (z : Data p) (w : Point p) : Point p :=
  (p.n : ℝ)⁻¹ • ∑ i, weight z w i • z i

lemma weight_nonneg (z : Data p) (w : Point p) (i : Fin p.n) : 0 ≤ weight z w i :=
  Real.sigmoid_nonneg _

lemma gradient_eq (z : Data p) (w : Point p) : gradient z w = -push z w := rfl

lemma n_pos : (0 : ℝ) < (p.n : ℝ) := by exact_mod_cast p.n.pos

lemma mass_le_one (z : Data p) (w : Point p) : mass z w ≤ 1 := by
  unfold mass
  have h : ∑ i, weight z w i ≤ ∑ _i : Fin p.n, (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ => Real.sigmoid_le_one _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have hn := (n_pos (p := p))
  rw [inv_mul_le_iff₀ hn]; simpa using h

lemma mass_nonneg (z : Data p) (w : Point p) : 0 ≤ mass z w :=
  mul_nonneg (inv_nonneg.2 n_pos.le) (Finset.sum_nonneg fun _ _ => Real.sigmoid_nonneg _)

lemma mass_ge {z : Data p} {w : Point p} (h : ¬ Separates z w) :
    1 / (2 * (p.n : ℝ)) ≤ mass z w := by
  unfold Separates at h
  simp only [not_forall, not_lt] at h
  obtain ⟨i, hi⟩ := h
  have hw : (1 : ℝ) / 2 ≤ weight z w i := by
    have := Real.sigmoid_le (show (0 : ℝ) ≤ -⟪w, z i⟫ by linarith)
    rw [Real.sigmoid_zero] at this
    unfold weight; linarith
  have hsum : weight z w i ≤ ∑ j, weight z w j :=
    Finset.single_le_sum (fun j _ => weight_nonneg z w j) (Finset.mem_univ i)
  unfold mass
  have hn := (n_pos (p := p))
  rw [div_le_iff₀ (by positivity)]
  rw [show ((p.n : ℝ)⁻¹ * ∑ j, weight z w j) * (2 * (p.n : ℝ)) = 2 * ∑ j, weight z w j by
    field_simp]
  linarith

lemma inner_push (z : Data p) (w v : Point p) :
    ⟪v, push z w⟫ = (p.n : ℝ)⁻¹ * ∑ i, weight z w i * ⟪v, z i⟫ := by
  unfold push
  rw [real_inner_smul_right, inner_sum]
  simp_rw [real_inner_smul_right]

lemma norm_push_le {z : Data p} {R : ℝ} (hR : ∀ i, ‖z i‖ ≤ R) (w : Point p) :
    ‖push z w‖ ≤ R * mass z w := by
  unfold push mass
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 n_pos)]
  have h : ‖∑ i, weight z w i • z i‖ ≤ ∑ i, weight z w i * R := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg z w i)]
    exact mul_le_mul_of_nonneg_left (hR i) (weight_nonneg z w i)
  rw [← Finset.sum_mul] at h
  have hn := inv_pos.2 (n_pos (p := p))
  calc (p.n : ℝ)⁻¹ * ‖∑ i, weight z w i • z i‖ ≤ (p.n : ℝ)⁻¹ * ((∑ i, weight z w i) * R) :=
        mul_le_mul_of_nonneg_left h hn.le
    _ = R * ((p.n : ℝ)⁻¹ * ∑ i, weight z w i) := by ring

lemma inner_push_u {z : Data p} {u : Point p} {γ : ℝ} (hu : ∀ i, γ ≤ ⟪u, z i⟫) (w : Point p) :
    γ * mass z w ≤ ⟪u, push z w⟫ := by
  rw [inner_push]
  unfold mass
  rw [mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.2 n_pos.le)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hu i) (weight_nonneg z w i)

noncomputable def logTerm (p : Params) : ℝ := Real.log (2 * Real.exp 1 * p.n)

lemma inner_push_self_le {z : Data p} {w : Point p} (h : ¬ Separates z w) :
    ⟪w, push z w⟫ ≤ 2 * logTerm p * mass z w := by
  unfold logTerm
  set a := Real.log (2 * Real.exp 1 * p.n) with ha_def
  have hn := (n_pos (p := p))
  have ha : a = Real.log (2 * p.n) + 1 := by
    rw [ha_def, show 2 * Real.exp 1 * (p.n : ℝ) = (2 * p.n) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  have ha1 : 1 ≤ a := by
    rw [ha]
    have : 0 ≤ Real.log (2 * p.n) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ p.n := by exact_mod_cast p.n.pos
      linarith)
    linarith
  have hexp : Real.exp (-a) ≤ 1 / (2 * p.n) := by
    rw [ha, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    have h1 : Real.exp (-1) ≤ 1 := by
      rw [Real.exp_le_one_iff]; norm_num
    have h2 : 0 < (2 * (p.n : ℝ))⁻¹ := by positivity
    calc (2 * (p.n : ℝ))⁻¹ * Real.exp (-1) ≤ (2 * (p.n : ℝ))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h1 h2.le
      _ = 1 / (2 * p.n) := by ring
  have hm := mass_ge h
  rw [inner_push]
  have hsum : ∑ i, weight z w i * ⟪w, z i⟫ ≤ ∑ i, (weight z w i * a + a * Real.exp (-a)) :=
    Finset.sum_le_sum fun i _ => sigmoid_mul_le ha1 _
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn' := inv_pos.2 hn
  have key : (p.n : ℝ)⁻¹ * ∑ i, weight z w i * ⟪w, z i⟫ ≤
      mass z w * a + a * Real.exp (-a) := by
    unfold mass
    calc (p.n : ℝ)⁻¹ * ∑ i, weight z w i * ⟪w, z i⟫
        ≤ (p.n : ℝ)⁻¹ * ((∑ i, weight z w i) * a + (p.n : ℝ) * (a * Real.exp (-a))) :=
          mul_le_mul_of_nonneg_left hsum hn'.le
      _ = (p.n : ℝ)⁻¹ * (∑ i, weight z w i) * a + a * Real.exp (-a) := by
          field_simp
  have : a * Real.exp (-a) ≤ a * mass z w :=
    mul_le_mul_of_nonneg_left (hexp.trans hm) (by linarith)
  linarith

lemma step_not_eq {z : Data p} {w : Point p} (h : ¬ Separates z w) :
    step η z w = w + η • push z w := by
  rw [step_of_not h, gradient_eq, smul_neg, sub_neg_eq_add]

lemma logTerm_ge_one (p : Params) : 1 ≤ logTerm p := by
  have hn : (1 : ℝ) ≤ p.n := by exact_mod_cast p.n.pos
  unfold logTerm
  rw [show 2 * Real.exp 1 * (p.n : ℝ) = (2 * p.n) * Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  have : 0 ≤ Real.log (2 * p.n) := Real.log_nonneg (by linarith)
  linarith

noncomputable def anchor (p : Params) (η γ R : ℝ) : ℝ := (2 * logTerm p + η * R ^ 2 / 2) / γ

lemma one_step {z : Data p} {u w : Point p} {γ R : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hu : ∀ i, γ ≤ ⟪u, z i⟫) (hR : ∀ i, ‖z i‖ ≤ R) (h : ¬ Separates z w) :
    ‖step η z w - anchor p η γ R • u‖ ^ 2 ≤ ‖w - anchor p η γ R • u‖ ^ 2 ∧
      ⟪w, u⟫ + η * γ / (2 * p.n) ≤ ⟪step η z w, u⟫ := by
  have hn := (n_pos (p := p))
  have hM1 := mass_le_one z w
  have hM0 := mass_nonneg z w
  have hMg := mass_ge h
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR ⟨0, p.n.pos⟩)
  have hself := inner_push_self_le h
  have hu' := inner_push_u hu w
  have hnorm := norm_push_le hR w
  have hLγ : anchor p η γ R * γ = 2 * logTerm p + η * R ^ 2 / 2 := by
    rw [anchor]; field_simp
  set M := mass z w
  set L := anchor p η γ R with hL
  set a := logTerm p
  rw [step_not_eq h]
  constructor
  · have hexp : w + η • push z w - L • u = (w - L • u) + η • push z w := by abel
    rw [hexp, norm_add_sq_real, inner_sub_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    have hsq : ‖push z w‖ ^ 2 ≤ R ^ 2 * M := by
      have h1 : ‖push z w‖ ^ 2 ≤ (R * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have h2 : (R * M) ^ 2 ≤ R ^ 2 * M := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg R)
      linarith
    have huL : L * ⟪u, push z w⟫ ≥ L * (γ * M) := by
      have hL0 : 0 ≤ L := by
        rw [hL, anchor]
        have := logTerm_ge_one p
        positivity
      exact mul_le_mul_of_nonneg_left hu' hL0
    have key : 2 * (η * (⟪w, push z w⟫ - L * ⟪u, push z w⟫)) + (η * ‖push z w‖) ^ 2 ≤ 0 := by
      have e1 : ⟪w, push z w⟫ - L * ⟪u, push z w⟫ ≤ 2 * a * M - L * γ * M := by
        have : L * (γ * M) = L * γ * M := by ring
        linarith
      rw [hLγ] at e1
      have e2 : (η * ‖push z w‖) ^ 2 ≤ η ^ 2 * (R ^ 2 * M) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      nlinarith
    linarith
  · rw [inner_add_left, real_inner_smul_left]
    have : η * γ / (2 * p.n) ≤ η * ⟪push z w, u⟫ := by
      rw [real_inner_comm]
      have h1 : γ * (1 / (2 * p.n)) ≤ γ * M := mul_le_mul_of_nonneg_left hMg hγ.le
      have h2 : η * (γ * (1 / (2 * p.n))) ≤ η * ⟪u, push z w⟫ :=
        mul_le_mul_of_nonneg_left (h1.trans hu') hη.le
      calc η * γ / (2 * p.n) = η * (γ * (1 / (2 * p.n))) := by ring
        _ ≤ _ := h2
    linarith

lemma trajectory {z : Data p} {u : Point p} {γ R : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hu : ∀ i, γ ≤ ⟪u, z i⟫) (hR : ∀ i, ‖z i‖ ≤ R) (hu1 : ‖u‖ = 1) :
    ∀ N : ℕ, (∀ t < N, ¬ Separates z ((step η z)^[t] 0)) →
      ‖(step η z)^[N] 0 - anchor p η γ R • u‖ ^ 2 ≤ anchor p η γ R ^ 2 ∧
        N * (η * γ / (2 * p.n)) ≤ ⟪(step η z)^[N] 0, u⟫ := by
  intro N
  induction N with
  | zero =>
      intro _
      simp [norm_smul, hu1]
  | succ N ih =>
      intro hN
      obtain ⟨h1, h2⟩ := ih fun t ht => hN t (by omega)
      obtain ⟨s1, s2⟩ := one_step hγ hη hu hR (hN N (by omega))
      rw [Function.iterate_succ_apply']
      push_cast
      constructor
      · linarith
      · linarith

lemma separated_by {z : Data p} {u : Point p} {γ R : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hu : ∀ i, γ ≤ ⟪u, z i⟫) (hR : ∀ i, ‖z i‖ ≤ R) (hu1 : ‖u‖ = 1) :
    ∃ t : ℕ, (t : ℝ) * γ ^ 2 ≤ 4 * p.n * (2 * logTerm p + η * R ^ 2 / 2) / η ∧
      Separates z ((step η z)^[t] 0) := by
  have hn := (n_pos (p := p))
  set L := anchor p η γ R with hL
  have hL0 : 0 ≤ L := by
    rw [hL, anchor]
    have := logTerm_ge_one p
    positivity
  set X := 4 * p.n * L / (η * γ) with hX
  have hηγ : 0 < η * γ := mul_pos hη hγ
  set N := ⌊X⌋₊ + 1 with hNdef
  have hex : ∃ t < N, Separates z ((step η z)^[t] 0) := by
    by_contra hno
    push Not at hno
    obtain ⟨h1, h2⟩ := trajectory hγ hη hu hR hu1 N hno
    have hin : ⟪(step η z)^[N] 0, u⟫ ≤ 2 * L := by
      have e : ⟪(step η z)^[N] 0, u⟫ = ⟪(step η z)^[N] 0 - L • u, u⟫ + L := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu1]; ring
      have c1 := real_inner_le_norm ((step η z)^[N] 0 - L • u) u
      rw [hu1, mul_one] at c1
      have c2 : ‖(step η z)^[N] 0 - L • u‖ ≤ L := by
        nlinarith [norm_nonneg ((step η z)^[N] 0 - L • u)]
      linarith
    have hNX : (N : ℝ) ≤ X := by
      rw [hX, le_div_iff₀ hηγ]
      have e : (N : ℝ) * (η * γ) = 2 * p.n * ((N : ℝ) * (η * γ / (2 * p.n))) := by
        field_simp
      have := h2.trans hin
      nlinarith
    have hfl := Nat.lt_floor_add_one X
    have hN : (N : ℝ) = ⌊X⌋₊ + 1 := by rw [hNdef]; push_cast; ring
    linarith
  obtain ⟨t, htN, hs⟩ := hex
  refine ⟨t, ?_, hs⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have ht : (t : ℝ) ≤ X := by
    have : t ≤ ⌊X⌋₊ := by omega
    exact (Nat.cast_le.2 this).trans (Nat.floor_le hX0)
  have hLγ : L * γ = 2 * logTerm p + η * R ^ 2 / 2 := by rw [hL, anchor]; field_simp
  calc (t : ℝ) * γ ^ 2 ≤ X * γ ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg γ)
    _ = 4 * p.n * (L * γ) / η := by rw [hX]; field_simp
    _ = _ := by rw [hLγ]

lemma radius_bound (z : Data p) (i : Fin p.n) : ‖z i‖ ≤ radius z := by
  unfold radius
  exact le_ciSup (f := fun j => ‖z j‖) (Set.finite_range _).bddAbove i

lemma exists_direction (z : Data p) {γ' : ℝ} (h : γ' < margin z) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, γ' ≤ ⟪u, z i⟫ := by
  have : Nonempty {u : Point p // ‖u‖ = 1} :=
    ⟨⟨EuclideanSpace.single ⟨0, p.d.pos⟩ 1, by simp⟩⟩
  obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup h
  exact ⟨u.val, u.property, fun i => hu.le.trans (ciInf_le (Set.finite_range _).bddBelow i)⟩

lemma first_separation (z : Data p) (hγ : 0 < margin z) (hη : 0 < η) :
    ∃ t : ℕ, (t : ℝ) * margin z ^ 2 ≤
        4 * p.n * (2 * logTerm p + η * radius z ^ 2 / 2) / η ∧
      Separates z ((step η z)^[t] 0) := by
  classical
  have hR := radius_bound z
  obtain ⟨u0, hu01, hu0⟩ := exists_direction z (half_lt_self hγ)
  obtain ⟨t0, -, hs0⟩ := separated_by (half_pos hγ) hη hu0 hR hu01
  have hex : ∃ t, Separates z ((step η z)^[t] 0) := ⟨t0, hs0⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  set B := 4 * p.n * (2 * logTerm p + η * radius z ^ 2 / 2) / η
  have hall : ∀ γ' ∈ Set.Ioo 0 (margin z), (Nat.find hex : ℝ) * γ' ^ 2 ≤ B := by
    rintro γ' ⟨h0, h1⟩
    obtain ⟨u, hu1, hu⟩ := exists_direction z h1
    obtain ⟨t, ht, hs⟩ := separated_by h0 hη hu hR hu1
    have : Nat.find hex ≤ t := Nat.find_min' hex hs
    calc (Nat.find hex : ℝ) * γ' ^ 2 ≤ t * γ' ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast this) (sq_nonneg _)
      _ ≤ B := ht
  have hlim : Tendsto (fun γ' : ℝ => (Nat.find hex : ℝ) * γ' ^ 2) (𝓝[<] margin z)
      (𝓝 ((Nat.find hex : ℝ) * margin z ^ 2)) :=
    ((continuous_const.mul (continuous_pow 2)).tendsto _).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsLT hγ) fun γ' h => hall γ' h)

lemma iterate_stable {z : Data p} {t : ℕ} (hs : Separates z ((step η z)^[t] 0)) :
    ∀ K, t ≤ K → (step η z)^[K] 0 = (step η z)^[t] 0 := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K _ ih => rw [Function.iterate_succ_apply', ih, step_of_separates hs]

lemma execute_eq (z : Data p) (O : Oracle (Point p) (Point p × Bool))
    (hO : ∀ history q seed, O.answer history q seed = answer z q.2) (K : ℕ)
    (seed : (gd p η).Seed) (ξ : (k : ℕ) → O.Seed k) :
    execute O (gd p η) (fun _ => K) seed ξ = (step η z)^[K] 0 := by
  rw [execute_eq_of_answer_eq O (answer z) (fun k q s => hO k (0, q) s), execute_iterate]
  rfl

lemma separates_at_budget (p : Params) (hγ : 0 < p.γ) (hη : 0 < η) (z : Instance p)
    (O : Oracle (Point p) (Point p × Bool))
    (hO : ∀ history q seed, O.answer history q seed = answer z.val q.2)
    (seed : (gd p η).Seed) (ξ : (k : ℕ) → O.Seed k) :
    Separates z.val (execute O (gd p η) (fun _ => ⌊2 * p.n * (p.R ^ 2 / p.γ ^ 2) +
      8 * p.n * (p.R ^ 2 / p.γ ^ 2) * Real.log (2 * Real.exp 1 * p.n) / (η * p.R ^ 2)⌋₊) seed ξ) := by
  obtain ⟨hm, hr⟩ := z.property
  have hγR : p.γ ≤ p.R := by
    have hle : margin z.val ≤ radius z.val := by
      have : Nonempty {u : Point p // ‖u‖ = 1} :=
        ⟨⟨EuclideanSpace.single ⟨0, p.d.pos⟩ 1, by simp⟩⟩
      refine ciSup_le fun u => (ciInf_le (Set.finite_range _).bddBelow ⟨0, p.n.pos⟩).trans ?_
      exact (real_inner_le_norm _ _).trans (by rw [u.property, one_mul]; exact radius_bound _ _)
    rwa [hm, hr] at hle
  have hRpos : 0 < p.R := hγ.trans_le hγR
  obtain ⟨t, ht, hs⟩ := first_separation z.val (by rw [hm]; exact hγ) hη
  rw [hm, hr] at ht
  have hK : t ≤ ⌊2 * p.n * (p.R ^ 2 / p.γ ^ 2) +
      8 * p.n * (p.R ^ 2 / p.γ ^ 2) * Real.log (2 * Real.exp 1 * p.n) / (η * p.R ^ 2)⌋₊ := by
    apply Nat.le_floor
    have hγ2 : 0 < p.γ ^ 2 := by positivity
    rw [← le_div_iff₀ hγ2] at ht
    calc (t : ℝ) ≤ 4 * p.n * (2 * logTerm p + η * p.R ^ 2 / 2) / η / p.γ ^ 2 := ht
      _ = _ := by unfold logTerm; field_simp; ring
  rw [execute_eq z.val O hO, iterate_stable hs _ hK]
  exact hs

lemma stepsize_pos (p : Params) (hp : spec.valid p) :
    0 < 8 * Real.log (2 * Real.exp 1 * p.n) / p.R ^ 2 := by
  have h1 := logTerm_ge_one p
  unfold logTerm at h1
  have := hp.2.2.2.1
  have : 0 < Real.log (2 * Real.exp 1 * p.n) := by linarith
  positivity

lemma separates_tuned (p : Params) (hp : spec.valid p) (z : Instance p)
    (O : Oracle (Point p) (Point p × Bool))
    (hO : ∀ history q seed, O.answer history q seed = answer z.val q.2) :
    ∀ᵐ ω ∂(((gd p (8 * Real.log (2 * Real.exp 1 * p.n) / p.R ^ 2)).law : MeasureTheory.Measure _).prod
        (O.law : MeasureTheory.Measure _)),
      Separates z.val (execute O (gd p (8 * Real.log (2 * Real.exp 1 * p.n) / p.R ^ 2))
        (fun _ => ⌊3 * p.n * (p.R ^ 2 / p.γ ^ 2)⌋₊) ω.1 ω.2) :=
  Filter.Eventually.of_forall fun ω => by
    have hγ := hp.2.2.1
    have hR := hp.2.2.2.1
    have h := separates_at_budget p hγ (stepsize_pos p hp) z O hO ω.1 ω.2
    have h1 := logTerm_ge_one p
    unfold logTerm at h1
    have hl : Real.log (2 * Real.exp 1 * p.n) ≠ 0 := by intro h0; rw [h0] at h1; norm_num at h1
    set L := Real.log (2 * Real.exp 1 * p.n)
    have e : 2 * p.n * (p.R ^ 2 / p.γ ^ 2) + 8 * p.n * (p.R ^ 2 / p.γ ^ 2) *
        L / (8 * L / p.R ^ 2 * p.R ^ 2) = 3 * p.n * (p.R ^ 2 / p.γ ^ 2) := by
      field_simp; ring
    rw [e] at h
    exact h

end LongTails.Proofs.SeparatorConstantStepUpper

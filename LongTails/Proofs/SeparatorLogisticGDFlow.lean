import LongTails.Proofs.SeparatorLogisticGDUpper
import Mathlib.Tactic.Module
import LongTails.TemplateLowerBound

open OracleTemplate MeasureTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparatorLogisticGDFlow

open LongTails.Setups.SeparatorLogisticGD LongTails.Proofs.SeparatorLogisticGDUpper

variable {p : Params}

structure Gate (p : Params) : Prop where
  n5 : 5 ≤ (p.n : ℕ)
  d2 : 2 ≤ (p.d : ℕ)
  γpos : 0 < p.γ
  ηpos : 0 < p.η
  γR : 8 * p.γ ^ 2 ≤ p.R ^ 2
  R0 : 0 ≤ p.R

noncomputable def e0 (h : Gate p) : Point p :=
  EuclideanSpace.single ⟨0, by have := h.d2; omega⟩ 1

noncomputable def e1 (h : Gate p) : Point p :=
  EuclideanSpace.single ⟨1, by have := h.d2; omega⟩ 1

noncomputable def q (p : Params) : ℝ := Real.sqrt (p.R ^ 2 - p.γ ^ 2)

noncomputable def ra (h : Gate p) : Point p := p.γ • e0 h + q p • e1 h

noncomputable def rb (h : Gate p) : Point p := p.γ • e0 h - q p • e1 h

noncomputable def data (h : Gate p) : Data p := fun i => if (i : ℕ) = 0 then rb h else ra h

noncomputable def cross (p : Params) : ℝ := 2 * p.γ ^ 2 - p.R ^ 2

lemma q_sq (h : Gate p) : q p ^ 2 = p.R ^ 2 - p.γ ^ 2 := by
  unfold q
  rw [Real.sq_sqrt]
  nlinarith [h.γR, sq_nonneg p.γ]

lemma e00 (h : Gate p) : ⟪e0 h, e0 h⟫ = 1 := by simp [e0]
lemma e11 (h : Gate p) : ⟪e1 h, e1 h⟫ = 1 := by simp [e1]
lemma e01 (h : Gate p) : ⟪e0 h, e1 h⟫ = 0 := by
  simp [e0, e1, EuclideanSpace.inner_single_left]
lemma e10 (h : Gate p) : ⟪e1 h, e0 h⟫ = 0 := by rw [real_inner_comm, e01]

lemma inner_aa (h : Gate p) : ⟪ra h, ra h⟫ = p.R ^ 2 := by
  simp only [ra, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    e00, e11, e01, e10]
  nlinarith [q_sq h]

lemma inner_bb (h : Gate p) : ⟪rb h, rb h⟫ = p.R ^ 2 := by
  simp only [rb, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    e00, e11, e01, e10]
  nlinarith [q_sq h]

lemma inner_ab (h : Gate p) : ⟪ra h, rb h⟫ = cross p := by
  simp only [ra, rb, cross, inner_add_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, e00, e11, e01, e10]
  nlinarith [q_sq h]

lemma inner_ba (h : Gate p) : ⟪rb h, ra h⟫ = cross p := by rw [real_inner_comm, inner_ab]

lemma R_pos (h : Gate p) : 0 < p.R ^ 2 := by nlinarith [h.γR, h.γpos]

noncomputable def i0 (h : Gate p) : Fin p.n := ⟨0, by have := h.n5; omega⟩
noncomputable def i1 (h : Gate p) : Fin p.n := ⟨1, by have := h.n5; omega⟩

lemma data_i0 (h : Gate p) : data h (i0 h) = rb h := by simp [data, i0]
lemma data_i1 (h : Gate p) : data h (i1 h) = ra h := by simp [data, i1]

lemma sum_data {M : Type*} [AddCommGroup M] [Module ℝ M] (h : Gate p) (F : Point p → M) :
    ∑ i, F (data h i) = F (rb h) + ((p.n : ℝ) - 1) • F (ra h) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i0 h)), data_i0]
  congr 1
  have hrest : ∀ i ∈ Finset.univ.erase (i0 h), F (data h i) = F (ra h) := by
    intro i hi
    have hne : i ≠ i0 h := Finset.ne_of_mem_erase hi
    have : (i : ℕ) ≠ 0 := fun h0 => hne (Fin.ext (by simp [i0, h0]))
    simp [data, this]
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  congr 1
  have : 1 ≤ (p.n : ℕ) := p.n.pos
  push_cast [Nat.cast_sub this]
  ring

lemma separates_iff (h : Gate p) (w : Point p) :
    Separates (data h) w ↔ 0 < ⟪w, ra h⟫ ∧ 0 < ⟪w, rb h⟫ := by
  constructor
  · intro hs
    exact ⟨by simpa [data_i1] using hs (i1 h), by simpa [data_i0] using hs (i0 h)⟩
  · rintro ⟨ha, hb⟩ i
    unfold data
    split_ifs
    · exact hb
    · exact ha

lemma norm_ra (h : Gate p) : ‖ra h‖ = p.R := by
  have h2 : ‖ra h‖ ^ 2 = p.R ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner_aa]
  exact (pow_left_inj₀ (norm_nonneg _) h.R0 two_ne_zero).1 h2

lemma R_nonneg (h : Gate p) : 0 ≤ p.R := h.R0

lemma norm_rb (h : Gate p) : ‖rb h‖ = p.R := by
  have h2 : ‖rb h‖ ^ 2 = p.R ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner_bb]
  exact (pow_left_inj₀ (norm_nonneg _) h.R0 two_ne_zero).1 h2

lemma norm_e0 (h : Gate p) : ‖e0 h‖ = 1 := by simp [e0]

lemma radius_data (h : Gate p) : radius (data h) = p.R := by
  unfold radius
  have : (fun i => ‖data h i‖) = fun _ => p.R := by
    funext i; unfold data; split_ifs
    · exact norm_rb h
    · exact norm_ra h
  rw [this, ciSup_const]

lemma inner_u_bound (h : Gate p) (u : Point p) (hu : ‖u‖ = 1) :
    ⨅ i, ⟪u, data h i⟫ ≤ p.γ := by
  have hb : BddBelow (Set.range fun i => ⟪u, data h i⟫) := (Set.finite_range _).bddBelow
  have h0 := ciInf_le hb (i0 h)
  have h1 := ciInf_le hb (i1 h)
  simp only [data_i0, data_i1] at h0 h1
  have hsum : ⟪u, rb h⟫ + ⟪u, ra h⟫ = 2 * p.γ * ⟪u, e0 h⟫ := by
    simp only [ra, rb, inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  have he : ⟪u, e0 h⟫ ≤ 1 := by
    have := real_inner_le_norm u (e0 h)
    have hn : ‖e0 h‖ = 1 := by simp [e0]
    rw [hu, hn] at this; linarith
  have := h.γpos
  nlinarith

lemma margin_data (h : Gate p) : margin (data h) = p.γ := by
  unfold margin
  have hne : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨e0 h, by simp [e0]⟩⟩
  apply le_antisymm
  · exact ciSup_le fun u => inner_u_bound h u.val u.property
  · have hbdd : BddAbove (Set.range fun u : {u : Point p // ‖u‖ = 1} => ⨅ i, ⟪u.val, data h i⟫) :=
      ⟨p.γ, by rintro _ ⟨u, rfl⟩; exact inner_u_bound h u.val u.property⟩
    refine le_ciSup_of_le hbdd ⟨e0 h, by simp [e0]⟩ ?_
    refine le_ciInf fun i => ?_
    unfold data
    split_ifs <;> simp [ra, rb, inner_add_right, inner_sub_right, real_inner_smul_right, e01, norm_e0]

noncomputable def inst (h : Gate p) : Instance p := ⟨data h, margin_data h, radius_data h⟩

noncomputable def sA (p : Params) (c : ℝ × ℝ) : ℝ := c.1 * p.R ^ 2 + c.2 * cross p
noncomputable def sB (p : Params) (c : ℝ × ℝ) : ℝ := c.1 * cross p + c.2 * p.R ^ 2

noncomputable def advance (p : Params) (c : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if 0 < sA p c ∧ 0 < sB p c then c else
    (c.1 + p.η / p.n * ((p.n : ℝ) - 1) * Real.sigmoid (-sA p c),
      c.2 + p.η / p.n * Real.sigmoid (-sB p c))

noncomputable def coef (p : Params) (t : ℕ) : ℝ × ℝ := (advance p)^[t] (0, 0)

lemma point_scores (h : Gate p) (c : ℝ × ℝ) :
    ⟪c.1 • ra h + c.2 • rb h, ra h⟫ = sA p c ∧ ⟪c.1 • ra h + c.2 • rb h, rb h⟫ = sB p c := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, inner_aa, inner_bb, inner_ab, inner_ba]
  exact ⟨rfl, rfl⟩

lemma coef_succ (p : Params) (t : ℕ) : coef p (t + 1) = advance p (coef p t) :=
  Function.iterate_succ_apply' _ _ _

lemma iterate_eq (h : Gate p) (t : ℕ) :
    (step (data h))^[t] 0 = (coef p t).1 • ra h + (coef p t).2 • rb h := by
  induction t with
  | zero => simp [coef]
  | succ t ih =>
      rw [Function.iterate_succ_apply', ih, coef_succ]
      set c := coef p t
      obtain ⟨hA, hB⟩ := point_scores h c
      by_cases hs : 0 < sA p c ∧ 0 < sB p c
      · have hsep : Separates (data h) (c.1 • ra h + c.2 • rb h) := by
          rw [separates_iff, hA, hB]; exact hs
        rw [step_of_separates hsep]
        simp [advance, hs]
      · have hsep : ¬ Separates (data h) (c.1 • ra h + c.2 • rb h) := by
          rw [separates_iff, hA, hB]; exact hs
        rw [step_not_eq hsep]
        simp only [advance, hs, ite_false]
        unfold push weight
        rw [sum_data h (fun v => Real.sigmoid (-⟪c.1 • ra h + c.2 • rb h, v⟫) • v), hA, hB]
        module

noncomputable def θ (p : Params) : ℝ := p.η * p.R ^ 2 / p.n

noncomputable def hgt (p : Params) : ℝ := Real.log (((p.n : ℝ) - 3) / 2)

noncomputable def horizon (p : Params) : ℝ := 3 * p.n * (hgt p - θ p) / (16 * p.η * p.γ ^ 2)

lemma cross_le (h : Gate p) : cross p ≤ 0 := by
  unfold cross; nlinarith [h.γR, sq_nonneg p.γ]

lemma cross_ge : -p.R ^ 2 ≤ cross p := by
  unfold cross; nlinarith [sq_nonneg p.γ]

lemma sA_advance (c : ℝ × ℝ) (hns : ¬ (0 < sA p c ∧ 0 < sB p c)) :
    sA p (advance p c) = sA p c + p.η / p.n *
      (((p.n : ℝ) - 1) * Real.sigmoid (-sA p c) * p.R ^ 2 + Real.sigmoid (-sB p c) * cross p) := by
  rw [advance, ite_eq_right hns]
  simp only [sA]
  ring

lemma sA_lower_step (h : Gate p) (c : ℝ × ℝ) (hns : ¬ (0 < sA p c ∧ 0 < sB p c)) :
    sA p c - θ p ≤ sA p (advance p c) ∧
      (sA p c ≤ hgt p → sA p c + θ p ≤ sA p (advance p c)) := by
  rw [sA_advance c hns]
  have hn := (n_pos (p := p))
  have hn5 : (5 : ℝ) ≤ p.n := by exact_mod_cast h.n5
  have hR := R_pos h
  have hη := h.ηpos
  have hcB : -p.R ^ 2 ≤ Real.sigmoid (-sB p c) * cross p := by
    have h1 := Real.sigmoid_le_one (-sB p c)
    have h0 := Real.sigmoid_nonneg (-sB p c)
    nlinarith [cross_le h, cross_ge (p := p)]
  have hA0 := Real.sigmoid_nonneg (-sA p c)
  have hcoef : 0 < p.η / p.n := div_pos hη hn
  have hθ : θ p = p.η / p.n * p.R ^ 2 := by unfold θ; ring
  constructor
  · have : 0 ≤ ((p.n : ℝ) - 1) * Real.sigmoid (-sA p c) * p.R ^ 2 := by
      have : 0 ≤ (p.n : ℝ) - 1 := by linarith
      positivity
    have : -p.R ^ 2 ≤ ((p.n : ℝ) - 1) * Real.sigmoid (-sA p c) * p.R ^ 2 +
        Real.sigmoid (-sB p c) * cross p := by linarith
    rw [hθ]
    nlinarith
  · intro hle
    have hsig : 2 ≤ ((p.n : ℝ) - 1) * Real.sigmoid (-sA p c) := by
      have he : Real.exp (sA p c) ≤ ((p.n : ℝ) - 3) / 2 := by
        calc Real.exp (sA p c) ≤ Real.exp (hgt p) := Real.exp_le_exp.2 hle
          _ = _ := by unfold hgt; rw [Real.exp_log (by linarith)]
      rw [Real.sigmoid_def, neg_neg]
      have hpos : 0 < 1 + Real.exp (sA p c) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      linarith
    have : 2 * p.R ^ 2 ≤ ((p.n : ℝ) - 1) * Real.sigmoid (-sA p c) * p.R ^ 2 := by
      nlinarith
    have : p.R ^ 2 ≤ ((p.n : ℝ) - 1) * Real.sigmoid (-sA p c) * p.R ^ 2 +
        Real.sigmoid (-sB p c) * cross p := by linarith
    rw [hθ]
    nlinarith

lemma sA_lower (h : Gate p) (t : ℕ)
    (hpre : ∀ s < t, ¬ (0 < sA p (coef p s) ∧ 0 < sB p (coef p s))) :
    min (t * θ p) (hgt p - θ p) ≤ sA p (coef p t) := by
  induction t with
  | zero =>
      simp only [coef, Function.iterate_zero, id, sA, CharP.cast_eq_zero, zero_mul,
        add_zero]
      exact min_le_left _ _
  | succ t ih =>
      have ih' := ih fun s hs => hpre s (by omega)
      obtain ⟨h1, h2⟩ := sA_lower_step h (coef p t) (hpre t (by omega))
      rw [coef_succ]
      push_cast
      by_cases hle : sA p (coef p t) ≤ hgt p
      · have := h2 hle
        rcases min_le_iff.1 ih' with hc | hc
        · exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (by linarith)
      · push Not at hle
        exact (min_le_right _ _).trans (by linarith)

lemma beta_le (h : Gate p) (t : ℕ) : (coef p t).2 ≤ p.η / p.n * t := by
  induction t with
  | zero => simp [coef]
  | succ t ih =>
      rw [coef_succ]
      have hc : 0 ≤ p.η / p.n := div_nonneg h.ηpos.le (n_pos (p := p)).le
      unfold advance
      split_ifs
      · push_cast; nlinarith
      · push_cast
        have := Real.sigmoid_le_one (-sB p (coef p t))
        nlinarith

lemma identity (c : ℝ × ℝ) :
    p.R ^ 2 * sB p c - cross p * sA p c = c.2 * (p.R ^ 4 - cross p ^ 2) := by
  unfold sA sB; ring

lemma no_separation (h : Gate p) (t : ℕ) (ht : (t : ℝ) ≤ horizon p) :
    ¬ Separates (data h) ((step (data h))^[t] 0) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro hsep
  rw [iterate_eq, separates_iff, (point_scores h _).1, (point_scores h _).2] at hsep
  obtain ⟨hA, hB⟩ := hsep
  have hpre : ∀ s < t, ¬ (0 < sA p (coef p s) ∧ 0 < sB p (coef p s)) := by
    intro s hs hcon
    apply ih s hs (le_trans (by exact_mod_cast hs.le) ht)
    rw [iterate_eq, separates_iff, (point_scores h _).1, (point_scores h _).2]
    exact hcon
  have hlow := sA_lower h t hpre
  have hβ := beta_le h t
  have hid := identity (p := p) (coef p t)
  have hR := R_pos h
  have hγ := h.γpos
  have hη := h.ηpos
  have hn := (n_pos (p := p))
  have hcr : 3 / 4 * p.R ^ 2 ≤ -cross p := by unfold cross; nlinarith [h.γR]
  have hdet0 : 0 ≤ p.R ^ 4 - cross p ^ 2 := by unfold cross; nlinarith [h.γR, sq_nonneg p.γ]
  have hdet1 : p.R ^ 4 - cross p ^ 2 ≤ 4 * p.γ ^ 2 * p.R ^ 2 := by
    unfold cross; nlinarith [sq_nonneg p.γ]
  have hkey : 3 / 4 * p.R ^ 2 * sA p (coef p t) < p.η / p.n * t * (4 * p.γ ^ 2 * p.R ^ 2) := by
    have e1 : 3 / 4 * p.R ^ 2 * sA p (coef p t) ≤ -cross p * sA p (coef p t) :=
      mul_le_mul_of_nonneg_right hcr hA.le
    have e2 : (coef p t).2 * (p.R ^ 4 - cross p ^ 2) ≤ p.η / p.n * t * (p.R ^ 4 - cross p ^ 2) :=
      mul_le_mul_of_nonneg_right hβ hdet0
    have e3 : p.η / p.n * t * (p.R ^ 4 - cross p ^ 2) ≤ p.η / p.n * t * (4 * p.γ ^ 2 * p.R ^ 2) :=
      mul_le_mul_of_nonneg_left hdet1 (by positivity)
    nlinarith
  have hkey' : sA p (coef p t) < 16 * p.η * p.γ ^ 2 * t / (3 * p.n) := by
    rw [lt_div_iff₀ (by positivity)]
    have : p.η / p.n * t * (4 * p.γ ^ 2 * p.R ^ 2) = p.R ^ 2 * (4 * p.η * p.γ ^ 2 * t / p.n) := by
      field_simp
    rw [this] at hkey
    have h2 : 3 / 4 * sA p (coef p t) < 4 * p.η * p.γ ^ 2 * t / p.n := by
      have := (mul_lt_mul_iff_right₀ hR).1 (by linarith : p.R ^ 2 * (3 / 4 * sA p (coef p t)) <
        p.R ^ 2 * (4 * p.η * p.γ ^ 2 * t / p.n))
      exact this
    rw [lt_div_iff₀ hn] at h2
    nlinarith
  rcases min_le_iff.1 hlow with hc | hc
  · have ht0 : 0 < (t : ℝ) := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; simp [coef, sA] at hA
      · exact_mod_cast h0
    have : (t : ℝ) * θ p < 16 * p.η * p.γ ^ 2 * t / (3 * p.n) := lt_of_le_of_lt hc hkey'
    unfold θ at this
    rw [show (t : ℝ) * (p.η * p.R ^ 2 / p.n) = p.R ^ 2 * (p.η * t / p.n) by ring,
      show 16 * p.η * p.γ ^ 2 * t / (3 * p.n) = 16 * p.γ ^ 2 / 3 * (p.η * t / p.n) by ring] at this
    have hpos : 0 < p.η * t / p.n := by positivity
    have := (mul_lt_mul_iff_left₀ hpos).1 this
    nlinarith [h.γR]
  · have : hgt p - θ p < 16 * p.η * p.γ ^ 2 * t / (3 * p.n) := lt_of_le_of_lt hc hkey'
    have hX : horizon p < t := by
      unfold horizon
      rw [div_lt_iff₀ (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at this
      nlinarith
    linarith

lemma zero_not_separates (z : Data p) : ¬ Separates z 0 := by
  intro hs
  have := hs ⟨0, p.n.pos⟩
  simp at this

lemma R_nonneg_of_instance (z : Instance p) : 0 ≤ p.R := by
  rw [← z.property.2]
  exact (norm_nonneg _).trans (radius_bound z.val ⟨0, p.n.pos⟩)

noncomputable def detOracle (z : Data p) : Oracle (Point p) (Point p × Bool) where
  answer _ q _ := answer z q.2

lemma not_ae_const {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (z : Data p)
    (out : Ω → Point p) (w : Point p) (hout : ∀ ω, out ω = w) (hz : ¬ Separates z w) :
    ¬ ∀ᵐ ω ∂(P : Measure Ω), Separates z (out ω) := by
  intro hs
  have hne : (ae (P : Measure Ω)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨ω, hω⟩ := hs.exists
  exact hz (hout ω ▸ hω)

lemma fails_of_iterate (z : Instance p) (b : Fin 1 → ℕ) (hz : ¬ Separates z.val ((step z.val)^[b 0] 0)) :
    ¬ spec.successful p z (fun seed : (gd p).Seed × ((k : ℕ) → (detOracle z.val).Seed k) =>
        execute (detOracle z.val) (gd p) b seed.1 seed.2)
      ⟨((gd p).law : Measure _).prod ((detOracle z.val).law : Measure _), inferInstance⟩ := by
  have heq : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  apply not_ae_const _ z.val _ _ _ hz
  intro ω
  rw [heq]
  exact execute_eq z.val (detOracle z.val) (fun _ _ _ => rfl) (b 0) ω.1 ω.2

lemma horizon_eq (h : Gate p) : horizon p =
    3 * p.n * (p.R ^ 2 / p.γ ^ 2) * (Real.log ((p.n - 3) / 2) - p.η * p.R ^ 2 / p.n) /
      (16 * p.η * p.R ^ 2) := by
  have hR := R_pos h
  have hR0 : p.R ≠ 0 := by rintro h0; rw [h0] at hR; norm_num at hR
  have := h.γpos
  have := h.ηpos
  unfold horizon hgt θ
  field_simp

end LongTails.Proofs.SeparatorLogisticGDFlow

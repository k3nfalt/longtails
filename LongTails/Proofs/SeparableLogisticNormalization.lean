import LongTails.Proofs.SeparableLogisticTrajectory

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticComparator
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticNormalization

lemma rows_scaled {p : Params} (D : Instance p) (hγ : 0 < p.γ) :
    0 < p.R ∧ ∃ (x : Fin p.n → Point p) (u : Point p),
      ‖u‖ = 1 ∧ (∀ i, ‖x i‖ ≤ 1) ∧ (∀ i, p.γ/(2*p.R) ≤ ⟪u, x i⟫) ∧
      ∀ i, signed D.val i = p.R • x i := by
  obtain ⟨u, hu, hi⟩ := exists_separator D hγ
  have hr (i : Fin p.n) : ‖signed D.val i‖ ≤ p.R := by
    exact (norm_signed_le D.val i).trans_eq D.property.2
  have hR : 0 < p.R := by
    have h := real_inner_le_norm u (signed D.val (0 : Fin p.n))
    rw [hu, one_mul] at h
    linarith [hi 0, hr 0]
  refine ⟨hR, fun i => p.R⁻¹ • signed D.val i, u, hu, ?_, ?_, ?_⟩
  · intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc
      _ ≤ p.R⁻¹*p.R := mul_le_mul_of_nonneg_left (hr i) (inv_nonneg.mpr hR.le)
      _ = _ := inv_mul_cancel₀ hR.ne'
  · intro i
    rw [real_inner_smul_right]
    calc
      _ = p.R⁻¹*(p.γ/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hi i) (inv_nonneg.mpr hR.le)
  · intro i; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

lemma score_scaled {p : Params} (D : Data p) (x : Fin p.n → Point p) {R : ℝ}
    (hR : R ≠ 0) (hr : ∀ i, signed D i = R • x i) (B : ℝ) (w : Point p) (i : Fin p.n) :
    ⟪(B/R) • w, signed D i⟫ = B * ⟪w, x i⟫ := by
  rw [hr i, real_inner_smul_left, real_inner_smul_right]; field_simp

lemma path_scaled {p : Params} (D : Data p) (x : Fin p.n → Point p) {R : ℝ}
    (hR : R ≠ 0) (hr : ∀ i, signed D i = R • x i) (B : ℝ) (t : ℕ) :
    (step D (B*(p.n : ℝ)/R^2))^[t] 0 = (B/R) • point x B t := by
  have hn : (p.n : ℝ) ≠ 0 := by exact_mod_cast p.n.ne_zero
  induction t with
  | zero => simp [point]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [step, gradient, smul_neg, sub_neg_eq_add, score_scaled D x hR hr, point, smul_add]
    congr 1
    rw [smul_smul, Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hr i]
    simp only [smul_smul]
    congr 1
    field_simp

lemma mass_of_scaled_failure {p : Params} (D : Data p) (x : Fin p.n → Point p) {R : ℝ}
    (hR : R ≠ 0) (hr : ∀ i, signed D i = R • x i) {B a : ℝ} {t : ℕ}
    (hfail : a < loss D ((step D (B*(p.n : ℝ)/R^2))^[t] 0)) :
    min (1/2) ((p.n : ℝ)*a/2) ≤ ∑ i, weight x B t i := by
  have hn : (0 : ℝ) < p.n := by exact_mod_cast p.n.pos
  rw [path_scaled D x hR hr] at hfail
  unfold loss at hfail
  simp_rw [score_scaled D x hR hr] at hfail
  rw [lt_div_iff₀ hn] at hfail
  simpa only [Fintype.card_fin] using
    mass_of_failure x B a t (by simpa only [Fintype.card_fin, mul_comm a] using hfail)

lemma mass_horizon {p : Params} (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) :
    let m := min (1/2) ((p.n : ℝ)*p.ε/2)
    let g := p.γ/(2*p.R)
    let B := 2/m
    let K := ⌊2*(p.n : ℝ)/(g^2*m)⌋₊ + 1
    ∃ j < K, loss D.val ((step D.val (B*(p.n : ℝ)/p.R^2))^[j] 0) ≤ p.ε := by
  obtain ⟨hR,x,u,hu,hx,hs,hr⟩ := rows_scaled D hγ
  let m := min (1/2) ((p.n : ℝ)*p.ε/2)
  let g := p.γ/(2*p.R)
  let B := 2/m
  let K := ⌊2*(p.n : ℝ)/(g^2*m)⌋₊+1
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  have hg : 0 < g := by dsimp [g]; positivity
  have hB : 2 ≤ B*m := by rw [show B = 2/m from rfl, div_mul_cancel₀ _ hm.ne']
  change ∃ j < K, _ ≤ _
  by_contra! h
  have hf (t : ℕ) (ht : t < K) : m ≤ ∑ i, weight x B t i :=
    mass_of_scaled_failure D.val x hR.ne' hr (h t ht)
  have ha := total_duration x B m K hf
  have hb := total_bound x u B hg hu hs hx hm hB K hf
  rw [Fintype.card_fin] at hb
  have hK := Nat.lt_floor_add_one (2*(p.n : ℝ)/(g^2*m))
  have hK' : 2*(p.n : ℝ)/(g^2*m) < (K : ℝ) := by simpa [K] using hK
  rw [div_lt_iff₀ (by positivity)] at hK'
  rw [le_div_iff₀ (sq_pos_of_pos hg)] at hb
  nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg g)]

end LongTails.Proofs.SeparableLogisticNormalization

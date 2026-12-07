import LongTails.Proofs.SeparatorLogisticGDUpper

open OracleTemplate Filter
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparatorLogisticGDPlanar

open LongTails.Setups.SeparatorLogisticGD LongTails.Proofs.SeparatorLogisticGDUpper

variable {p : Params}

section Geometry

variable (hd : (p.d : ℕ) = 2)
include hd

def i0 : Fin p.d := ⟨0, by omega⟩

def i1 : Fin p.d := ⟨1, by omega⟩

lemma univ_eq : (Finset.univ : Finset (Fin p.d)) = {i0 hd, i1 hd} := by
  ext j
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have := j.isLt
  rcases Nat.lt_or_ge j.val 1 with h | h
  · left; exact Fin.ext (show j.val = 0 by omega)
  · right; exact Fin.ext (show j.val = 1 by omega)

lemma i0_ne_i1 : i0 hd ≠ i1 hd := by
  intro h
  have := congrArg Fin.val h
  simp [i0, i1] at this

lemma inner_two (x y : Point p) : ⟪x, y⟫ = x (i0 hd) * y (i0 hd) + x (i1 hd) * y (i1 hd) := by
  rw [PiLp.inner_apply, univ_eq hd, Finset.sum_pair (i0_ne_i1 hd)]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

noncomputable def perp (u : Point p) : Point p :=
  WithLp.toLp 2 (fun j => if j = i0 hd then -u (i1 hd) else u (i0 hd))

lemma perp_i0 (u : Point p) : perp hd u (i0 hd) = -u (i1 hd) := by
  simp [perp]

lemma perp_i1 (u : Point p) : perp hd u (i1 hd) = u (i0 hd) := by
  simp [perp, (i0_ne_i1 hd).symm]

lemma inner_split {u : Point p} (hu : ‖u‖ = 1) (x y : Point p) :
    ⟪x, y⟫ = ⟪x, u⟫ * ⟪y, u⟫ + ⟪x, perp hd u⟫ * ⟪y, perp hd u⟫ := by
  have h1 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  rw [inner_two hd u u] at h1
  simp only [inner_two hd, perp_i0, perp_i1]
  linear_combination (x (i0 hd) * y (i0 hd) + x (i1 hd) * y (i1 hd)) * (-h1)

lemma norm_sq_split {u : Point p} (hu : ‖u‖ = 1) (x : Point p) :
    ‖x‖ ^ 2 = ⟪x, u⟫ ^ 2 + ⟪x, perp hd u⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_split hd hu]; ring

lemma norm_perp {u : Point p} (hu : ‖u‖ = 1) : ‖perp hd u‖ = 1 := by
  have h1 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  rw [inner_two hd u u] at h1
  have : ‖perp hd u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_two hd, perp_i0, perp_i1]; linarith
  have h0 := norm_nonneg (perp hd u)
  nlinarith [sq_nonneg (‖perp hd u‖ - 1)]

end Geometry

section Real

lemma cap_step {q x m dm G η R γ ℓ K A : ℝ} (hη : 0 < η) (hR : 0 < R) (hγ : 0 < γ)
    (hℓ : 0 ≤ ℓ) (hG0 : 0 ≤ G) (hG1 : G ≤ 1) (hm : 0 ≤ m)
    (hqx : q * x ≤ η * G * (ℓ - γ * m)) (hx : |x| ≤ η * R * G)
    (hdm : η * γ * G ≤ dm) (hdm2 : dm ≤ η * R * G)
    (hK : K = (2 * ℓ + ℓ ^ 2 / (η * R ^ 2)) / γ) (hA : A = ℓ / γ + η * R) :
    max ((q + x) ^ 2) (4 * η ^ 2 * R ^ 2) - K * min (m + dm) A ≤
      max (q ^ 2) (4 * η ^ 2 * R ^ 2) - K * min m A := by
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hdm0 : 0 ≤ dm := le_trans (by positivity) hdm
  have hx2 : x ^ 2 ≤ η ^ 2 * R ^ 2 := by
    have h1 : |x| ≤ η * R := hx.trans (by nlinarith [mul_pos hη hR])
    have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [h2]; nlinarith [abs_nonneg x]
  rcases le_or_gt (q * x) 0 with hneg | hpos
  · have hmin : min m A ≤ min (m + dm) A := min_le_min_right _ (by linarith)
    have hsq : (q + x) ^ 2 ≤ max (q ^ 2) (4 * η ^ 2 * R ^ 2) := by
      rcases le_total (q ^ 2) (x ^ 2) with h | h
      · have : (q + x) ^ 2 ≤ x ^ 2 := by nlinarith
        exact this.trans (hx2.trans (by nlinarith [sq_nonneg (η * R)])) |>.trans (le_max_right _ _)
      · have : (q + x) ^ 2 ≤ q ^ 2 := by nlinarith
        exact this.trans (le_max_left _ _)
    have : max ((q + x) ^ 2) (4 * η ^ 2 * R ^ 2) ≤ max (q ^ 2) (4 * η ^ 2 * R ^ 2) :=
      max_le hsq (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left hmin hK0]
  · have hGpos : 0 < G := by
      rcases hG0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hqx; simp at hqx; linarith
    have hlm : 0 < ℓ - γ * m := by
      by_contra hc
      push Not at hc
      have : η * G * (ℓ - γ * m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
      linarith
    have hmA : m + dm ≤ A := by
      rw [hA]
      have : m < ℓ / γ := by rw [lt_div_iff₀ hγ]; linarith
      nlinarith
    have hmA' : m ≤ A := by linarith
    rw [min_eq_left hmA, min_eq_left hmA']
    have hGd : G ≤ dm / (η * γ) := by rw [le_div_iff₀ (by positivity)]; linarith
    rcases lt_or_ge (q ^ 2) (η ^ 2 * R ^ 2) with hq | hq
    · have hq' : |q| ≤ η * R := by
        by_contra hc
        push Not at hc
        have : (η * R) ^ 2 < |q| ^ 2 := pow_lt_pow_left₀ hc (by positivity) two_ne_zero
        rw [sq_abs] at this
        nlinarith
      have hxx : |x| ≤ η * R := hx.trans (by nlinarith [mul_pos hη hR])
      have h3 : (q + x) ^ 2 ≤ 4 * η ^ 2 * R ^ 2 := by
        have h1 : |q + x| ≤ 2 * (η * R) := (abs_add_le q x).trans (by linarith)
        have h2 : |q + x| ^ 2 ≤ (2 * (η * R)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        linarith
      have h4 : max ((q + x) ^ 2) (4 * η ^ 2 * R ^ 2) ≤ max (q ^ 2) (4 * η ^ 2 * R ^ 2) :=
        max_le (h3.trans (le_max_right _ _)) (le_max_right _ _)
      have h5 : 0 ≤ K * dm := mul_nonneg hK0 hdm0
      linarith
    · have hqxle : q * x ≤ η * G * ℓ := by
        have : 0 ≤ η * G * (γ * m) := mul_nonneg (mul_nonneg hη.le hG0) (mul_nonneg hγ.le hm)
        nlinarith
      have h1 : (q * x) ^ 2 ≤ (η * G * ℓ) ^ 2 := pow_le_pow_left₀ hpos.le hqxle 2
      have h2 : η ^ 2 * (x ^ 2 * R ^ 2) ≤ η ^ 2 * (G ^ 2 * ℓ ^ 2) := by
        calc η ^ 2 * (x ^ 2 * R ^ 2) = x ^ 2 * (η ^ 2 * R ^ 2) := by ring
          _ ≤ x ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_left hq (sq_nonneg x)
          _ = (q * x) ^ 2 := by ring
          _ ≤ (η * G * ℓ) ^ 2 := h1
          _ = η ^ 2 * (G ^ 2 * ℓ ^ 2) := by ring
      have h3 : x ^ 2 * R ^ 2 ≤ G ^ 2 * ℓ ^ 2 := le_of_mul_le_mul_left h2 (by positivity)
      have h4 : G ^ 2 * ℓ ^ 2 ≤ G * ℓ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg ℓ)
      have hxsq : x ^ 2 ≤ G * (ℓ ^ 2 / R ^ 2) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
      have e1 : (2 * ℓ + ℓ ^ 2 / (η * R ^ 2)) / γ * (η * γ * G) =
          G * (2 * η * ℓ + ℓ ^ 2 / R ^ 2) := by
        field_simp
      have e2 : K * (η * γ * G) ≤ K * dm := mul_le_mul_of_nonneg_left hdm hK0
      rw [← hK] at e1
      have hinc : (q + x) ^ 2 ≤ q ^ 2 + K * dm := by
        have : (q + x) ^ 2 = q ^ 2 + 2 * (q * x) + x ^ 2 := by ring
        nlinarith
      have h5 := le_max_left (q ^ 2) (4 * η ^ 2 * R ^ 2)
      have h6 := le_max_right (q ^ 2) (4 * η ^ 2 * R ^ 2)
      have h7 : 0 ≤ K * dm := mul_nonneg hK0 hdm0
      have : max ((q + x) ^ 2) (4 * η ^ 2 * R ^ 2) ≤ max (q ^ 2) (4 * η ^ 2 * R ^ 2) + K * dm :=
        max_le (by linarith) (by linarith)
      linarith

lemma sigmoid_shift {x δ : ℝ} (hδ : 0 ≤ δ) :
    Real.sigmoid (-(x - δ)) ≤ Real.exp δ * Real.sigmoid (-x) := by
  rw [Real.sigmoid_def, Real.sigmoid_def, neg_neg, neg_neg]
  have key : 1 + Real.exp x ≤ Real.exp δ * (1 + Real.exp (x - δ)) := by
    have h1 : Real.exp δ * Real.exp (x - δ) = Real.exp x := by rw [← Real.exp_add]; ring_nf
    have h2 : 1 ≤ Real.exp δ := Real.one_le_exp hδ
    nlinarith
  have hne : Real.exp δ ≠ 0 := (Real.exp_pos δ).ne'
  calc (1 + Real.exp (x - δ))⁻¹ = Real.exp δ * (Real.exp δ * (1 + Real.exp (x - δ)))⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    _ ≤ Real.exp δ * (1 + Real.exp x)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) key) (Real.exp_pos δ).le

lemma one_sub_exp_ge {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h := Real.add_one_le_exp x
  have hpos : 0 < 1 + x := by linarith
  have : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos (by linarith)
  have e : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp; ring
  linarith

end Real

section Dynamics

noncomputable def W (z : Data p) (t : ℕ) : Point p := (step z)^[t] 0

noncomputable def curv (z : Data p) (w : Point p) : ℝ :=
  (p.n : ℝ)⁻¹ * ∑ i, weight z w i * ‖z i‖ ^ 2

lemma W_succ {z : Data p} {t : ℕ} (h : ¬ Separates z (W z t)) :
    W z (t + 1) = W z t + p.η • push z (W z t) := by
  rw [W, Function.iterate_succ_apply']; exact step_not_eq h

lemma W_zero (z : Data p) : W z 0 = 0 := rfl

lemma curv_nonneg (z : Data p) (w : Point p) : 0 ≤ curv z w :=
  mul_nonneg (inv_nonneg.2 n_pos.le)
    (Finset.sum_nonneg fun i _ => mul_nonneg (weight_nonneg z w i) (sq_nonneg _))

lemma curv_le {z : Data p} {R : ℝ} (hR : ∀ i, ‖z i‖ ≤ R) (w : Point p) :
    curv z w ≤ R ^ 2 * mass z w := by
  unfold curv mass
  have h : ∑ i, weight z w i * ‖z i‖ ^ 2 ≤ R ^ 2 * ∑ i, weight z w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm (R ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR i) 2)
      (weight_nonneg z w i)
  calc (p.n : ℝ)⁻¹ * ∑ i, weight z w i * ‖z i‖ ^ 2 ≤ (p.n : ℝ)⁻¹ * (R ^ 2 * ∑ i, weight z w i) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 n_pos.le)
    _ = R ^ 2 * ((p.n : ℝ)⁻¹ * ∑ i, weight z w i) := by ring

lemma norm_push_sq_le (z : Data p) (w : Point p) :
    ‖push z w‖ ^ 2 ≤ mass z w * curv z w := by
  have hn := (n_pos (p := p))
  have h1 : ‖push z w‖ ≤ (p.n : ℝ)⁻¹ * ∑ i, weight z w i * ‖z i‖ := by
    unfold push
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (inv_nonneg.2 hn.le)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg z w i)]
  have h2 : (∑ i, weight z w i * ‖z i‖) ^ 2 ≤
      (∑ i, weight z w i) * ∑ i, weight z w i * ‖z i‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (weight z w i))
      (fun i => Real.sqrt (weight z w i) * ‖z i‖)
    have e1 : ∀ i, Real.sqrt (weight z w i) * (Real.sqrt (weight z w i) * ‖z i‖) =
        weight z w i * ‖z i‖ := fun i => by
      rw [← mul_assoc, Real.mul_self_sqrt (weight_nonneg z w i)]
    have e2 : ∀ i, Real.sqrt (weight z w i) ^ 2 = weight z w i := fun i =>
      Real.sq_sqrt (weight_nonneg z w i)
    have e3 : ∀ i, (Real.sqrt (weight z w i) * ‖z i‖) ^ 2 = weight z w i * ‖z i‖ ^ 2 := fun i => by
      rw [mul_pow, e2]
    simp only [e1, e2, e3] at this
    exact this
  have h0 : 0 ≤ (p.n : ℝ)⁻¹ * ∑ i, weight z w i * ‖z i‖ :=
    mul_nonneg (inv_nonneg.2 hn.le)
      (Finset.sum_nonneg fun i _ => mul_nonneg (weight_nonneg z w i) (norm_nonneg _))
  calc ‖push z w‖ ^ 2 ≤ ((p.n : ℝ)⁻¹ * ∑ i, weight z w i * ‖z i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (p.n : ℝ)⁻¹ ^ 2 * (∑ i, weight z w i * ‖z i‖) ^ 2 := by ring
    _ ≤ (p.n : ℝ)⁻¹ ^ 2 * ((∑ i, weight z w i) * ∑ i, weight z w i * ‖z i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = mass z w * curv z w := by unfold mass curv; ring

variable {z : Data p} {u e : Point p} {γ R : ℝ}

structure Frame (z : Data p) (u e : Point p) (γ R : ℝ) : Prop where
  γpos : 0 < γ
  Rpos : 0 < R
  ηpos : 0 < p.η
  hu : ∀ i, γ ≤ ⟪u, z i⟫
  hR : ∀ i, ‖z i‖ ≤ R
  u1 : ‖u‖ = 1
  e1 : ‖e‖ = 1
  split : ∀ x y : Point p, ⟪x, y⟫ = ⟪x, u⟫ * ⟪y, u⟫ + ⟪x, e⟫ * ⟪y, e⟫

lemma Frame.inner_e_le (F : Frame z u e γ R) (x : Point p) : |⟪x, e⟫| ≤ ‖x‖ := by
  have := abs_real_inner_le_norm x e
  rwa [F.e1, mul_one] at this

lemma Frame.inner_u_le (F : Frame z u e γ R) (x : Point p) : |⟪x, u⟫| ≤ ‖x‖ := by
  have := abs_real_inner_le_norm x u
  rwa [F.u1, mul_one] at this

lemma Frame.e_le_R (F : Frame z u e γ R) (i : Fin p.n) : |⟪z i, e⟫| ≤ R :=
  (F.inner_e_le _).trans (F.hR i)

lemma Frame.norm_sq (F : Frame z u e γ R) (x : Point p) :
    ‖x‖ ^ 2 = ⟪x, u⟫ ^ 2 + ⟪x, e⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, F.split]; ring

lemma Frame.u_z (F : Frame z u e γ R) (i : Fin p.n) : γ ≤ ⟪z i, u⟫ := by
  rw [real_inner_comm]; exact F.hu i

lemma Frame.prefix (F : Frame z u e γ R) {N : ℕ} (hN : ∀ t < N, ¬ Separates z (W z t)) :
    ‖W z N - anchor p γ R • u‖ ^ 2 ≤ anchor p γ R ^ 2 ∧
      N * (p.η * γ / (2 * p.n)) ≤ ⟪W z N, u⟫ :=
  trajectory F.γpos F.ηpos F.hu F.hR F.u1 N hN

lemma Frame.m_le (F : Frame z u e γ R) {N : ℕ} (hN : ∀ t < N, ¬ Separates z (W z t)) :
    ⟪W z N, u⟫ ≤ 2 * anchor p γ R := by
  obtain ⟨h1, -⟩ := F.prefix hN
  set L := anchor p γ R
  have e : ⟪W z N, u⟫ = ⟪W z N - L • u, u⟫ + L := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, F.u1]; ring
  have c1 := real_inner_le_norm (W z N - L • u) u
  rw [F.u1, mul_one] at c1
  have hL0 : 0 ≤ L := by
    unfold L anchor
    have := logTerm_ge_one p
    have := F.ηpos; have := F.γpos
    positivity
  have c2 : ‖W z N - L • u‖ ≤ L := by nlinarith [norm_nonneg (W z N - L • u)]
  linarith

lemma Frame.m_nonneg (F : Frame z u e γ R) {N : ℕ} (hN : ∀ t < N, ¬ Separates z (W z t)) :
    0 ≤ ⟪W z N, u⟫ := by
  obtain ⟨-, h2⟩ := F.prefix hN
  have : 0 ≤ (N : ℝ) * (p.η * γ / (2 * p.n)) := by
    have := F.ηpos; have := F.γpos; have := (n_pos (p := p)); positivity
  linarith

lemma Frame.push_u (F : Frame z u e γ R) (w : Point p) :
    γ * mass z w ≤ ⟪push z w, u⟫ := by
  rw [real_inner_comm]; exact inner_push_u F.hu w

lemma Frame.push_u_le (F : Frame z u e γ R) (w : Point p) :
    ⟪push z w, u⟫ ≤ R * mass z w :=
  (le_abs_self _).trans ((F.inner_u_le _).trans (norm_push_le F.hR w))

lemma Frame.push_e_le (F : Frame z u e γ R) (w : Point p) :
    |⟪push z w, e⟫| ≤ R * mass z w :=
  (F.inner_e_le _).trans (norm_push_le F.hR w)

lemma m_succ {t : ℕ} (h : ¬ Separates z (W z t)) :
    ⟪W z (t + 1), u⟫ = ⟪W z t, u⟫ + p.η * ⟪push z (W z t), u⟫ := by
  rw [W_succ h, inner_add_left, real_inner_smul_left]

lemma q_succ {t : ℕ} (h : ¬ Separates z (W z t)) :
    ⟪W z (t + 1), e⟫ = ⟪W z t, e⟫ + p.η * ⟪push z (W z t), e⟫ := by
  rw [W_succ h, inner_add_left, real_inner_smul_left]

lemma Frame.cap (F : Frame z u e γ R) :
    ∀ N : ℕ, (∀ t < N, ¬ Separates z (W z t)) →
      max (⟪W z N, e⟫ ^ 2) (4 * p.η ^ 2 * R ^ 2) -
          (2 * (2 * logTerm p) + (2 * logTerm p) ^ 2 / (p.η * R ^ 2)) / γ *
            min ⟪W z N, u⟫ ((2 * logTerm p) / γ + p.η * R) ≤ 4 * p.η ^ 2 * R ^ 2 := by
  intro N
  induction N with
  | zero =>
      intro _
      have h0 : max (⟪W z 0, e⟫ ^ 2) (4 * p.η ^ 2 * R ^ 2) = 4 * p.η ^ 2 * R ^ 2 := by
        rw [W_zero, inner_zero_left]; simp; positivity
      have h1 : min ⟪W z 0, u⟫ ((2 * logTerm p) / γ + p.η * R) = 0 := by
        rw [W_zero, inner_zero_left]
        have := logTerm_ge_one p; have := F.γpos; have := F.ηpos; have := F.Rpos
        exact min_eq_left (by positivity)
      rw [h0, h1]; simp
  | succ N ih =>
      intro hN
      have hprev := ih fun t ht => hN t (by omega)
      have hns := hN N (by omega)
      set w := W z N
      have hm0 := F.m_nonneg (N := N) fun t ht => hN t (by omega)
      have hG0 := mass_nonneg z w
      have hG1 := mass_le_one z w
      have hself := inner_push_self_le hns
      have hpu := F.push_u w
      have hpu2 := F.push_u_le w
      have hpe := F.push_e_le w
      have hsp := F.split (push z w) w
      have hqx : ⟪w, e⟫ * (p.η * ⟪push z w, e⟫) ≤
          p.η * mass z w * (2 * logTerm p - γ * ⟪w, u⟫) := by
        have : ⟪w, e⟫ * ⟪push z w, e⟫ = ⟪w, push z w⟫ - ⟪push z w, u⟫ * ⟪w, u⟫ := by
          rw [real_inner_comm (push z w) w, hsp]; ring
        have h2 : γ * mass z w * ⟪w, u⟫ ≤ ⟪push z w, u⟫ * ⟪w, u⟫ :=
          mul_le_mul_of_nonneg_right hpu hm0
        have h3 : ⟪w, e⟫ * (p.η * ⟪push z w, e⟫) = p.η * (⟪w, e⟫ * ⟪push z w, e⟫) := by ring
        rw [h3, this]
        have := F.ηpos
        nlinarith
      have hx : |p.η * ⟪push z w, e⟫| ≤ p.η * R * mass z w := by
        rw [abs_mul, abs_of_pos F.ηpos, mul_assoc]
        exact mul_le_mul_of_nonneg_left hpe F.ηpos.le
      have step := cap_step (q := ⟪w, e⟫) (x := p.η * ⟪push z w, e⟫) (m := ⟪w, u⟫)
        (dm := p.η * ⟪push z w, u⟫) (G := mass z w) (ℓ := 2 * logTerm p) F.ηpos F.Rpos F.γpos
        (by have := logTerm_ge_one p; linarith) hG0 hG1 hm0 hqx hx
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpu F.ηpos.le)
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpu2 F.ηpos.le) rfl rfl
      rw [q_succ hns, m_succ hns]
      linarith

lemma weight_le_exp (z : Data p) (w : Point p) (i : Fin p.n) :
    weight z w i ≤ Real.exp (-⟪w, z i⟫) := sigmoid_neg_le_exp _

lemma Frame.score (F : Frame z u e γ R) (w : Point p) (i : Fin p.n) :
    ⟪w, z i⟫ = ⟪w, u⟫ * ⟪z i, u⟫ + ⟪w, e⟫ * ⟪z i, e⟫ := F.split _ _

lemma Frame.score_ge_of_nonneg (F : Frame z u e γ R) {w : Point p} {i : Fin p.n}
    (hm : 0 ≤ ⟪w, u⟫) (hq : 0 < ⟪w, e⟫) (hv : 0 ≤ ⟪z i, e⟫) : γ * ⟪w, u⟫ ≤ ⟪w, z i⟫ := by
  rw [F.score]
  have h1 : γ * ⟪w, u⟫ ≤ ⟪w, u⟫ * ⟪z i, u⟫ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (F.u_z i) hm
  have h2 : 0 ≤ ⟪w, e⟫ * ⟪z i, e⟫ := mul_nonneg hq.le hv
  linarith

lemma Frame.gamma_le_R (F : Frame z u e γ R) : γ ≤ R :=
  (F.u_z ⟨0, p.n.pos⟩).trans (((le_abs_self _).trans (F.inner_u_le _)).trans (F.hR _))

lemma Frame.tail (F : Frame z u e γ R) {w : Point p} {i : Fin p.n}
    (hm : 0 ≤ ⟪w, u⟫) (hq : 0 < ⟪w, e⟫) (hv : ⟪z i, e⟫ < 0) :
    ⟪w + p.η • push z w, z i⟫ ≥
      ⟪w, z i⟫ - p.η * R ^ 2 * Real.exp (-(γ * ⟪w, u⟫)) := by
  rw [inner_add_left, real_inner_smul_left, real_inner_comm (z i) (push z w), inner_push]
  have hb := Real.exp_pos (-(γ * ⟪w, u⟫))
  have hterm : ∀ j, -(R ^ 2 * Real.exp (-(γ * ⟪w, u⟫))) ≤ weight z w j * ⟪z i, z j⟫ := by
    intro j
    have hzz : ⟪z i, z j⟫ = ⟪z i, u⟫ * ⟪z j, u⟫ + ⟪z i, e⟫ * ⟪z j, e⟫ := F.split _ _
    have ha : 0 ≤ ⟪z i, u⟫ * ⟪z j, u⟫ :=
      mul_nonneg (F.γpos.le.trans (F.u_z i)) (F.γpos.le.trans (F.u_z j))
    have hw0 := weight_nonneg z w j
    rcases le_or_gt ⟪z j, e⟫ 0 with hvj | hvj
    · have : 0 ≤ ⟪z i, z j⟫ := by rw [hzz]; nlinarith
      have : 0 ≤ weight z w j * ⟪z i, z j⟫ := mul_nonneg hw0 this
      have : 0 ≤ R ^ 2 * Real.exp (-(γ * ⟪w, u⟫)) := by positivity
      linarith
    · have hwj : weight z w j ≤ Real.exp (-(γ * ⟪w, u⟫)) :=
        (weight_le_exp z w j).trans (Real.exp_le_exp.2 (neg_le_neg
          (F.score_ge_of_nonneg hm hq hvj.le)))
      have hvi := F.e_le_R i
      have hvj' := F.e_le_R j
      have hprod : -(R ^ 2) ≤ ⟪z i, e⟫ * ⟪z j, e⟫ := by
        have : |⟪z i, e⟫ * ⟪z j, e⟫| ≤ R * R := by
          rw [abs_mul]; exact mul_le_mul hvi hvj' (abs_nonneg _) F.Rpos.le
        have := neg_abs_le (⟪z i, e⟫ * ⟪z j, e⟫)
        nlinarith
      have hz : -(R ^ 2) ≤ ⟪z i, z j⟫ := by rw [hzz]; linarith
      have h1 : weight z w j * (-(R ^ 2)) ≤ weight z w j * ⟪z i, z j⟫ :=
        mul_le_mul_of_nonneg_left hz hw0
      have h2 : Real.exp (-(γ * ⟪w, u⟫)) * (-(R ^ 2)) ≤ weight z w j * (-(R ^ 2)) :=
        mul_le_mul_of_nonpos_right hwj (by nlinarith [sq_nonneg R])
      linarith
  have hsum : -(R ^ 2 * Real.exp (-(γ * ⟪w, u⟫))) ≤
      (p.n : ℝ)⁻¹ * ∑ j, weight z w j * ⟪z i, z j⟫ := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have hn := (n_pos (p := p))
    rw [le_inv_mul_iff₀ hn]
    linarith
  have := mul_le_mul_of_nonneg_left hsum F.ηpos.le
  nlinarith

lemma Frame.curv_bound (F : Frame z u e γ R) {w w₀ : Point p} {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : 0 ≤ ⟪w, u⟫) (hq : 0 < ⟪w, e⟫)
    (hs : ∀ i, ⟪z i, e⟫ < 0 → ⟪w₀, z i⟫ - δ ≤ ⟪w, z i⟫) :
    curv z w ≤ Real.exp δ * curv z w₀ + R ^ 2 * Real.exp (-(γ * ⟪w, u⟫)) := by
  have hterm : ∀ i, weight z w i * ‖z i‖ ^ 2 ≤
      Real.exp δ * (weight z w₀ i * ‖z i‖ ^ 2) + R ^ 2 * Real.exp (-(γ * ⟪w, u⟫)) := by
    intro i
    have hz2 : ‖z i‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (F.hR i) 2
    have hA : 0 ≤ Real.exp δ * (weight z w₀ i * ‖z i‖ ^ 2) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (weight_nonneg _ _ _) (sq_nonneg _))
    have hB : 0 ≤ R ^ 2 * Real.exp (-(γ * ⟪w, u⟫)) := by positivity
    rcases lt_or_ge ⟪z i, e⟫ 0 with hv | hv
    · have h1 : weight z w i ≤ Real.exp δ * weight z w₀ i := by
        unfold weight
        calc Real.sigmoid (-⟪w, z i⟫) ≤ Real.sigmoid (-(⟪w₀, z i⟫ - δ)) :=
              Real.sigmoid_le (neg_le_neg (hs i hv))
          _ ≤ _ := sigmoid_shift hδ
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖z i‖)
      nlinarith
    · have h1 : weight z w i ≤ Real.exp (-(γ * ⟪w, u⟫)) :=
        (weight_le_exp z w i).trans (Real.exp_le_exp.2 (neg_le_neg (F.score_ge_of_nonneg hm hq hv)))
      have := mul_le_mul h1 hz2 (sq_nonneg _) (Real.exp_pos _).le
      nlinarith
  unfold curv
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hn := (n_pos (p := p))
  have e1 : (p.n : ℝ)⁻¹ * (Real.exp δ * ∑ i, weight z w₀ i * ‖z i‖ ^ 2 +
      (p.n : ℝ) * (R ^ 2 * Real.exp (-(γ * ⟪w, u⟫)))) =
      Real.exp δ * ((p.n : ℝ)⁻¹ * ∑ i, weight z w₀ i * ‖z i‖ ^ 2) +
        R ^ 2 * Real.exp (-(γ * ⟪w, u⟫)) := by field_simp
  rw [← e1]
  exact mul_le_mul_of_nonneg_left this (inv_nonneg.2 hn.le)

lemma Frame.q_lower (F : Frame z u e γ R) {w : Point p} (hns : ¬ Separates z w)
    (hm : 0 ≤ ⟪w, u⟫) : γ * ⟪w, u⟫ ≤ R * |⟪w, e⟫| := by
  unfold Separates at hns
  push Not at hns
  obtain ⟨i, hi⟩ := hns
  rw [F.score] at hi
  have h1 : γ * ⟪w, u⟫ ≤ ⟪w, u⟫ * ⟪z i, u⟫ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (F.u_z i) hm
  have h2 : -(⟪w, e⟫ * ⟪z i, e⟫) ≤ |⟪w, e⟫| * R := by
    have := neg_abs_le (⟪w, e⟫ * ⟪z i, e⟫)
    rw [abs_mul] at this
    have := mul_le_mul_of_nonneg_left (F.e_le_R i) (abs_nonneg ⟪w, e⟫)
    linarith
  linarith

lemma Frame.no_cross (F : Frame z u e γ R) {w : Point p} (hns : ¬ Separates z w)
    (hm : 0 ≤ ⟪w, u⟫) (hq : 0 < ⟪w, e⟫) (hb : 0 < γ * ⟪w, u⟫)
    (hH : p.η * curv z w ≤ 3 / 10 * (γ * ⟪w, u⟫))
    (hexp : p.η * R ^ 2 * Real.exp (-(γ * ⟪w, u⟫) / 2) < 4 / 10 * (γ * ⟪w, u⟫)) :
    0 < ⟪w + p.η • push z w, e⟫ := by
  set b := γ * ⟪w, u⟫ with hbdef
  set q := ⟪w, e⟫ with hqdef
  rw [inner_add_left, real_inner_smul_left, real_inner_comm e (push z w), inner_push]
  have hterm : ∀ i, -(2 * q / b * (weight z w i * ‖z i‖ ^ 2) + R * Real.exp (-b / 2)) ≤
      weight z w i * ⟪e, z i⟫ := by
    intro i
    rw [real_inner_comm]
    have hw0 := weight_nonneg z w i
    have hA : 0 ≤ 2 * q / b * (weight z w i * ‖z i‖ ^ 2) := by
      have : 0 ≤ 2 * q / b := by positivity
      exact mul_nonneg this (mul_nonneg hw0 (sq_nonneg _))
    have hB : 0 ≤ R * Real.exp (-b / 2) := mul_nonneg F.Rpos.le (Real.exp_pos _).le
    set v := ⟪z i, e⟫ with hv
    rcases le_or_gt 0 v with hv0 | hv0
    · have := mul_nonneg hw0 hv0; linarith
    · rcases le_or_gt (b / 2) (-v * q) with hbig | hsmall
      · have hvv : -v ≤ 2 * q / b * v ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hb]
          nlinarith
        have hv2 : v ^ 2 ≤ ‖z i‖ ^ 2 := by
          have := F.norm_sq (z i); nlinarith [sq_nonneg ⟪z i, u⟫]
        have h1 : 2 * q / b * v ^ 2 ≤ 2 * q / b * ‖z i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hv2 (by positivity)
        have h2 : weight z w i * (-v) ≤ weight z w i * (2 * q / b * ‖z i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hvv.trans h1) hw0
        nlinarith
      · have hsc : b / 2 ≤ ⟪w, z i⟫ := by
          rw [F.score]
          have h1 : γ * ⟪w, u⟫ ≤ ⟪w, u⟫ * ⟪z i, u⟫ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (F.u_z i) hm
          rw [← hqdef, ← hv]
          nlinarith
        have hwi : weight z w i ≤ Real.exp (-b / 2) :=
          (weight_le_exp z w i).trans (Real.exp_le_exp.2 (by linarith))
        have hvR : -v ≤ R := by have := F.e_le_R i; rw [← hv] at this; linarith [neg_abs_le v, abs_neg v]
        have : weight z w i * (-v) ≤ Real.exp (-b / 2) * R :=
          mul_le_mul hwi hvR (by linarith) (Real.exp_pos _).le
        nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn := (n_pos (p := p))
  have hcurv : (p.n : ℝ)⁻¹ * ∑ i, weight z w i * ‖z i‖ ^ 2 = curv z w := rfl
  have hlow : -(2 * q / b * curv z w + R * Real.exp (-b / 2)) ≤
      (p.n : ℝ)⁻¹ * ∑ i, weight z w i * ⟪e, z i⟫ := by
    rw [← hcurv]
    have e1 : -(2 * q / b * ((p.n : ℝ)⁻¹ * ∑ i, weight z w i * ‖z i‖ ^ 2) +
        R * Real.exp (-b / 2)) = (p.n : ℝ)⁻¹ * -(2 * q / b * ∑ i, weight z w i * ‖z i‖ ^ 2 +
          (p.n : ℝ) * (R * Real.exp (-b / 2))) := by field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn.le)
  have hqR : b ≤ R * q := by
    have := F.q_lower hns hm; rwa [abs_of_pos hq] at this
  have hη := F.ηpos
  have h1 : p.η * (2 * q / b * curv z w) ≤ 6 / 10 * q := by
    have : p.η * (2 * q / b * curv z w) = 2 * q / b * (p.η * curv z w) := by ring
    rw [this]
    calc 2 * q / b * (p.η * curv z w) ≤ 2 * q / b * (3 / 10 * b) :=
          mul_le_mul_of_nonneg_left hH (by positivity)
      _ = 6 / 10 * q := by field_simp; ring
  have h2 : p.η * (R * Real.exp (-b / 2)) * R < 4 / 10 * b := by
    have : p.η * (R * Real.exp (-b / 2)) * R = p.η * R ^ 2 * Real.exp (-b / 2) := by ring
    rw [this]; exact hexp
  have h3 : p.η * (R * Real.exp (-b / 2)) < 4 / 10 * q := by
    have hR := F.Rpos
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_right hc hR.le
    nlinarith
  have := mul_le_mul_of_nonneg_left hlow hη.le
  nlinarith

noncomputable def lvl (p : Params) (γ R : ℝ) : ℝ :=
  2 * (2 * logTerm p) + 2 * Real.log (p.η * R ^ 2 + 2 * p.n * (R ^ 2 / γ ^ 2)) + 40

noncomputable def phi (p : Params) (γ R b : ℝ) : ℝ :=
  (p.η * R ^ 2 + 2 * p.n * (R ^ 2 / γ ^ 2)) * Real.exp (-b)

lemma Frame.X_ge_one (F : Frame z u e γ R) : 1 ≤ p.η * R ^ 2 + 2 * p.n * (R ^ 2 / γ ^ 2) := by
  have hC : 1 ≤ R ^ 2 / γ ^ 2 := by
    rw [le_div_iff₀ (by have := F.γpos; positivity), one_mul]
    exact pow_le_pow_left₀ F.γpos.le F.gamma_le_R 2
  have hn : (1 : ℝ) ≤ p.n := by exact_mod_cast p.n.pos
  have := F.ηpos; have := F.Rpos
  nlinarith [mul_pos F.ηpos (pow_pos F.Rpos 2)]

lemma exp_neg_le_inv (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])

lemma Frame.phi_small (F : Frame z u e γ R) {b : ℝ} (hb : lvl p γ R ≤ b) :
    phi p γ R b ≤ 1 / 41 := by
  set X := p.η * R ^ 2 + 2 * p.n * (R ^ 2 / γ ^ 2) with hX
  have hX1 : 1 ≤ X := F.X_ge_one
  have hX0 : 0 < X := by linarith
  have hl := logTerm_ge_one p
  have hX2 : Real.exp (2 * Real.log X) = X ^ 2 := by
    rw [show 2 * Real.log X = Real.log X + Real.log X by ring, Real.exp_add, Real.exp_log hX0]; ring
  have h1 : Real.exp (-b) * X ^ 2 ≤ Real.exp (-(2 * (2 * logTerm p) + 40)) := by
    rw [← hX2, ← Real.exp_add]
    apply Real.exp_le_exp.2
    unfold lvl at hb; rw [← hX] at hb; linarith
  have h2 : Real.exp (-(2 * (2 * logTerm p) + 40)) ≤ 1 / 41 :=
    (exp_neg_le_inv _ (by positivity)).trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith))
  unfold phi; rw [← hX]
  have hXX : X ≤ X ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left hXX (Real.exp_pos (-b)).le
  nlinarith

lemma Frame.half_small (F : Frame z u e γ R) {b : ℝ} (hb : lvl p γ R ≤ b) :
    p.η * R ^ 2 * Real.exp (-b / 2) ≤ 1 / 21 := by
  set X := p.η * R ^ 2 + 2 * p.n * (R ^ 2 / γ ^ 2) with hX
  have hX1 : 1 ≤ X := F.X_ge_one
  have hX0 : 0 < X := by linarith
  have hl := logTerm_ge_one p
  have h1 : Real.exp (-b / 2) * X ≤ Real.exp (-(2 * logTerm p + 20)) := by
    rw [← Real.exp_log hX0, ← Real.exp_add]
    apply Real.exp_le_exp.2
    unfold lvl at hb; rw [← hX] at hb; linarith
  have h2 : Real.exp (-(2 * logTerm p + 20)) ≤ 1 / 21 :=
    (exp_neg_le_inv _ (by positivity)).trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hs : p.η * R ^ 2 ≤ X := by
    rw [hX]; have := F.Rpos; have := F.γpos; have := (n_pos (p := p)); nlinarith [
      show 0 ≤ 2 * (p.n : ℝ) * (R ^ 2 / γ ^ 2) by positivity]
  have := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-b / 2)).le
  nlinarith

lemma Frame.phi_drop (F : Frame z u e γ R) {b b' : ℝ}
    (hbb : b + p.η * γ ^ 2 / (2 * p.n) ≤ b') :
    p.η * R ^ 2 * Real.exp (-b) ≤ phi p γ R b - phi p γ R b' := by
  set x := p.η * γ ^ 2 / (2 * p.n) with hx
  have hγ := F.γpos; have hR := F.Rpos; have hη := F.ηpos; have hn := (n_pos (p := p))
  have hx0 : 0 ≤ x := by positivity
  have h1 : Real.exp (-b') ≤ Real.exp (-b) * Real.exp (-x) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h2 := one_sub_exp_ge hx0
  have hXx : (p.η * R ^ 2 + 2 * p.n * (R ^ 2 / γ ^ 2)) * (x / (1 + x)) = p.η * R ^ 2 := by
    rw [hx]; field_simp; ring
  unfold phi
  have hX0 : 0 ≤ p.η * R ^ 2 + 2 * p.n * (R ^ 2 / γ ^ 2) := by positivity
  have hE := Real.exp_pos (-b)
  calc p.η * R ^ 2 * Real.exp (-b) =
        (p.η * R ^ 2 + 2 * p.n * (R ^ 2 / γ ^ 2)) * Real.exp (-b) * (x / (1 + x)) := by
          rw [show (p.η * R ^ 2 + 2 * p.n * (R ^ 2 / γ ^ 2)) * Real.exp (-b) * (x / (1 + x)) =
            ((p.η * R ^ 2 + 2 * p.n * (R ^ 2 / γ ^ 2)) * (x / (1 + x))) * Real.exp (-b) by ring, hXx]
    _ ≤ (p.η * R ^ 2 + 2 * p.n * (R ^ 2 / γ ^ 2)) * Real.exp (-b) * (1 - Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 hX0]

lemma exp_le_of_small {δ : ℝ} (h1 : δ ≤ 1 / 41) : Real.exp δ ≤ 41 / 40 := by
  have := Real.add_one_le_exp (-δ)
  have hpos : 0 < Real.exp (-δ) := Real.exp_pos _
  have e : Real.exp δ = 1 / Real.exp (-δ) := by rw [Real.exp_neg]; field_simp
  rw [e, div_le_iff₀ hpos]
  nlinarith

lemma Frame.b_step (F : Frame z u e γ R) {t : ℕ} (h : ¬ Separates z (W z t)) :
    γ * ⟪W z t, u⟫ + p.η * γ ^ 2 / (2 * p.n) ≤ γ * ⟪W z (t + 1), u⟫ ∧
      ⟪W z t, u⟫ + p.η * γ * mass z (W z t) ≤ ⟪W z (t + 1), u⟫ := by
  rw [m_succ h]
  have hpu := F.push_u (W z t)
  have hG := mass_ge h
  have hγ := F.γpos; have hη := F.ηpos; have hn := (n_pos (p := p))
  constructor
  · have : p.η * γ ^ 2 / (2 * p.n) ≤ γ * (p.η * ⟪push z (W z t), u⟫) := by
      have h1 : γ * (1 / (2 * p.n)) ≤ ⟪push z (W z t), u⟫ :=
        (mul_le_mul_of_nonneg_left hG hγ.le).trans hpu
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hγ hη).le
      calc p.η * γ ^ 2 / (2 * p.n) = γ * p.η * (γ * (1 / (2 * p.n))) := by field_simp
        _ ≤ γ * p.η * ⟪push z (W z t), u⟫ := h2
        _ = _ := by ring
    nlinarith
  · have := mul_le_mul_of_nonneg_left hpu hη.le
    nlinarith

lemma Frame.lvl_ge (F : Frame z u e γ R) : 2 * (2 * logTerm p) + 40 ≤ lvl p γ R := by
  unfold lvl
  have := Real.log_nonneg F.X_ge_one
  linarith

lemma s_exp_le_phi (γ R b : ℝ) :
    p.η * R ^ 2 * Real.exp (-b) ≤ phi p γ R b := by
  unfold phi
  have : 0 ≤ 2 * (p.n : ℝ) * (R ^ 2 / γ ^ 2) := by
    have := (n_pos (p := p)); positivity
  nlinarith [Real.exp_pos (-b)]

lemma Frame.phi_nonneg (F : Frame z u e γ R) (b : ℝ) : 0 ≤ phi p γ R b :=
  le_trans (by have := F.ηpos; positivity) (s_exp_le_phi γ R b)

lemma Frame.phi_anti (F : Frame z u e γ R) {b b' : ℝ} (h : b ≤ b') :
    phi p γ R b' ≤ phi p γ R b := by
  unfold phi
  have : 0 ≤ p.η * R ^ 2 + 2 * p.n * (R ^ 2 / γ ^ 2) := by linarith [F.X_ge_one]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) this

lemma Frame.norm_step (F : Frame z u e γ R) {w : Point p} (hns : ¬ Separates z w) {bs : ℝ}
    (hl : 2 * (2 * logTerm p) ≤ bs) (hH : p.η * curv z w ≤ 26 / 100 * bs) :
    ‖w + p.η • push z w‖ ^ 2 ≤ ‖w‖ ^ 2 + 2 * bs * p.η * mass z w := by
  have hη := F.ηpos
  have hG0 := mass_nonneg z w
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hη, real_inner_smul_right]
  have hself := inner_push_self_le hns
  have hps := norm_push_sq_le z w
  have hηG : 0 ≤ p.η * mass z w := mul_nonneg hη.le hG0
  have e1 : (p.η * ‖push z w‖) ^ 2 ≤ p.η * mass z w * (p.η * curv z w) := by
    have := mul_le_mul_of_nonneg_left hps (sq_nonneg p.η)
    have h : (p.η * ‖push z w‖) ^ 2 = p.η ^ 2 * ‖push z w‖ ^ 2 := by ring
    have h' : p.η * mass z w * (p.η * curv z w) = p.η ^ 2 * (mass z w * curv z w) := by ring
    rw [h, h']; exact this
  have e2 : p.η * mass z w * (p.η * curv z w) ≤ p.η * mass z w * (26 / 100 * bs) :=
    mul_le_mul_of_nonneg_left hH hηG
  have e3a : p.η * ⟪w, push z w⟫ ≤ p.η * (2 * logTerm p * mass z w) :=
    mul_le_mul_of_nonneg_left hself hη.le
  have e3b : p.η * mass z w * (2 * (2 * logTerm p)) ≤ p.η * mass z w * bs :=
    mul_le_mul_of_nonneg_left hl hηG
  have e4 : 0 ≤ p.η * mass z w * bs := le_trans (by nlinarith [logTerm_ge_one p]) e3b
  linarith

def Inv (z : Data p) (u e : Point p) (γ R : ℝ) (ts k : ℕ) : Prop :=
  0 < ⟪W z (ts + k), e⟫ ∧
    (∀ i, ⟪z i, e⟫ < 0 → ⟪W z ts, z i⟫ - (phi p γ R (γ * ⟪W z ts, u⟫) -
      phi p γ R (γ * ⟪W z (ts + k), u⟫)) ≤ ⟪W z (ts + k), z i⟫) ∧
    ∃ X : ℝ, (k : ℝ) / (2 * p.n) ≤ X ∧ ⟪W z ts, u⟫ + p.η * γ * X ≤ ⟪W z (ts + k), u⟫ ∧
      ‖W z (ts + k)‖ ^ 2 ≤ ‖W z ts‖ ^ 2 + 2 * (γ * ⟪W z ts, u⟫) * p.η * X

lemma Frame.inv_succ (F : Frame z u e γ R) {ts N k : ℕ} (hN : ∀ t < N, ¬ Separates z (W z t))
    (hb : lvl p γ R ≤ γ * ⟪W z ts, u⟫)
    (hH : p.η * curv z (W z ts) < γ * ⟪W z ts, u⟫ / 4) (hk : ts + (k + 1) ≤ N)
    (hinv : Inv z u e γ R ts k) : Inv z u e γ R ts (k + 1) := by
  have hγ := F.γpos; have hη := F.ηpos; have hn := (n_pos (p := p))
  have hlv := F.lvl_ge
  obtain ⟨hqk, hsk, X, hX1, hX2, hX3⟩ := hinv
  set bs := γ * ⟪W z ts, u⟫ with hbs
  set t := ts + k with htdef
  have ht : t < N := by omega
  have hns := hN t ht
  have hm : 0 ≤ ⟪W z t, u⟫ := F.m_nonneg fun r hr => hN r (by omega)
  have hX0 : 0 ≤ X := le_trans (by positivity) hX1
  have hηγX : 0 ≤ p.η * γ * X := by positivity
  have hmt : ⟪W z ts, u⟫ ≤ ⟪W z t, u⟫ := by linarith
  have hbt : bs ≤ γ * ⟪W z t, u⟫ := mul_le_mul_of_nonneg_left hmt hγ.le
  have hbt' : lvl p γ R ≤ γ * ⟪W z t, u⟫ := hb.trans hbt
  set δ := phi p γ R bs - phi p γ R (γ * ⟪W z t, u⟫) with hδ
  have hδ0 : 0 ≤ δ := by have := F.phi_anti hbt; linarith
  have hδ1 : δ ≤ 1 / 41 := by
    have := F.phi_nonneg (γ * ⟪W z t, u⟫); have := F.phi_small hb; linarith
  have hexpδ := exp_le_of_small hδ1
  have hcurv := F.curv_bound hδ0 hm hqk hsk
  have hcs := curv_nonneg z (W z ts)
  have htail_t : p.η * R ^ 2 * Real.exp (-(γ * ⟪W z t, u⟫)) ≤ 1 / 41 :=
    (s_exp_le_phi γ R _).trans (F.phi_small hbt')
  have hHt : p.η * curv z (W z t) ≤ 26 / 100 * bs := by
    have h1 : p.η * curv z (W z t) ≤
        Real.exp δ * (p.η * curv z (W z ts)) + p.η * R ^ 2 * Real.exp (-(γ * ⟪W z t, u⟫)) := by
      have := mul_le_mul_of_nonneg_left hcurv hη.le
      have e : p.η * (Real.exp δ * curv z (W z ts) + R ^ 2 * Real.exp (-(γ * ⟪W z t, u⟫))) =
          Real.exp δ * (p.η * curv z (W z ts)) + p.η * R ^ 2 * Real.exp (-(γ * ⟪W z t, u⟫)) := by
        ring
      linarith
    have h2 : Real.exp δ * (p.η * curv z (W z ts)) ≤ 41 / 40 * (bs / 4) :=
      mul_le_mul hexpδ hH.le (mul_nonneg hη.le hcs) (by norm_num)
    have : 44 ≤ bs := by linarith [logTerm_ge_one p]
    linarith
  have hW : W z (t + 1) = W z t + p.η • push z (W z t) := W_succ hns
  have hcross : 0 < ⟪W z t + p.η • push z (W z t), e⟫ := by
    refine F.no_cross hns hm hqk (by linarith [logTerm_ge_one p]) (by linarith [logTerm_ge_one p]) ?_
    have h1 := F.half_small hbt'
    have h2 : (44 : ℝ) ≤ γ * ⟪W z t, u⟫ := by linarith [logTerm_ge_one p]
    linarith
  obtain ⟨hbstep, hmstep⟩ := F.b_step hns
  have hdrop := F.phi_drop hbstep
  rw [hW] at hdrop hmstep
  have hG := mass_ge hns
  have hsucc : ts + (k + 1) = t + 1 := by omega
  refine ⟨?_, ?_, X + mass z (W z t), ?_, ?_, ?_⟩
  · rw [hsucc, hW]; exact hcross
  · intro i hi
    have h1 := F.tail hm hqk hi
    have h2 := hsk i hi
    rw [hsucc, hW]
    linarith
  · have : ((k + 1 : ℕ) : ℝ) / (2 * p.n) = (k : ℝ) / (2 * p.n) + 1 / (2 * p.n) := by
      push_cast; field_simp
    rw [this]; linarith
  · rw [hsucc, hW]
    have : p.η * γ * (X + mass z (W z t)) = p.η * γ * X + p.η * γ * mass z (W z t) := by ring
    linarith
  · rw [hsucc, hW]
    have hn2 := F.norm_step hns (bs := bs) (by linarith) hHt
    have : 2 * bs * p.η * (X + mass z (W z t)) =
        2 * bs * p.η * X + 2 * bs * p.η * mass z (W z t) := by ring
    linarith

lemma Frame.after (F : Frame z u e γ R) {ts N : ℕ} (hN : ∀ t < N, ¬ Separates z (W z t))
    (hts : ts ≤ N) (hq : 0 < ⟪W z ts, e⟫) (hb : lvl p γ R ≤ γ * ⟪W z ts, u⟫)
    (hH : p.η * curv z (W z ts) < γ * ⟪W z ts, u⟫ / 4) :
    ((N : ℝ) - ts) * (p.η * γ) ≤ 2 * p.n * ⟪W z ts, e⟫ := by
  have hγ := F.γpos; have hη := F.ηpos; have hn := (n_pos (p := p))
  have hms : 0 ≤ ⟪W z ts, u⟫ := F.m_nonneg fun r hr => hN r (by omega)
  have inv : ∀ k : ℕ, ts + k ≤ N → Inv z u e γ R ts k := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨by simpa using hq, fun i _ => by simp, 0, by simp, by simp, by simp⟩
    | succ k ih => exact fun hk => F.inv_succ hN hb hH hk (ih (by omega))
  obtain ⟨-, -, X, hX1, hX2, hX3⟩ := inv (N - ts) (by omega)
  rw [show ts + (N - ts) = N by omega] at hX2 hX3
  have hX0 : 0 ≤ X := le_trans (by positivity) hX1
  have hηγX : 0 ≤ p.η * γ * X := by positivity
  have hNn := F.norm_sq (W z N)
  have hsn := F.norm_sq (W z ts)
  have hA : 0 ≤ ⟪W z ts, u⟫ + p.η * γ * X := by linarith
  have hsq : (⟪W z ts, u⟫ + p.η * γ * X) ^ 2 ≤ ⟪W z N, u⟫ ^ 2 := pow_le_pow_left₀ hA hX2 2
  have hexp : (⟪W z ts, u⟫ + p.η * γ * X) ^ 2 =
      ⟪W z ts, u⟫ ^ 2 + 2 * (γ * ⟪W z ts, u⟫) * p.η * X + (p.η * γ * X) ^ 2 := by ring
  have hkey : (p.η * γ * X) ^ 2 ≤ ⟪W z ts, e⟫ ^ 2 := by
    have := sq_nonneg ⟪W z N, e⟫
    linarith
  have hlin : p.η * γ * X ≤ ⟪W z ts, e⟫ :=
    (pow_le_pow_iff_left₀ hηγX hq.le two_ne_zero).1 hkey
  have hcast : ((N : ℝ) - ts) = ((N - ts : ℕ) : ℝ) := by push_cast [Nat.cast_sub hts]; ring
  rw [hcast]
  have h1 : ((N - ts : ℕ) : ℝ) ≤ 2 * p.n * X := by
    rw [div_le_iff₀ (by positivity)] at hX1; linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos hη hγ).le
  have h3 : 2 * p.n * X * (p.η * γ) = 2 * p.n * (p.η * γ * X) := by ring
  have h4 := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 2 * p.n)
  linarith

lemma Frame.neg (F : Frame z u e γ R) : Frame z u (-e) γ R where
  γpos := F.γpos
  Rpos := F.Rpos
  ηpos := F.ηpos
  hu := F.hu
  hR := F.hR
  u1 := F.u1
  e1 := by rw [norm_neg, F.e1]
  split := fun x y => by rw [inner_neg_right, inner_neg_right, F.split]; ring

lemma Frame.m_mono (F : Frame z u e γ R) {N : ℕ} (hN : ∀ t < N, ¬ Separates z (W z t)) :
    ∀ a b : ℕ, a ≤ b → b ≤ N → ⟪W z a, u⟫ ≤ ⟪W z b, u⟫ := by
  intro a b hab hbN
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
      have h := (F.b_step (hN b (by omega))).2
      have := mul_nonneg (mul_pos F.ηpos F.γpos).le (mass_nonneg z (W z b))
      linarith [ih (by omega)]

lemma Frame.level (F : Frame z u e γ R) {t : ℕ} (hN : ∀ r < t, ¬ Separates z (W z r))
    (ht : γ * ⟪W z t, u⟫ < lvl p γ R) :
    (t : ℝ) < 2 * p.n * lvl p γ R / (p.η * γ ^ 2) := by
  have h := (F.prefix hN).2
  have hγ := F.γpos; have hη := F.ηpos; have hn := (n_pos (p := p))
  rw [lt_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left h hγ.le
  have e : γ * (t * (p.η * γ / (2 * p.n))) * (2 * p.n) = t * (p.η * γ ^ 2) := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * p.n)
  nlinarith

lemma Frame.heavy_growth (F : Frame z u e γ R) {t : ℕ} (hns : ¬ Separates z (W z t))
    (hH : γ * ⟪W z t, u⟫ / 4 ≤ p.η * curv z (W z t)) :
    (1 + γ ^ 2 / (4 * R ^ 2)) * ⟪W z t, u⟫ ≤ ⟪W z (t + 1), u⟫ := by
  have h := (F.b_step hns).2
  have hc := curv_le F.hR (W z t)
  have hγ := F.γpos; have hη := F.ηpos; have hR := F.Rpos
  have h1 : γ * ⟪W z t, u⟫ / 4 ≤ p.η * (R ^ 2 * mass z (W z t)) :=
    hH.trans (mul_le_mul_of_nonneg_left hc hη.le)
  have h2 : γ ^ 2 / (4 * R ^ 2) * ⟪W z t, u⟫ ≤ p.η * γ * mass z (W z t) := by
    have e1 : γ ^ 2 / (4 * R ^ 2) * ⟪W z t, u⟫ = γ / R ^ 2 * (γ * ⟪W z t, u⟫ / 4) := by
      field_simp
    have e2 : γ / R ^ 2 * (p.η * (R ^ 2 * mass z (W z t))) = p.η * γ * mass z (W z t) := by
      field_simp
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

lemma mass_zero (z : Data p) : mass z 0 = 1 / 2 := by
  have hn := (n_pos (p := p))
  simp only [mass, weight, inner_zero_left, neg_zero, Real.sigmoid_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma Frame.m_one (F : Frame z u e γ R) (h0 : ¬ Separates z (W z 0)) :
    p.η * γ / 2 ≤ ⟪W z 1, u⟫ := by
  have h := (F.b_step h0).2
  rw [W_zero, mass_zero, inner_zero_left] at h
  rw [W_zero] at h0
  linarith

lemma Frame.heavy_count (F : Frame z u e γ R) {N t₃ ts : ℕ} (hN : ∀ t < N, ¬ Separates z (W z t))
    (h3s : t₃ ≤ ts) (hsN : ts ≤ N) (hb : lvl p γ R ≤ γ * ⟪W z t₃, u⟫)
    (h1 : p.η * γ / 2 ≤ ⟪W z t₃, u⟫)
    (hH : ∀ t, t₃ ≤ t → t < ts → γ * ⟪W z t, u⟫ / 4 ≤ p.η * curv z (W z t)) :
    ((ts - t₃ : ℕ) : ℝ) ≤ (4 * R ^ 2 / γ ^ 2 + 1) * Real.log (1 + 2 * R ^ 2 / γ ^ 2) := by
  have hγ := F.γpos; have hη := F.ηpos; have hR := F.Rpos
  have hl := logTerm_ge_one p
  set κ := γ ^ 2 / (4 * R ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  have grow : ∀ j : ℕ, t₃ + j ≤ ts → (1 + κ) ^ j * ⟪W z t₃, u⟫ ≤ ⟪W z (t₃ + j), u⟫ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have hns := hN (t₃ + j) (by omega)
        have h2 := F.heavy_growth hns (hH _ (by omega) (by omega))
        have hm := F.m_nonneg (N := t₃ + j) fun r hr => hN r (by omega)
        rw [show t₃ + (j + 1) = t₃ + j + 1 by omega, pow_succ]
        nlinarith
  have hj := grow (ts - t₃) (by omega)
  rw [show t₃ + (ts - t₃) = ts by omega] at hj
  have hmax := F.m_le (N := ts) fun r hr => hN r (by omega)
  have hlv := F.lvl_ge
  have hm3 : 0 < ⟪W z t₃, u⟫ := lt_of_lt_of_le (by positivity) h1
  have hanchor : 2 * anchor p γ R = (2 * (2 * logTerm p) + p.η * R ^ 2) / γ := by
    unfold anchor; ring
  have hup : (2 * (2 * logTerm p) + p.η * R ^ 2) / γ ≤ (1 + 2 * R ^ 2 / γ ^ 2) * ⟪W z t₃, u⟫ := by
    rw [div_le_iff₀ hγ]
    have e1 : p.η * R ^ 2 = 2 * R ^ 2 / γ ^ 2 * (γ * (p.η * γ / 2)) := by field_simp
    have e2 : 2 * R ^ 2 / γ ^ 2 * (γ * (p.η * γ / 2)) ≤ 2 * R ^ 2 / γ ^ 2 * (γ * ⟪W z t₃, u⟫) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hγ.le) (by positivity)
    have e3 : (1 + 2 * R ^ 2 / γ ^ 2) * ⟪W z t₃, u⟫ * γ =
        γ * ⟪W z t₃, u⟫ + 2 * R ^ 2 / γ ^ 2 * (γ * ⟪W z t₃, u⟫) := by ring
    rw [e3]; linarith
  have hpow : (1 + κ) ^ (ts - t₃) ≤ 1 + 2 * R ^ 2 / γ ^ 2 := by
    have h := (hj.trans hmax).trans (le_of_eq hanchor)
    have h2 := h.trans hup
    exact le_of_mul_le_mul_right h2 hm3
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlk : κ / (1 + κ) ≤ Real.log (1 + κ) := by
    have := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + κ)
    have e : 1 - (1 + κ)⁻¹ = κ / (1 + κ) := by field_simp; ring
    linarith
  have h1' : ((ts - t₃ : ℕ) : ℝ) * (κ / (1 + κ)) ≤ Real.log (1 + 2 * R ^ 2 / γ ^ 2) :=
    (mul_le_mul_of_nonneg_left hlk (Nat.cast_nonneg _)).trans hlog
  have e : 4 * R ^ 2 / γ ^ 2 + 1 = (1 + κ) / κ := by rw [hκ]; field_simp
  rw [e]
  have hk : 0 < κ / (1 + κ) := by positivity
  have h2 : ((ts - t₃ : ℕ) : ℝ) ≤ Real.log (1 + 2 * R ^ 2 / γ ^ 2) / (κ / (1 + κ)) := by
    rw [le_div_iff₀ hk]; exact h1'
  calc ((ts - t₃ : ℕ) : ℝ) ≤ Real.log (1 + 2 * R ^ 2 / γ ^ 2) / (κ / (1 + κ)) := h2
    _ = (1 + κ) / κ * Real.log (1 + 2 * R ^ 2 / γ ^ 2) := by field_simp

lemma Frame.q_cap (F : Frame z u e γ R) {N : ℕ} (hN : ∀ t < N, ¬ Separates z (W z t)) :
    ⟪W z N, e⟫ ^ 2 ≤ 4 * p.η ^ 2 * R ^ 2 +
      (2 * (2 * logTerm p) + (2 * logTerm p) ^ 2 / (p.η * R ^ 2)) / γ *
        ((2 * logTerm p) / γ + p.η * R) := by
  have h := F.cap N hN
  have hγ := F.γpos; have hη := F.ηpos; have hR := F.Rpos
  have hl := logTerm_ge_one p
  have hK : 0 ≤ (2 * (2 * logTerm p) + (2 * logTerm p) ^ 2 / (p.η * R ^ 2)) / γ := by positivity
  have hmin := min_le_right ⟪W z N, u⟫ ((2 * logTerm p) / γ + p.η * R)
  have := mul_le_mul_of_nonneg_left hmin hK
  have := le_max_left (⟪W z N, e⟫ ^ 2) (4 * p.η ^ 2 * R ^ 2)
  linarith

lemma Frame.final_phase (F : Frame z u e γ R) {N ts : ℕ} (hN : ∀ t < N, ¬ Separates z (W z t))
    (hts : ts < N) (hb : lvl p γ R ≤ γ * ⟪W z ts, u⟫)
    (hH : p.η * curv z (W z ts) < γ * ⟪W z ts, u⟫ / 4) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : 4 * p.η ^ 2 * R ^ 2 + (2 * (2 * logTerm p) + (2 * logTerm p) ^ 2 / (p.η * R ^ 2)) / γ *
        ((2 * logTerm p) / γ + p.η * R) ≤ Y ^ 2) :
    ((N : ℝ) - ts) * (p.η * γ) ≤ 2 * p.n * Y := by
  have hlv := F.lvl_ge
  have hl := logTerm_ge_one p
  have hm := F.m_nonneg (N := ts) fun r hr => hN r (by omega)
  have hql := F.q_lower (hN ts hts) hm
  have hq2 := F.q_cap (N := ts) fun r hr => hN r (by omega)
  have habs : |⟪W z ts, e⟫| ≤ Y := by
    have : |⟪W z ts, e⟫| ^ 2 ≤ Y ^ 2 := by rw [sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hY0 two_ne_zero).1 this
  have hn := (n_pos (p := p))
  rcases lt_trichotomy ⟪W z ts, e⟫ 0 with hneg | hzero | hpos
  · have hq' : 0 < ⟪W z ts, -e⟫ := by rw [inner_neg_right]; linarith
    have := F.neg.after hN hts.le hq' hb hH
    rw [inner_neg_right] at this
    have : -⟪W z ts, e⟫ ≤ Y := by rw [abs_of_neg hneg] at habs; exact habs
    nlinarith
  · rw [hzero, abs_zero] at hql
    have := F.Rpos
    linarith
  · have := F.after hN hts.le hpos hb hH
    rw [abs_of_pos hpos] at habs
    nlinarith

lemma Frame.main_bound (F : Frame z u e γ R) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : 4 * p.η ^ 2 * R ^ 2 + (2 * (2 * logTerm p) + (2 * logTerm p) ^ 2 / (p.η * R ^ 2)) / γ *
        ((2 * logTerm p) / γ + p.η * R) ≤ Y ^ 2)
    (N : ℕ) (hN : ∀ t < N, ¬ Separates z (W z t)) :
    (N : ℝ) ≤ 2 * p.n * lvl p γ R / (p.η * γ ^ 2) + 1 +
      (4 * R ^ 2 / γ ^ 2 + 1) * Real.log (1 + 2 * R ^ 2 / γ ^ 2) + 2 * p.n * Y / (p.η * γ) := by
  classical
  have hγ := F.γpos; have hη := F.ηpos; have hR := F.Rpos; have hn := (n_pos (p := p))
  have hlv := F.lvl_ge
  have hl := logTerm_ge_one p
  have hA : 0 ≤ 2 * p.n * lvl p γ R / (p.η * γ ^ 2) := by
    have : 0 ≤ lvl p γ R := by linarith
    positivity
  have hB : 0 ≤ (4 * R ^ 2 / γ ^ 2 + 1) * Real.log (1 + 2 * R ^ 2 / γ ^ 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by have : 0 ≤ 2 * R ^ 2 / γ ^ 2 := by positivity
                                                    linarith))
  have hC : 0 ≤ 2 * p.n * Y / (p.η * γ) := by positivity
  have hex1 : ∃ t, N ≤ t ∨ lvl p γ R ≤ γ * ⟪W z t, u⟫ := ⟨N, Or.inl le_rfl⟩
  set t₃ := Nat.find hex1 with ht₃
  have h3N : t₃ ≤ N := Nat.find_min' hex1 (Or.inl le_rfl)
  have hT3 : (t₃ : ℝ) ≤ 2 * p.n * lvl p γ R / (p.η * γ ^ 2) + 1 := by
    rcases Nat.eq_zero_or_pos t₃ with h0 | hpos
    · rw [h0]; push_cast; linarith
    · have hmin := Nat.find_min hex1 (show t₃ - 1 < t₃ by omega)
      push Not at hmin
      have := F.level (t := t₃ - 1) (fun r hr => hN r (by omega)) hmin.2
      have hc : (t₃ : ℝ) = ((t₃ - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]; linarith
  rcases eq_or_lt_of_le h3N with h3eq | h3lt
  · rw [← h3eq]; linarith
  have hb3 : lvl p γ R ≤ γ * ⟪W z t₃, u⟫ := by
    rcases Nat.find_spec hex1 with h | h
    · omega
    · exact h
  have hex2 : ∃ t, t₃ ≤ t ∧ (N ≤ t ∨ p.η * curv z (W z t) < γ * ⟪W z t, u⟫ / 4) :=
    ⟨N, h3N, Or.inl le_rfl⟩
  set ts := Nat.find hex2 with htsdef
  have hts := Nat.find_spec hex2
  have hsN : ts ≤ N := Nat.find_min' hex2 ⟨h3N, Or.inl le_rfl⟩
  have hheavy : ∀ t, t₃ ≤ t → t < ts → γ * ⟪W z t, u⟫ / 4 ≤ p.η * curv z (W z t) := by
    intro t h1 h2
    have := Nat.find_min hex2 h2
    push Not at this
    exact (this h1).2
  have ht3pos : 1 ≤ t₃ := by
    rcases Nat.eq_zero_or_pos t₃ with h0 | h0
    · rw [h0, W_zero, inner_zero_left, mul_zero] at hb3; linarith
    · exact h0
  have hm1 := F.m_one (hN 0 (by omega))
  have hm13 := hm1.trans (F.m_mono hN 1 t₃ ht3pos h3N)
  have hcount := F.heavy_count hN hts.1 hsN hb3 hm13 hheavy
  have hsplit : (N : ℝ) = t₃ + ((ts - t₃ : ℕ) : ℝ) + ((N : ℝ) - ts) := by
    rw [Nat.cast_sub hts.1]; ring
  rcases eq_or_lt_of_le hsN with hseq | hslt
  · have : (N : ℝ) - ts = 0 := by rw [hseq]; ring
    rw [hsplit, this]; linarith
  have hHs : p.η * curv z (W z ts) < γ * ⟪W z ts, u⟫ / 4 := by
    rcases hts.2 with h | h
    · omega
    · exact h
  have hbs : lvl p γ R ≤ γ * ⟪W z ts, u⟫ :=
    hb3.trans (mul_le_mul_of_nonneg_left (F.m_mono hN t₃ ts hts.1 hsN) hγ.le)
  have hfin := F.final_phase hN hslt hbs hHs hY0 hY
  have hfin' : (N : ℝ) - ts ≤ 2 * p.n * Y / (p.η * γ) := by
    rw [le_div_iff₀ (by positivity)]; exact hfin
  rw [hsplit]; linarith

end Dynamics

section Instance

noncomputable def folk (p : Params) : ℝ :=
  2 * p.n * (p.R ^ 2 / p.γ ^ 2) + 8 * p.n * (p.R ^ 2 / p.γ ^ 2) * Real.log (2 * Real.exp 1 * p.n) /
    (p.η * p.R ^ 2)

noncomputable def planar (p : Params) : ℝ :=
  8 * p.n * Real.sqrt (p.R ^ 2 / p.γ ^ 2) +
    16 * p.n * (p.R ^ 2 / p.γ ^ 2) * (4 * Real.log (2 * Real.exp 1 * p.n) +
      Real.log (p.η * p.R ^ 2 + 8 * p.n * (p.R ^ 2 / p.γ ^ 2)) + 20) / (p.η * p.R ^ 2) +
    17 * (p.R ^ 2 / p.γ ^ 2) * Real.log (1 + 8 * (p.R ^ 2 / p.γ ^ 2)) + 1

lemma planar_bound_le (p : Params) (hγ : 0 < p.γ) (hη : 0 < p.η) (hγR : p.γ ≤ p.R) :
    2 * p.n * lvl p (p.γ / 2) p.R / (p.η * (p.γ / 2) ^ 2) + 1 +
      (4 * p.R ^ 2 / (p.γ / 2) ^ 2 + 1) * Real.log (1 + 2 * p.R ^ 2 / (p.γ / 2) ^ 2) +
        2 * p.n * (2 * p.η * p.R + 8 * logTerm p / p.γ) / (p.η * (p.γ / 2)) ≤ planar p := by
  have hR : 0 < p.R := hγ.trans_le hγR
  have hn := (n_pos (p := p))
  have hc1 : 1 ≤ p.R ^ 2 / p.γ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_pow_left₀ hγ.le hγR 2
  have hsq : Real.sqrt (p.R ^ 2 / p.γ ^ 2) = p.R / p.γ := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hR.le, Real.sqrt_sq hγ.le]
  have hlog : 0 ≤ Real.log (1 + 8 * (p.R ^ 2 / p.γ ^ 2)) := Real.log_nonneg (by linarith)
  have hl8 : 2 * p.R ^ 2 / (p.γ / 2) ^ 2 = 8 * (p.R ^ 2 / p.γ ^ 2) := by field_simp; ring
  rw [hl8]
  have hlvl : lvl p (p.γ / 2) p.R = 2 * (2 * logTerm p) +
      2 * Real.log (p.η * p.R ^ 2 + 8 * p.n * (p.R ^ 2 / p.γ ^ 2)) + 40 := by
    unfold lvl
    congr 3
    field_simp
    ring_nf
  rw [hlvl]
  unfold planar logTerm
  rw [hsq]
  set ℓ := Real.log (2 * Real.exp 1 * p.n)
  set L := Real.log (p.η * p.R ^ 2 + 8 * p.n * (p.R ^ 2 / p.γ ^ 2))
  set lg := Real.log (1 + 8 * (p.R ^ 2 / p.γ ^ 2))
  have e1 : 2 * p.n * (2 * (2 * ℓ) + 2 * L + 40) / (p.η * (p.γ / 2) ^ 2) =
      16 * p.n * (p.R ^ 2 / p.γ ^ 2) * (2 * ℓ + L + 20) / (p.η * p.R ^ 2) := by
    field_simp; ring
  have e2 : (4 * p.R ^ 2 / (p.γ / 2) ^ 2 + 1) * lg = (16 * (p.R ^ 2 / p.γ ^ 2) + 1) * lg := by
    field_simp; ring
  have e3 : 2 * p.n * (2 * p.η * p.R + 8 * ℓ / p.γ) / (p.η * (p.γ / 2)) =
      8 * p.n * (p.R / p.γ) + 16 * p.n * (p.R ^ 2 / p.γ ^ 2) * (2 * ℓ) / (p.η * p.R ^ 2) := by
    field_simp; ring
  rw [e1, e2, e3]
  have h4 : (16 * (p.R ^ 2 / p.γ ^ 2) + 1) * lg ≤ 17 * (p.R ^ 2 / p.γ ^ 2) * lg :=
    mul_le_mul_of_nonneg_right (by linarith) hlog
  have h5 : 16 * p.n * (p.R ^ 2 / p.γ ^ 2) * (2 * ℓ + L + 20) / (p.η * p.R ^ 2) +
      16 * p.n * (p.R ^ 2 / p.γ ^ 2) * (2 * ℓ) / (p.η * p.R ^ 2) =
      16 * p.n * (p.R ^ 2 / p.γ ^ 2) * (4 * ℓ + L + 20) / (p.η * p.R ^ 2) := by
    field_simp; ring
  linarith

lemma gamma_le_R (p : Params) (z : Instance p) : p.γ ≤ p.R := by
  obtain ⟨hm, hr⟩ := z.property
  have hle : margin z.val ≤ radius z.val := by
    have : Nonempty {u : Point p // ‖u‖ = 1} :=
      ⟨⟨EuclideanSpace.single ⟨0, p.d.pos⟩ 1, by simp⟩⟩
    refine ciSup_le fun u => (ciInf_le (Set.finite_range _).bddBelow ⟨0, p.n.pos⟩).trans ?_
    exact (real_inner_le_norm _ _).trans (by rw [u.property, one_mul]; exact radius_bound _ _)
  rwa [hm, hr] at hle

lemma planar_first (p : Params) (hd : (p.d : ℕ) = 2) (hγ : 0 < p.γ) (hη : 0 < p.η)
    (z : Instance p) (hs : logTerm p ≤ p.η * p.R ^ 2) {N : ℕ}
    (hN : ∀ t < N, ¬ Separates z.val ((step z.val)^[t] 0)) : (N : ℝ) ≤ planar p := by
  obtain ⟨hm, hr⟩ := z.property
  have hγR : p.γ ≤ p.R := gamma_le_R p z
  have hR : 0 < p.R := hγ.trans_le hγR
  obtain ⟨u, hu1, hu⟩ := exists_direction z.val (show p.γ / 2 < margin z.val by rw [hm]; linarith)
  have F : Frame z.val u (perp hd u) (p.γ / 2) p.R :=
    { γpos := by positivity
      Rpos := hR
      ηpos := hη
      hu := hu
      hR := fun i => (radius_bound z.val i).trans hr.le
      u1 := hu1
      e1 := norm_perp hd hu1
      split := inner_split hd hu1 }
  have hl := logTerm_ge_one p
  have hY0 : 0 ≤ 2 * p.η * p.R + 8 * logTerm p / p.γ := by positivity
  have hY : 4 * p.η ^ 2 * p.R ^ 2 + (2 * (2 * logTerm p) + (2 * logTerm p) ^ 2 / (p.η * p.R ^ 2)) /
      (p.γ / 2) * ((2 * logTerm p) / (p.γ / 2) + p.η * p.R) ≤
        (2 * p.η * p.R + 8 * logTerm p / p.γ) ^ 2 := by
    have hK : (2 * (2 * logTerm p) + (2 * logTerm p) ^ 2 / (p.η * p.R ^ 2)) / (p.γ / 2) ≤
        16 * logTerm p / p.γ := by
      have : (2 * logTerm p) ^ 2 / (p.η * p.R ^ 2) ≤ 4 * logTerm p := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [div_le_div_iff₀ (by positivity) hγ]
      nlinarith
    have hA : 0 ≤ (2 * logTerm p) / (p.γ / 2) + p.η * p.R := by positivity
    have := mul_le_mul_of_nonneg_right hK hA
    have e : 16 * logTerm p / p.γ * ((2 * logTerm p) / (p.γ / 2) + p.η * p.R) =
        64 * logTerm p ^ 2 / p.γ ^ 2 + 16 * logTerm p * p.η * p.R / p.γ := by
      field_simp; ring
    have e2 : (2 * p.η * p.R + 8 * logTerm p / p.γ) ^ 2 =
        4 * p.η ^ 2 * p.R ^ 2 + 2 * (16 * logTerm p * p.η * p.R / p.γ) +
          64 * logTerm p ^ 2 / p.γ ^ 2 := by
      field_simp; ring
    have h3 : 0 ≤ 16 * logTerm p * p.η * p.R / p.γ := by positivity
    rw [e2]; linarith
  have := F.main_bound hY0 hY N hN
  exact this.trans (planar_bound_le p hγ hη hγR)

lemma folk_le_planar (p : Params) (hγ : 0 < p.γ) (hη : 0 < p.η) (z : Instance p)
    (hs : p.η * p.R ^ 2 < logTerm p) : folk p ≤ planar p := by
  have hγR := gamma_le_R p z
  have hR : 0 < p.R := hγ.trans_le hγR
  have hn := (n_pos (p := p))
  have hl := logTerm_ge_one p
  have hc1 : 1 ≤ p.R ^ 2 / p.γ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_pow_left₀ hγ.le hγR 2
  have hS : 0 < p.η * p.R ^ 2 := by positivity
  have hL : 0 ≤ Real.log (p.η * p.R ^ 2 + 8 * p.n * (p.R ^ 2 / p.γ ^ 2)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ p.n := by exact_mod_cast p.n.pos
    nlinarith
  have hlg : 0 ≤ Real.log (1 + 8 * (p.R ^ 2 / p.γ ^ 2)) := Real.log_nonneg (by linarith)
  unfold folk planar
  unfold logTerm at hs hl
  set ℓ := Real.log (2 * Real.exp 1 * p.n)
  set c := p.R ^ 2 / p.γ ^ 2
  set S := p.η * p.R ^ 2
  set L := Real.log (S + 8 * p.n * c)
  have hnc : 0 ≤ p.n * c := by positivity
  have h1 : 2 * p.n * c ≤ 2 * p.n * c * ℓ / S := by
    rw [le_div_iff₀ hS]; nlinarith
  have h2 : 8 * p.n * c * ℓ / S + 2 * p.n * c * ℓ / S ≤
      16 * p.n * c * (4 * ℓ + L + 20) / S := by
    rw [← add_div, div_le_div_iff_of_pos_right hS]; nlinarith
  have h3 : 0 ≤ 8 * p.n * Real.sqrt c := by positivity
  have h4 : 0 ≤ 17 * c * Real.log (1 + 8 * c) := by positivity
  linarith

lemma planar_separates (p : Params) (hγ : 0 < p.γ) (hη : 0 < p.η) (z : Instance p)
    (O : Oracle (Point p) (Point p × Bool))
    (hO : ∀ history q seed, O.answer history q seed = answer z.val q.2)
    (seed : (gd p).Seed) (ξ : (k : ℕ) → O.Seed k) (hd : (p.d : ℕ) = 2) :
    Separates z.val (execute O (gd p) (fun _ => ⌊min (folk p) (planar p)⌋₊) seed ξ) := by
  classical
  obtain ⟨hm, hr⟩ := z.property
  obtain ⟨t, ht, hs0⟩ := first_separation z.val (by rw [hm]; exact hγ) hη
  have hex : ∃ t, Separates z.val ((step z.val)^[t] 0) := ⟨t, hs0⟩
  set t₀ := Nat.find hex
  have hmin : ∀ r < t₀, ¬ Separates z.val ((step z.val)^[r] 0) := fun r hr => Nat.find_min hex hr
  have hF : (t₀ : ℝ) ≤ folk p := by
    have hle : t₀ ≤ t := Nat.find_min' hex hs0
    rw [hm, hr] at ht
    have hγ2 : 0 < p.γ ^ 2 := by positivity
    rw [← le_div_iff₀ hγ2] at ht
    calc (t₀ : ℝ) ≤ t := by exact_mod_cast hle
      _ ≤ 4 * p.n * (2 * logTerm p + p.η * p.R ^ 2 / 2) / p.η / p.γ ^ 2 := ht
      _ = folk p := by
        have hR : 0 < p.R := hγ.trans_le (gamma_le_R p z)
        unfold folk logTerm; field_simp; ring
  have hP : (t₀ : ℝ) ≤ planar p := by
    by_cases hs : logTerm p ≤ p.η * p.R ^ 2
    · exact planar_first p hd hγ hη z hs hmin
    · exact hF.trans (folk_le_planar p hγ hη z (lt_of_not_ge hs))
  have hK : t₀ ≤ ⌊min (folk p) (planar p)⌋₊ := Nat.le_floor (le_min hF hP)
  rw [execute_eq z.val O hO, iterate_stable (Nat.find_spec hex) _ hK]
  exact Nat.find_spec hex

end Instance

end LongTails.Proofs.SeparatorLogisticGDPlanar

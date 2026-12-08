import LongTails.Proofs.SeparatorConstantStepUpper
import LongTails.Proofs.SeparatorConstantStepScores
import LongTails.TemplateLowerBound

open OracleTemplate MeasureTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparatorConstantStepInstance

open LongTails.Setups.SeparatorConstantStep LongTails.Proofs.SeparatorConstantStepUpper
  LongTails.Proofs.SeparatorConstantStepWeight LongTails.Proofs.SeparatorConstantStepScores Finset

variable {p : Params}

structure Gate (p : Params) : Prop where
  d3 : 3 ≤ (p.d : ℕ)
  n64 : 64 ≤ (p.n : ℕ)
  γpos : 0 < p.γ
  Rpos : 0 < p.R
  γR : 1024 * p.γ ^ 2 ≤ p.R ^ 2

noncomputable def e0 (h : Gate p) : Point p := EuclideanSpace.single ⟨0, by have := h.d3; omega⟩ 1
noncomputable def e1 (h : Gate p) : Point p := EuclideanSpace.single ⟨1, by have := h.d3; omega⟩ 1
noncomputable def e2 (h : Gate p) : Point p := EuclideanSpace.single ⟨2, by have := h.d3; omega⟩ 1

noncomputable def v3 (h : Gate p) (x y z : ℝ) : Point p := x • e0 h + y • e1 h + z • e2 h

lemma inner_v3 (h : Gate p) (a b c x y z : ℝ) : ⟪v3 h a b c, v3 h x y z⟫ = a * x + b * y + c * z := by
  simp [v3, e0, e1, e2, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, EuclideanSpace.inner_single_left]
  ring

lemma inner_e0_v3 (h : Gate p) (x y z : ℝ) : ⟪e0 h, v3 h x y z⟫ = x := by
  have : e0 h = v3 h 1 0 0 := by simp [v3]
  rw [this, inner_v3]; ring

lemma norm_e0 (h : Gate p) : ‖e0 h‖ = 1 := by simp [e0]

noncomputable def ell (p : Params) : ℝ := Real.sqrt (p.R ^ 2 - 2 * p.γ ^ 2)

lemma ell_sq (h : Gate p) : ell p ^ 2 = p.R ^ 2 - 2 * p.γ ^ 2 := by
  unfold ell; rw [Real.sq_sqrt]; nlinarith [h.γR, sq_nonneg p.γ]

lemma ell_pos (h : Gate p) : 0 < ell p := by
  unfold ell; apply Real.sqrt_pos.2; nlinarith [h.γR, h.γpos]

noncomputable def ptA (h : Gate p) : Point p := v3 h p.γ (ell p) p.γ
noncomputable def ptB (h : Gate p) : Point p := v3 h p.γ (-ell p) p.γ
noncomputable def ptE (h : Gate p) : Point p := v3 h p.γ (-(ell p / 4)) (4 * ell p / 5)
noncomputable def ptC (h : Gate p) : Point p := v3 h p.γ 0 (-(2 * p.γ))

noncomputable def ptOf (h : Gate p) (k j i : ℕ) : Point p :=
  if i < k then ptA h else if i < 2 * k then ptB h else if i < 2 * k + j then ptE h else ptC h

noncomputable def data (h : Gate p) (k j : ℕ) : Data p := fun i => ptOf h k j i

lemma sum_data (h : Gate p) {k j : ℕ} (hkj : 2 * k + j ≤ p.n) (F : Point p → ℝ) :
    ∑ i, F (data h k j i) = k * F (ptA h) + k * F (ptB h) + j * F (ptE h) +
      ((p.n - (2 * k + j) : ℕ) : ℝ) * F (ptC h) := by
  unfold data
  rw [Fin.sum_univ_eq_sum_range (fun i => F (ptOf h k j i)) p.n, range_eq_Ico,
    ← sum_Ico_consecutive _ (Nat.zero_le (2 * k + j)) hkj,
    ← sum_Ico_consecutive _ (Nat.zero_le (2 * k)) (Nat.le_add_right (2 * k) j),
    ← sum_Ico_consecutive _ (Nat.zero_le k) (by omega : k ≤ 2 * k)]
  have hA : ∀ i ∈ Ico 0 k, F (ptOf h k j i) = F (ptA h) := by
    intro i hi; rw [mem_Ico] at hi; simp [ptOf, hi.2]
  have hB : ∀ i ∈ Ico k (2 * k), F (ptOf h k j i) = F (ptB h) := by
    intro i hi; rw [mem_Ico] at hi
    simp [ptOf, show ¬ i < k by omega, hi.2]
  have hE : ∀ i ∈ Ico (2 * k) (2 * k + j), F (ptOf h k j i) = F (ptE h) := by
    intro i hi; rw [mem_Ico] at hi
    simp [ptOf, show ¬ i < k by omega, show ¬ i < 2 * k by omega, hi.2]
  have hC : ∀ i ∈ Ico (2 * k + j) p.n, F (ptOf h k j i) = F (ptC h) := by
    intro i hi; rw [mem_Ico] at hi
    simp [ptOf, show ¬ i < k by omega, show ¬ i < 2 * k by omega, show ¬ i < 2 * k + j by omega]
  rw [sum_congr rfl hA, sum_congr rfl hB, sum_congr rfl hE, sum_congr rfl hC]
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [show 2 * k - k = k by omega, show 2 * k + j - 2 * k = j by omega, Nat.sub_zero]

lemma data_zero (h : Gate p) {k j : ℕ} (hk : 1 ≤ k) :
    data h k j ⟨0, by have := h.n64; omega⟩ = ptA h := by
  show ptOf h k j 0 = ptA h
  simp only [ptOf, show (0 : ℕ) < k by omega, ↓reduceIte]

lemma data_k (h : Gate p) {k j : ℕ} (hk : 1 ≤ k) (hkn : 2 * k + j < p.n) :
    data h k j ⟨k, by omega⟩ = ptB h := by
  show ptOf h k j k = ptB h
  simp only [ptOf, show ¬ k < k by omega, show k < 2 * k by omega, ↓reduceIte]

lemma data_last (h : Gate p) {k j : ℕ} (hkn : 2 * k + j < p.n) :
    data h k j ⟨p.n - 1, by omega⟩ = ptC h := by
  show ptOf h k j (p.n - 1) = ptC h
  simp only [ptOf, show ¬ (p.n : ℕ) - 1 < k by omega, show ¬ (p.n : ℕ) - 1 < 2 * k by omega,
    show ¬ (p.n : ℕ) - 1 < 2 * k + j by omega, ↓reduceIte]

lemma inner_e0_data (h : Gate p) (k j : ℕ) (i : Fin p.n) : ⟪e0 h, data h k j i⟫ = p.γ := by
  simp only [data, ptOf]
  split_ifs <;> simp [ptA, ptB, ptE, ptC, inner_e0_v3]

lemma normsq_le (h : Gate p) (k j : ℕ) (i : Fin p.n) : ‖data h k j i‖ ^ 2 ≤ p.R ^ 2 := by
  have hl := ell_sq h
  have hγ := h.γR
  rw [← real_inner_self_eq_norm_sq]
  simp only [data, ptOf]
  split_ifs <;> simp only [ptA, ptB, ptE, ptC, inner_v3] <;> nlinarith [sq_nonneg p.γ]

lemma normsq_A (h : Gate p) : ‖ptA h‖ ^ 2 = p.R ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ptA, inner_v3]; nlinarith [ell_sq h]

lemma radius_data (h : Gate p) {k j : ℕ} (hk : 1 ≤ k) : radius (data h k j) = p.R := by
  unfold radius
  have hR := h.Rpos
  have hb : BddAbove (Set.range fun i => ‖data h k j i‖) := (Set.finite_range _).bddAbove
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    have := normsq_le h k j i
    nlinarith [norm_nonneg (data h k j i)]
  · refine le_ciSup_of_le hb ⟨0, by have := h.n64; omega⟩ ?_
    rw [data_zero h hk]
    have := normsq_A h
    nlinarith [norm_nonneg (ptA h)]

lemma inner_u_bound (h : Gate p) {k j : ℕ} (hk : 1 ≤ k) (hkn : 2 * k + j < p.n) (u : Point p)
    (hu : ‖u‖ = 1) : ⨅ i, ⟪u, data h k j i⟫ ≤ p.γ := by
  have hb : BddBelow (Set.range fun i => ⟪u, data h k j i⟫) := (Set.finite_range _).bddBelow
  have h0 := ciInf_le hb ⟨0, by have := h.n64; omega⟩
  have h1 := ciInf_le hb ⟨k, by omega⟩
  have h2 := ciInf_le hb ⟨p.n - 1, by omega⟩
  rw [data_zero h hk] at h0
  rw [data_k h hk hkn] at h1
  rw [data_last h hkn] at h2
  have hsum : ⟪u, ptA h⟫ + ⟪u, ptB h⟫ + ⟪u, ptC h⟫ = 3 * p.γ * ⟪u, e0 h⟫ := by
    simp only [ptA, ptB, ptC, v3, inner_add_right, real_inner_smul_right]; ring
  have he : ⟪u, e0 h⟫ ≤ 1 := by
    have := real_inner_le_norm u (e0 h)
    rw [hu, norm_e0, one_mul] at this; exact this
  have hγ := h.γpos
  nlinarith

lemma margin_data (h : Gate p) {k j : ℕ} (hk : 1 ≤ k) (hkn : 2 * k + j < p.n) :
    margin (data h k j) = p.γ := by
  unfold margin
  apply le_antisymm
  · have hne : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨e0 h, norm_e0 h⟩⟩
    exact ciSup_le fun u => inner_u_bound h hk hkn u.val u.property
  · have hbdd : BddAbove (Set.range fun u : {u : Point p // ‖u‖ = 1} =>
        ⨅ i, ⟪u.val, data h k j i⟫) :=
      ⟨p.γ, by rintro _ ⟨u, rfl⟩; exact inner_u_bound h hk hkn u.val u.property⟩
    refine le_ciSup_of_le hbdd ⟨e0 h, norm_e0 h⟩ ?_
    exact le_ciInf fun i => (inner_e0_data h k j i).ge

noncomputable def inst (h : Gate p) {k j : ℕ} (hk : 1 ≤ k) (hkn : 2 * k + j < p.n) : Instance p :=
  ⟨data h k j, margin_data h hk hkn, radius_data h hk⟩

lemma gAA (h : Gate p) : ⟪ptA h, ptA h⟫ = ell p ^ 2 * (1 + 2 * (p.γ / ell p) ^ 2) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptA, ptA, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gBA (h : Gate p) : ⟪ptB h, ptA h⟫ = ell p ^ 2 * (2 * (p.γ / ell p) ^ 2 - 1) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptB, ptA, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gEA (h : Gate p) : ⟪ptE h, ptA h⟫ = ell p ^ 2 * ((p.γ / ell p) ^ 2 - 1 / 4 + 4 * (p.γ / ell p) / 5) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptE, ptA, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gCA (h : Gate p) : ⟪ptC h, ptA h⟫ = ell p ^ 2 * (-(p.γ / ell p) ^ 2) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptC, ptA, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gAB (h : Gate p) : ⟪ptA h, ptB h⟫ = ell p ^ 2 * (2 * (p.γ / ell p) ^ 2 - 1) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptA, ptB, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gBB (h : Gate p) : ⟪ptB h, ptB h⟫ = ell p ^ 2 * (1 + 2 * (p.γ / ell p) ^ 2) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptB, ptB, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gEB (h : Gate p) : ⟪ptE h, ptB h⟫ = ell p ^ 2 * ((p.γ / ell p) ^ 2 + 1 / 4 + 4 * (p.γ / ell p) / 5) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptE, ptB, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gCB (h : Gate p) : ⟪ptC h, ptB h⟫ = ell p ^ 2 * (-(p.γ / ell p) ^ 2) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptC, ptB, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gAE (h : Gate p) : ⟪ptA h, ptE h⟫ = ell p ^ 2 * ((p.γ / ell p) ^ 2 - 1 / 4 + 4 * (p.γ / ell p) / 5) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptA, ptE, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gBE (h : Gate p) : ⟪ptB h, ptE h⟫ = ell p ^ 2 * ((p.γ / ell p) ^ 2 + 1 / 4 + 4 * (p.γ / ell p) / 5) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptB, ptE, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gEE (h : Gate p) : ⟪ptE h, ptE h⟫ = ell p ^ 2 * ((p.γ / ell p) ^ 2 + 281 / 400) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptE, ptE, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gCE (h : Gate p) : ⟪ptC h, ptE h⟫ = ell p ^ 2 * ((p.γ / ell p) ^ 2 - 8 * (p.γ / ell p) / 5) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptC, ptE, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gAC (h : Gate p) : ⟪ptA h, ptC h⟫ = ell p ^ 2 * (-(p.γ / ell p) ^ 2) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptA, ptC, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gBC (h : Gate p) : ⟪ptB h, ptC h⟫ = ell p ^ 2 * (-(p.γ / ell p) ^ 2) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptB, ptC, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gEC (h : Gate p) : ⟪ptE h, ptC h⟫ = ell p ^ 2 * ((p.γ / ell p) ^ 2 - 8 * (p.γ / ell p) / 5) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptE, ptC, inner_v3]
  conv_lhs => rw [e]
  ring

lemma gCC (h : Gate p) : ⟪ptC h, ptC h⟫ = ell p ^ 2 * (5 * (p.γ / ell p) ^ 2) := by
  have e : p.γ = p.γ / ell p * ell p := (div_mul_cancel₀ _ (ell_pos h).ne').symm
  simp only [ptC, ptC, inner_v3]
  conv_lhs => rw [e]
  ring

noncomputable def pstep (η : ℝ) (z : Data p) (w : Point p) : Point p := w - η • gradient z w

noncomputable def piter (η : ℝ) (z : Data p) (t : ℕ) : Point p := (pstep η z)^[t] 0

lemma piter_succ (η : ℝ) (z : Data p) (t : ℕ) : piter η z (t + 1) = pstep η z (piter η z t) := by
  simp only [piter, Function.iterate_succ_apply']

lemma inner_pstep (η : ℝ) (z : Data p) (w X : Point p) :
    ⟪pstep η z w, X⟫ = ⟪w, X⟫ + η * ((p.n : ℝ)⁻¹ * ∑ i, lw ⟪w, z i⟫ * ⟪z i, X⟫) := by
  simp only [pstep, gradient, inner_sub_left, inner_neg_left, real_inner_smul_left, sum_inner, lw]
  ring

lemma frozen_eq (η : ℝ) (z : Data p) (t : ℕ) (h : ∀ τ < t, ¬ Separates z (piter η z τ)) :
    (step η z)^[t] 0 = piter η z t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', ih (fun τ hτ => h τ (by omega)), piter_succ,
        step_of_not (h t (by omega))]
      rfl

lemma rec_data (h : Gate p) {k j : ℕ} (hkj : 2 * k + j ≤ p.n) (η : ℝ) :
    Rec (p.γ / ell p) (η * ell p ^ 2) ((k : ℝ) / p.n) ((j : ℝ) / p.n)
      (((p.n - (2 * k + j) : ℕ) : ℝ) / p.n)
      (fun t => ⟪piter η (data h k j) t, ptA h⟫) (fun t => ⟪piter η (data h k j) t, ptB h⟫)
      (fun t => ⟪piter η (data h k j) t, ptE h⟫) (fun t => ⟪piter η (data h k j) t, ptC h⟫) := by
  refine ⟨by simp [piter], by simp [piter], by simp [piter], by simp [piter], ?_, ?_, ?_, ?_⟩ <;>
  · intro t
    simp only [piter_succ, inner_pstep]
    rw [sum_data h hkj (fun v => lw ⟪piter η (data h k j) t, v⟫ * ⟪v, _⟫)]
    simp only [gAA, gAB, gAE, gAC, gBA, gBB, gBE, gBC, gEA, gEB, gEE, gEC, gCA, gCB, gCE, gCC]
    ring

noncomputable def qE (p : Params) : ℕ := ((p.n : ℕ) - 1) / 4
noncomputable def jE (p : Params) : ℕ := (p.n : ℕ) - 1 - 2 * qE p
noncomputable def qF (p : Params) : ℕ := ((p.n : ℕ) - 1) / 2

lemma not_sep_of (h : Gate p) {k j : ℕ} (hk : 1 ≤ k) (hkn : 2 * k + j < p.n) (w : Point p)
    (hw : ⟪w, ptA h⟫ ≤ 0 ∨ ⟪w, ptB h⟫ ≤ 0 ∨ ⟪w, ptC h⟫ ≤ 0) : ¬ Separates (data h k j) w := by
  intro hs
  rcases hw with hw | hw | hw
  · have := hs ⟨0, by have := h.n64; omega⟩; rw [data_zero h hk] at this; linarith
  · have := hs ⟨k, by omega⟩; rw [data_k h hk hkn] at this; linarith
  · have := hs ⟨p.n - 1, by omega⟩; rw [data_last h hkn] at this; linarith

lemma gate_facts (h : Gate p) :
    1000 * p.γ ^ 2 ≤ ell p ^ 2 ∧ 511 * p.R ^ 2 ≤ 512 * ell p ^ 2 ∧
      15 * (p.n : ℝ) ≤ 64 * (qE p : ℝ) ∧ 15 ≤ qE p := by
  have hl := ell_sq h
  have hγ := h.γR
  have hn := h.n64
  have hq1 : 4 * qE p + 3 ≥ (p.n : ℕ) - 1 := by unfold qE; omega
  have hq2 : 15 ≤ qE p := by unfold qE; omega
  refine ⟨by nlinarith [sq_nonneg p.γ], by nlinarith [sq_nonneg p.γ], ?_, hq2⟩
  have : (p.n : ℕ) ≤ 4 * qE p + 4 := by omega
  have h1 : ((p.n : ℕ) : ℝ) ≤ 4 * (qE p : ℝ) + 4 := by exact_mod_cast this
  have h2 : (64 : ℝ) ≤ ((p.n : ℕ) : ℝ) := by exact_mod_cast hn
  nlinarith

lemma no_sep_E (h : Gate p) {η : ℝ}
    (hcase : 64 ≤ η * ell p ^ 2 * ((qE p : ℝ) / p.n)) (t : ℕ)
    (ht : (t : ℝ) * (16384 * p.γ ^ 2) ≤ p.n * p.R ^ 2) :
    ¬ Separates (data h (qE p) (jE p)) (piter η (data h (qE p) (jE p)) t) := by
  obtain ⟨h1000, h511, hQ, hq15⟩ := gate_facts h
  have hn := h.n64
  have hsum : 2 * qE p + jE p = (p.n : ℕ) - 1 := by unfold jE qE; omega
  have hkn : 2 * qE p + jE p < p.n := by omega
  have hrec := rec_data h hkn.le η
  have hC : (p.n : ℕ) - (2 * qE p + jE p) = 1 := by omega
  rw [hC] at hrec
  have hnpos : (0 : ℝ) < p.n := by exact_mod_cast p.n.pos
  have hℓ := ell_pos h
  have hγ := h.γpos
  have hg : 0 < p.γ / ell p := by positivity
  have hg2 : 1000 * (p.γ / ell p) ^ 2 ≤ 1 := by
    rw [div_pow, mul_div_assoc', div_le_one (by positivity)]; exact h1000
  have hq : (15 : ℝ) ≤ qE p := by exact_mod_cast hq15
  have hj1 : 2 * qE p ≤ jE p := by unfold jE qE; omega
  have hj2 : 5 * jE p ≤ 11 * qE p := by unfold jE qE; omega
  have hj1' : (2 : ℝ) * qE p ≤ jE p := by exact_mod_cast hj1
  have hj2' : (5 : ℝ) * jE p ≤ 11 * qE p := by exact_mod_cast hj2
  set N := ⌊1 / (256 * (p.γ / ell p) ^ 2)⌋₊ with hN
  have hN1 : ell p ^ 2 ≤ ((N : ℝ) + 1) * (256 * p.γ ^ 2) := by
    have := Nat.lt_floor_add_one (1 / (256 * (p.γ / ell p) ^ 2))
    rw [← hN, div_pow, div_lt_iff₀ (by positivity)] at this
    field_simp at this
    nlinarith
  have hres := not_separated hrec hg hg2 (by positivity) hcase
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hj1' hnpos.le)
    (by rw [show 11 / 5 * ((qE p : ℝ) / p.n) = (11 / 5 * qE p) / p.n by ring]
        exact div_le_div_of_nonneg_right (by linarith) hnpos.le) (by positivity)
    (by rw [show ((qE p : ℝ) / p.n) / 15 = (qE p / 15) / p.n by ring]
        exact div_le_div_of_nonneg_right (by push_cast; linarith) hnpos.le) t (by
      rw [← hN]
      have hγ2 : 0 < p.γ ^ 2 := by positivity
      have key : 5 * (t : ℝ) * (256 * p.γ ^ 2) ≤ 22 / 25 * qE p * (((N : ℝ) + 1) * (256 * p.γ ^ 2)) := by
        have e1 : 22 / 25 * (qE p : ℝ) * ell p ^ 2 ≤
            22 / 25 * qE p * (((N : ℝ) + 1) * (256 * p.γ ^ 2)) :=
          mul_le_mul_of_nonneg_left hN1 (by positivity)
        have e2 : 15 * (p.n : ℝ) * (511 * p.R ^ 2) ≤ 64 * (qE p : ℝ) * (512 * ell p ^ 2) :=
          mul_le_mul hQ h511 (by positivity) (by positivity)
        nlinarith
      have key2 : 5 * (t : ℝ) ≤ 22 / 25 * qE p * ((N : ℝ) + 1) := by
        have key' : (5 * (t : ℝ)) * (256 * p.γ ^ 2) ≤
            (22 / 25 * qE p * ((N : ℝ) + 1)) * (256 * p.γ ^ 2) := by linarith [key]
        exact le_of_mul_le_mul_right key' (by positivity)
      push_cast
      rw [show 5 * (1 / (p.n : ℝ)) * t = 5 * t / p.n by ring,
        show 22 / 25 * ((qE p : ℝ) / p.n) * ((N : ℝ) + 1) = 22 / 25 * qE p * ((N : ℝ) + 1) / p.n by
          ring]
      exact div_le_div_of_nonneg_right key2 hnpos.le)
  exact not_sep_of h (by omega) hkn _ hres

lemma no_sep_F (h : Gate p) {η : ℝ} (hη : 0 < η)
    (hcase : η * ell p ^ 2 * ((qE p : ℝ) / p.n) < 64) (t : ℕ)
    (ht : (t : ℝ) * (16384 * p.γ ^ 2) ≤ p.n * p.R ^ 2) :
    ¬ Separates (data h (qF p) 0) (piter η (data h (qF p) 0) t) := by
  obtain ⟨h1000, h511, hQ, hq15⟩ := gate_facts h
  have hn := h.n64
  have hkn : 2 * qF p + 0 < p.n := by unfold qF; omega
  have hrec := rec_data h hkn.le η
  rw [Nat.cast_zero, zero_div] at hrec
  have hnpos : (0 : ℝ) < p.n := by exact_mod_cast p.n.pos
  have hℓ := ell_pos h
  have hγ := h.γpos
  have hr2 : (((p.n : ℕ) - (2 * qF p + 0) : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast (show (p.n : ℕ) - (2 * qF p + 0) ≤ 2 by unfold qF; omega)
  have hr0 : (0 : ℝ) ≤ (((p.n : ℕ) - (2 * qF p + 0) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hqF : (31 : ℝ) ≤ qF p := by exact_mod_cast (show 31 ≤ qF p by unfold qF; omega)
  have hcase' : η * ell p ^ 2 * qE p < 64 * p.n := by
    rw [mul_div_assoc', div_lt_iff₀ hnpos] at hcase; exact hcase
  have hη2 : η * ell p ^ 2 * 15 ≤ 4096 := by
    have : 0 ≤ η * ell p ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hQ this]
  have hηR : η * p.R ^ 2 * (15 * 511) ≤ 4096 * 512 := by
    nlinarith [mul_le_mul_of_nonneg_left h511 hη.le]
  have hres := flow_not_separated hrec (by positivity) (by positivity) (by positivity)
    (by positivity)
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hnpos.le) t (by
      rw [show 20 * (p.γ / ell p) ^ 2 * (η * ell p ^ 2) *
          ((((p.n : ℕ) - (2 * qF p + 0) : ℕ) : ℝ) / p.n) * t =
          20 * (((p.n : ℕ) - (2 * qF p + 0) : ℕ) : ℝ) * (η * (p.γ ^ 2 * t)) / p.n by
        field_simp]
      rw [div_le_one hnpos]
      have hX : 0 ≤ η * (p.γ ^ 2 * t) := by positivity
      have e1 : 20 * (((p.n : ℕ) - (2 * qF p + 0) : ℕ) : ℝ) * (η * (p.γ ^ 2 * t)) ≤
          40 * (η * (p.γ ^ 2 * t)) := by nlinarith
      have e2 : η * (p.γ ^ 2 * t) * 16384 ≤ η * (p.n * p.R ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left ht hη.le]
      have e3 : η * p.R ^ 2 * (15 * 511) * p.n ≤ 4096 * 512 * p.n :=
        mul_le_mul_of_nonneg_right hηR hnpos.le
      nlinarith)
  exact not_sep_of h (k := qF p) (j := 0) (by unfold qF; omega) hkn _ (Or.inr (Or.inr hres))

lemma not_sep_all (h : Gate p) {η : ℝ} (hη : 0 < η) (b : ℕ)
    (hb : (b : ℝ) * (16384 * p.γ ^ 2) ≤ p.n * p.R ^ 2) :
    ∃ z : Instance p, ¬ Separates z.val ((step η z.val)^[b] 0) := by
  have hn := h.n64
  have hle : ∀ τ, τ ≤ b → (τ : ℝ) * (16384 * p.γ ^ 2) ≤ p.n * p.R ^ 2 := fun τ hτ =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hτ) (by have := h.γpos; positivity)) hb
  by_cases hcase : 64 ≤ η * ell p ^ 2 * ((qE p : ℝ) / p.n)
  · have hkn : 2 * qE p + jE p < p.n := by unfold jE qE; omega
    refine ⟨inst h (by have := (gate_facts h).2.2.2; omega) hkn, ?_⟩
    show ¬ Separates (data h (qE p) (jE p)) ((step η (data h (qE p) (jE p)))^[b] 0)
    rw [frozen_eq η _ b fun τ hτ => no_sep_E h hcase τ (hle τ hτ.le)]
    exact no_sep_E h hcase b hb
  · push Not at hcase
    have hkn : 2 * qF p + 0 < p.n := by unfold qF; omega
    refine ⟨inst h (by unfold qF; omega) hkn, ?_⟩
    show ¬ Separates (data h (qF p) 0) ((step η (data h (qF p) 0))^[b] 0)
    rw [frozen_eq η _ b fun τ hτ => no_sep_F h hη hcase τ (hle τ hτ.le)]
    exact no_sep_F h hη hcase b hb

noncomputable def detOracle (z : Data p) : Oracle (Point p) (Point p × Bool) where
  answer _ q _ := answer z q.2

lemma not_ae_const {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (z : Data p)
    (out : Ω → Point p) (w : Point p) (hout : ∀ ω, out ω = w) (hz : ¬ Separates z w) :
    ¬ ∀ᵐ ω ∂(P : Measure Ω), Separates z (out ω) := by
  intro hs
  have hne : (ae (P : Measure Ω)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨ω, hω⟩ := hs.exists
  exact hz (hout ω ▸ hω)

lemma fails_of_iterate {η : ℝ} (z : Instance p) (b : Fin 1 → ℕ)
    (hz : ¬ Separates z.val ((step η z.val)^[b 0] 0)) :
    ¬ spec.successful p z (fun seed : (gd p η).Seed × ((k : ℕ) → (detOracle z.val).Seed k) =>
        execute (detOracle z.val) (gd p η) b seed.1 seed.2)
      ⟨((gd p η).law : Measure _).prod ((detOracle z.val).law : Measure _), inferInstance⟩ := by
  have heq : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  apply not_ae_const _ z.val _ _ _ hz
  intro ω
  rw [heq]
  exact execute_eq z.val (detOracle z.val) (fun _ _ _ => rfl) (b 0) ω.1 ω.2

theorem nonConvergence :
    NonConvergence spec (fun p _ => ⌊(p.n : ℝ) * (p.R ^ 2 / p.γ ^ 2) / 16384⌋₊) := by
  intro p hv A hA b hb
  obtain ⟨hd, hn, hγ, hR, hγR⟩ := hv
  obtain ⟨η, hη, hA⟩ := hA
  change A = gd p η at hA
  subst hA
  have h : Gate p := ⟨hd, hn, hγ, hR, hγR⟩
  have hb0 := hb ⟨0, by show 0 < 1; norm_num⟩
  dsimp only at hb0
  have h1 : (b ⟨0, by show 0 < 1; norm_num⟩ : ℝ) ≤ (p.n : ℝ) * (p.R ^ 2 / p.γ ^ 2) / 16384 :=
    (Nat.le_floor_iff (by positivity)).1 hb0
  have hx : (b ⟨0, by show 0 < 1; norm_num⟩ : ℝ) * (16384 * p.γ ^ 2) ≤ p.n * p.R ^ 2 := by
    have e : (p.n : ℝ) * (p.R ^ 2 / p.γ ^ 2) / 16384 * (16384 * p.γ ^ 2) = p.n * p.R ^ 2 := by
      field_simp
    calc (b ⟨0, by show 0 < 1; norm_num⟩ : ℝ) * (16384 * p.γ ^ 2) ≤
          (p.n : ℝ) * (p.R ^ 2 / p.γ ^ 2) / 16384 * (16384 * p.γ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := e
  obtain ⟨z, hz⟩ := not_sep_all h hη _ hx
  exact ⟨z, detOracle z.val, fun _ _ _ => rfl, fails_of_iterate z b hz⟩

end LongTails.Proofs.SeparatorConstantStepInstance

import LongTails.Proofs.AgingChainField
import LongTails.Proofs.AgingChainWall
import LongTails.Proofs.AgingChainLip

open scoped BigOperators RealInnerProductSpace Topology

namespace LongTails.Proofs.AgingChainHard

open LongTails.Proofs.AgingChainField LongTails.Proofs.AgingChainWall LongTails.Proofs.AgingChainLip
open LongTails.Proofs.EllSmoothChain (Chain)
open LongTails.Proofs.EllSmoothHard (Space normSq_hasFDerivAt)
open LongTails.Proofs.AbcHardFunction (sel sel_apply sel_norm sel_opNorm sel_adjoint adjoint_norm)

variable {d n : ℕ} (R : ℝ)

noncomputable def vfield (π : Fin (n + 1) ↪ Fin d) (w : Space d) : Space d :=
  (sel π).adjoint (fgrad (sel π w))

noncomputable def wco (w : Space d) : ℝ := 32 / R * dVw (‖w‖ ^ 2 / R ^ 2)

noncomputable def bco (π : Fin (n + 1) ↪ Fin d) (w : Space d) : ℝ :=
  2 * dcutR R (‖w‖ ^ 2) * fC (sel π w) + wco R w

noncomputable def hval (π : Fin (n + 1) ↪ Fin d) (w : Space d) : ℝ :=
  cutR R (‖w‖ ^ 2) * fC (sel π w) + 16 * R * Vw (‖w‖ ^ 2 / R ^ 2)

noncomputable def hgrad (π : Fin (n + 1) ↪ Fin d) (w : Space d) : Space d :=
  cutR R (‖w‖ ^ 2) • vfield π w + bco R π w • w

lemma chainSel_hasFDerivAt (π : Fin (n + 1) ↪ Fin d) (w : Space d) :
    HasFDerivAt (fun x : Space d => fC (sel π x))
      ((InnerProductSpace.toDual ℝ (Chain n) (fgrad (sel π w))).comp (sel π)) w :=
  (fC_hasGradientAt (sel π w)).hasFDerivAt.comp w (sel π).hasFDerivAt

variable {R}

lemma hval_hasGradientAt (hR : 0 < R) (π : Fin (n + 1) ↪ Fin d) (w : Space d) :
    HasGradientAt (hval R π) (hgrad R π w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hc := (cutR_hasDerivAt R (‖w‖ ^ 2)).comp_hasFDerivAt w (normSq_hasFDerivAt w)
  have hF := chainSel_hasFDerivAt π w
  have hs : HasFDerivAt (fun x : Space d => ‖x‖ ^ 2 / R ^ 2)
      ((1 / R ^ 2) • (2 • innerSL ℝ w)) w := by
    have h0 := (normSq_hasFDerivAt w).const_mul (1 / R ^ 2)
    have e0 : (fun x : Space d => ‖x‖ ^ 2 / R ^ 2) = fun x => 1 / R ^ 2 * ‖x‖ ^ 2 := by
      funext x; ring
    rw [e0]
    exact h0
  have hw := ((Vw_hasDerivAt (‖w‖ ^ 2 / R ^ 2)).comp_hasFDerivAt w hs).const_mul (16 * R)
  have h := (hc.mul hF).add hw
  refine h.congr_fderiv ?_
  ext v
  simp only [hgrad, vfield, bco, wco, InnerProductSpace.toDual_apply_apply, inner_add_left,
    inner_smul_left, ContinuousLinearMap.adjoint_inner_left, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, RCLike.conj_to_real, nsmul_eq_mul, Nat.cast_ofNat, Function.comp_apply]
  field_simp
  ring

lemma vfield_inner (π : Fin (n + 1) ↪ Fin d) (w : Space d) :
    ⟪vfield π w, w⟫ = ⟪fgrad (sel π w), sel π w⟫ := by
  unfold vfield
  rw [ContinuousLinearMap.adjoint_inner_left]

lemma vfield_norm (π : Fin (n + 1) ↪ Fin d) (w : Space d) :
    ‖vfield π w‖ = ‖fgrad (sel π w)‖ := by
  apply le_antisymm (adjoint_norm π _)
  have h := sel_norm π ((sel π).adjoint (fgrad (sel π w)))
  rw [sel_adjoint] at h
  exact h

lemma wco_nonneg (hR : 0 < R) (w : Space d) : 0 ≤ wco R w := by
  unfold wco
  exact mul_nonneg (by positivity) (dVw_nonneg _)

lemma wco_zero (hR : 0 < R) {w : Space d} (hw : ‖w‖ ^ 2 ≤ R ^ 2) : wco R w = 0 := by
  unfold wco
  rw [dVw_of_le ((div_le_one (by positivity)).mpr hw)]
  ring

lemma hgrad_near (hR : 0 < R) (π : Fin (n + 1) ↪ Fin d) (w : Space d)
    (hw : ‖w‖ ^ 2 ≤ 4 * R ^ 2) : hgrad R π w = vfield π w + wco R w • w := by
  unfold hgrad bco
  rw [cutR_of_le hR hw, dcutR_of_le hR hw]
  simp

lemma hgrad_near_lower (hR : 0 < R) (π : Fin (n + 1) ↪ Fin d) (w : Space d)
    (hw : ‖w‖ ^ 2 ≤ 4 * R ^ 2) (hu : sel π w (Fin.last n) < 1 / 4) :
    gsq (n + 1) - (8 * (36 + (n : ℝ))) ^ 2 / R ^ 2 ≤ ‖hgrad R π w‖ ^ 2 := by
  rw [hgrad_near hR π w hw]
  set c := wco R w with hc
  have hc0 : 0 ≤ c := wco_nonneg hR w
  have h1 := fgrad_lower (sel π w) hu
  have h2 := fgrad_radial (sel π w)
  rw [← vfield_inner, ← vfield_norm] at *
  have hK : -(8 * (36 + (n : ℝ))) ≤ ⟪vfield π w, w⟫ := by linarith
  have e : ‖vfield π w + c • w‖ ^ 2 =
      ‖vfield π w‖ ^ 2 + 2 * c * ⟪vfield π w, w⟫ + c ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hc0]
    ring
  rw [e]
  have h3 : c ^ 2 * R ^ 2 ≤ c ^ 2 * ‖w‖ ^ 2 := by
    by_cases hwR : ‖w‖ ^ 2 ≤ R ^ 2
    · rw [hc, wco_zero hR hwR]; simp
    · push Not at hwR
      nlinarith [sq_nonneg c]
  have h4 : -((8 * (36 + (n : ℝ))) ^ 2 / R ^ 2) ≤ 2 * c * (-(8 * (36 + (n : ℝ)))) + c ^ 2 * R ^ 2 := by
    set q := 8 * (36 + (n : ℝ)) / R with hq
    have hK' : 8 * (36 + (n : ℝ)) = q * R := by rw [hq]; field_simp
    have e2 : (8 * (36 + (n : ℝ))) ^ 2 / R ^ 2 = q ^ 2 := by rw [hq]; field_simp
    rw [e2, hK']
    nlinarith [sq_nonneg (c * R - q)]
  nlinarith [mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ 2 * c)]

lemma sqrt_ratio (hR : 0 < R) (w : Space d) : Real.sqrt (‖w‖ ^ 2 / R ^ 2) = ‖w‖ / R := by
  rw [← div_pow, Real.sqrt_sq (div_nonneg (norm_nonneg w) hR.le)]

lemma bco_far (hR : 0 < R) (π : Fin (n + 1) ↪ Fin d) (w : Space d) (hw : 4 * R ^ 2 ≤ ‖w‖ ^ 2) :
    28 / 3 / ‖w‖ ≤ bco R π w := by
  have hwpos : 0 < ‖w‖ := by
    rcases eq_or_lt_of_le (norm_nonneg w) with h | h
    · rw [← h] at hw; nlinarith
    · exact h
  have ht : 4 ≤ ‖w‖ ^ 2 / R ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hfar := dVw_far ht
  rw [sqrt_ratio hR] at hfar
  have hwco : 16 / ‖w‖ ≤ wco R w := by
    unfold wco
    rw [div_le_iff₀ hwpos]
    have : 32 / R * dVw (‖w‖ ^ 2 / R ^ 2) * ‖w‖ = 32 * (dVw (‖w‖ ^ 2 / R ^ 2) * (‖w‖ / R)) := by
      field_simp
    rw [this]
    linarith
  have hcut : -(20 / 3 / ‖w‖) ≤ 2 * dcutR R (‖w‖ ^ 2) * fC (sel π w) := by
    rcases le_total (16 * R ^ 2) (‖w‖ ^ 2) with h16 | h16
    · rw [dcutR_of_ge hR h16]
      simp only [mul_zero, zero_mul, neg_nonpos]
      positivity
    · have hd := dcutR_nonpos hR (‖w‖ ^ 2)
      have ha := dcutR_abs hR (‖w‖ ^ 2)
      rw [abs_of_nonpos hd] at ha
      have hf : fC (sel π w) ≤ ‖w‖ := (fC_le _).trans (sel_norm π w)
      have h1 : dcutR R (‖w‖ ^ 2) * ‖w‖ ≤ dcutR R (‖w‖ ^ 2) * fC (sel π w) :=
        mul_le_mul_of_nonpos_left hf hd
      have h2 : -(5 / (24 * R ^ 2)) * ‖w‖ ≤ dcutR R (‖w‖ ^ 2) * ‖w‖ := by nlinarith
      have h3 : -(20 / 3 / ‖w‖) ≤ 2 * (-(5 / (24 * R ^ 2)) * ‖w‖) := by
        rw [neg_div', div_le_iff₀ hwpos]
        have : 2 * (-(5 / (24 * R ^ 2)) * ‖w‖) * ‖w‖ = -(5 / 12) * (‖w‖ ^ 2 / R ^ 2) := by
          field_simp; ring
        rw [this]
        have : ‖w‖ ^ 2 / R ^ 2 ≤ 16 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      linarith
  unfold bco
  have e : (28 : ℝ) / 3 / ‖w‖ = 16 / ‖w‖ - 20 / 3 / ‖w‖ := by ring
  rw [e]
  linarith

lemma hgrad_far_lower (hR : 0 < R) (hRK : 3 * (8 * (36 + (n : ℝ))) ≤ 8 * R)
    (π : Fin (n + 1) ↪ Fin d) (w : Space d) (hw : 4 * R ^ 2 ≤ ‖w‖ ^ 2) :
    8 ≤ ‖hgrad R π w‖ := by
  have hwpos : 0 < ‖w‖ := by
    rcases eq_or_lt_of_le (norm_nonneg w) with h | h
    · rw [← h] at hw; nlinarith
    · exact h
  have hw2 : 2 * R ≤ ‖w‖ := by nlinarith
  have hb := bco_far hR π w hw
  have h2 := fgrad_radial (sel π w)
  rw [← vfield_inner] at h2
  have hK : -(8 * (36 + (n : ℝ))) ≤ ⟪vfield π w, w⟫ := by linarith
  have hc0 := cutR_nonneg R (‖w‖ ^ 2)
  have hc1 := cutR_le_one R (‖w‖ ^ 2)
  have hin : ⟪hgrad R π w, w⟫ =
      cutR R (‖w‖ ^ 2) * ⟪vfield π w, w⟫ + bco R π w * ‖w‖ ^ 2 := by
    unfold hgrad
    rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp
  have hcutK : -(8 * (36 + (n : ℝ))) ≤ cutR R (‖w‖ ^ 2) * ⟪vfield π w, w⟫ := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases le_total 0 ⟪vfield π w, w⟫ with h | h
    · have := mul_nonneg hc0 h
      linarith
    · nlinarith
  have hbw : 28 / 3 * ‖w‖ ≤ bco R π w * ‖w‖ ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖w‖)
    have e : 28 / 3 / ‖w‖ * ‖w‖ ^ 2 = 28 / 3 * ‖w‖ := by field_simp
    linarith
  have hcs : ⟪hgrad R π w, w⟫ ≤ ‖hgrad R π w‖ * ‖w‖ := real_inner_le_norm _ _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h5 : 8 * ‖w‖ ≤ ‖hgrad R π w‖ * ‖w‖ := by nlinarith
  exact le_of_mul_le_mul_right h5 hwpos

lemma hval_zero_le (hR : 0 < R) (π : Fin (n + 1) ↪ Fin d) : hval R π (0 : Space d) ≤ 0 := by
  unfold hval
  have h0 : ‖(0 : Space d)‖ ^ 2 ≤ 4 * R ^ 2 := by simp; positivity
  rw [cutR_of_le hR h0]
  have hf := fC_le (sel π (0 : Space d))
  simp only [map_zero, norm_zero] at hf
  have hV : Vw (‖(0 : Space d)‖ ^ 2 / R ^ 2) = 0 := Vw_of_le (by simp)
  rw [hV]
  simp only [map_zero]
  linarith

lemma hval_ge (hR : 0 < R) (π : Fin (n + 1) ↪ Fin d) (w : Space d) :
    -(9 * ((n : ℝ) + 1)) ≤ hval R π w := by
  unfold hval
  have hc0 := cutR_nonneg R (‖w‖ ^ 2)
  have hc1 := cutR_le_one R (‖w‖ ^ 2)
  have hf := fC_ge (sel π w)
  have hV := Vw_nonneg (‖w‖ ^ 2 / R ^ 2)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : -(9 * ((n : ℝ) + 1)) ≤ cutR R (‖w‖ ^ 2) * fC (sel π w) := by
    rcases le_total 0 (fC (sel π w)) with h | h
    · have := mul_nonneg hc0 h; linarith
    · nlinarith
  have h2 : 0 ≤ 16 * R * Vw (‖w‖ ^ 2 / R ^ 2) := by positivity
  linarith

lemma wco_norm_le (hR : 0 < R) (w : Space d) : wco R w * ‖w‖ ≤ 28 := by
  unfold wco
  have h := dVw_sq_mul_le (t := ‖w‖ ^ 2 / R ^ 2) (by positivity)
  have hd := dVw_nonneg (‖w‖ ^ 2 / R ^ 2)
  have e : 32 / R * dVw (‖w‖ ^ 2 / R ^ 2) * ‖w‖ = 32 * (dVw (‖w‖ ^ 2 / R ^ 2) * (‖w‖ / R)) := by
    field_simp
  rw [e]
  have hx : 0 ≤ dVw (‖w‖ ^ 2 / R ^ 2) * (‖w‖ / R) :=
    mul_nonneg hd (div_nonneg (norm_nonneg w) hR.le)
  have hsq : (dVw (‖w‖ ^ 2 / R ^ 2) * (‖w‖ / R)) ^ 2 ≤ 3 / 4 := by
    have : (dVw (‖w‖ ^ 2 / R ^ 2) * (‖w‖ / R)) ^ 2 =
        dVw (‖w‖ ^ 2 / R ^ 2) ^ 2 * (‖w‖ ^ 2 / R ^ 2) := by ring
    rw [this]; exact h
  nlinarith

lemma cut_term_le (hR : 0 < R) (hR12 : 12 * ((n : ℝ) + 1) ≤ R) (π : Fin (n + 1) ↪ Fin d)
    (w : Space d) : |2 * dcutR R (‖w‖ ^ 2) * fC (sel π w)| * ‖w‖ ≤ 8 := by
  rcases le_total (16 * R ^ 2) (‖w‖ ^ 2) with h16 | h16
  · rw [dcutR_of_ge hR h16]; simp
  · have hw4 : ‖w‖ ≤ 4 * R := by
      have := norm_nonneg w
      nlinarith
    have ha := dcutR_abs hR (‖w‖ ^ 2)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hf : |fC (sel π w)| ≤ 9 * ((n : ℝ) + 1) + 4 * R := by
      rw [abs_le]
      have h1 := fC_ge (sel π w)
      have h2 := (fC_le (sel π w)).trans (sel_norm π w)
      constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3 : 2 * |dcutR R (‖w‖ ^ 2)| * |fC (sel π w)| * ‖w‖ ≤
        2 * (5 / (24 * R ^ 2)) * (9 * ((n : ℝ) + 1) + 4 * R) * (4 * R) := by
      have hA : 0 ≤ |dcutR R (‖w‖ ^ 2)| := abs_nonneg _
      have hB : 0 ≤ |fC (sel π w)| := abs_nonneg _
      have hC := norm_nonneg w
      have hD : (0 : ℝ) ≤ 5 / (24 * R ^ 2) := by positivity
      have h4 : |dcutR R (‖w‖ ^ 2)| * |fC (sel π w)| ≤
          5 / (24 * R ^ 2) * (9 * ((n : ℝ) + 1) + 4 * R) :=
        mul_le_mul ha hf hB hD
      have h5 : |dcutR R (‖w‖ ^ 2)| * |fC (sel π w)| * ‖w‖ ≤
          5 / (24 * R ^ 2) * (9 * ((n : ℝ) + 1) + 4 * R) * (4 * R) :=
        mul_le_mul h4 hw4 hC (by positivity)
      linarith
    refine h3.trans ?_
    have e : 2 * (5 / (24 * R ^ 2)) * (9 * ((n : ℝ) + 1) + 4 * R) * (4 * R) =
        15 * ((n : ℝ) + 1) / R + 20 / 3 := by
      field_simp; ring
    rw [e]
    have : 15 * ((n : ℝ) + 1) / R ≤ 5 / 4 := by
      rw [div_le_iff₀ hR]; linarith
    linarith

lemma hgrad_norm_le (hR : 0 < R) (hR12 : 12 * ((n : ℝ) + 1) ≤ R) (Gf : ℝ)
    (hGf : ∀ u : Chain n, ‖fgrad u‖ ≤ Gf) (π : Fin (n + 1) ↪ Fin d) (w : Space d) :
    ‖hgrad R π w‖ ≤ Gf + 36 := by
  unfold hgrad
  have hc0 := cutR_nonneg R (‖w‖ ^ 2)
  have hc1 := cutR_le_one R (‖w‖ ^ 2)
  have h1 : ‖cutR R (‖w‖ ^ 2) • vfield π w‖ ≤ Gf := by
    rw [norm_smul, Real.norm_of_nonneg hc0, vfield_norm]
    have := hGf (sel π w)
    nlinarith [norm_nonneg (fgrad (sel π w))]
  have h2 : ‖bco R π w • w‖ ≤ 36 := by
    rw [norm_smul, Real.norm_eq_abs]
    unfold bco
    have ha := abs_add_le (2 * dcutR R (‖w‖ ^ 2) * fC (sel π w)) (wco R w)
    rw [abs_of_nonneg (wco_nonneg hR w)] at ha
    have h3 := cut_term_le hR hR12 π w
    have h4 := wco_norm_le hR w
    nlinarith [norm_nonneg w]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end LongTails.Proofs.AgingChainHard

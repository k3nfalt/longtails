import LongTails.Proofs.AgingChainConstants

open scoped BigOperators Topology

namespace LongTails.Proofs.HolderLowerScale

section defs

variable (H ν Δ ε : ℝ)

noncomputable def Xq : ℝ := Δ * H ^ (1 / ν) / ε ^ ((1 + ν) / ν)

noncomputable def Pq : ℝ := 1 + Real.log (1 + Xq H ν Δ ε)

noncomputable def Dq : ℝ := 2 ^ (72 / ν) * Pq H ν Δ ε ^ (2 * (1 + ν) / ν)

noncomputable def Nq : ℕ := ⌊Xq H ν Δ ε / Dq H ν Δ ε⌋₊

noncomputable def rq : ℝ := 2 ^ 17 * ε * Pq H ν Δ ε ^ (3 / 2 : ℝ)

noncomputable def Mq : ℝ := 2 ^ 33 * Pq H ν Δ ε ^ ((1 + ν) / 2)

noncomputable def lamq : ℝ := (rq H ν Δ ε * Mq H ν Δ ε / H) ^ (1 / ν)

noncomputable def aq : ℝ := rq H ν Δ ε * lamq H ν Δ ε

end defs

section lemmas

variable {H ν Δ ε : ℝ} (hH : 0 < H) (hν : 0 < ν) (hν1 : ν ≤ 1) (hΔ : 0 ≤ Δ) (hε : 0 < ε)

include hH hΔ hε in
lemma Xq_nonneg : 0 ≤ Xq H ν Δ ε := by
  unfold Xq
  have h1 : 0 < H ^ (1 / ν) := Real.rpow_pos_of_pos hH _
  have h2 : 0 < ε ^ ((1 + ν) / ν) := Real.rpow_pos_of_pos hε _
  positivity

include hH hΔ hε in
lemma Pq_ge_one : 1 ≤ Pq H ν Δ ε := by
  unfold Pq
  have := Real.log_nonneg (by linarith [Xq_nonneg (ν := ν) hH hΔ hε] : (1 : ℝ) ≤ 1 + Xq H ν Δ ε)
  linarith

include hH hν hΔ hε in
lemma Dq_ge_one : 1 ≤ Dq H ν Δ ε := by
  unfold Dq
  have hP := Pq_ge_one (ν := ν) hH hΔ hε
  have h1 : (1 : ℝ) ≤ 2 ^ (72 / ν) := Real.one_le_rpow (by norm_num) (by positivity)
  have h2 : (1 : ℝ) ≤ Pq H ν Δ ε ^ (2 * (1 + ν) / ν) := Real.one_le_rpow hP (by positivity)
  nlinarith

include hH hν hΔ hε in
lemma Nq_mul_le : (Nq H ν Δ ε : ℝ) * Dq H ν Δ ε ≤ Xq H ν Δ ε := by
  have hD := Dq_ge_one hH hν hΔ hε
  have hX := Xq_nonneg (ν := ν) hH hΔ hε
  have h := Nat.floor_le (div_nonneg hX (by linarith) : 0 ≤ Xq H ν Δ ε / Dq H ν Δ ε)
  unfold Nq
  rwa [le_div_iff₀ (by linarith)] at h

include hH hν hΔ hε in
lemma Nq_le_X : (Nq H ν Δ ε : ℝ) ≤ Xq H ν Δ ε := by
  have h := Nq_mul_le hH hν hΔ hε
  have hD := Dq_ge_one hH hν hΔ hε
  have hN : (0 : ℝ) ≤ Nq H ν Δ ε := Nat.cast_nonneg _
  nlinarith

include hH hν hΔ hε in
lemma log_le_Pq {N : ℕ} (hN1 : 1 ≤ N) (hN : N ≤ Nq H ν Δ ε + 1) :
    1 + Real.log N ≤ Pq H ν Δ ε := by
  have h := Nq_le_X hH hν hΔ hε
  have hNr : (N : ℝ) ≤ (Nq H ν Δ ε : ℝ) + 1 := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN1
  unfold Pq
  have := Real.log_le_log hpos (by linarith : (N : ℝ) ≤ 1 + Xq H ν Δ ε)
  linarith

include hH hΔ hε in
lemma rq_pos : 0 < rq H ν Δ ε := by
  unfold rq
  have hP := Pq_ge_one (ν := ν) hH hΔ hε
  have : 0 < Pq H ν Δ ε ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  positivity

include hH hΔ hε in
lemma Mq_pos : 0 < Mq H ν Δ ε := by
  unfold Mq
  have hP := Pq_ge_one (ν := ν) hH hΔ hε
  have : 0 < Pq H ν Δ ε ^ ((1 + ν) / 2) := Real.rpow_pos_of_pos (by linarith) _
  positivity

include hH hΔ hε in
lemma lamq_pos : 0 < lamq H ν Δ ε := by
  unfold lamq
  have h1 := rq_pos (ν := ν) hH hΔ hε
  have h2 := Mq_pos (ν := ν) hH hΔ hε
  exact Real.rpow_pos_of_pos (by positivity) _

include hH hΔ hε in
lemma aq_pos : 0 < aq H ν Δ ε := by
  unfold aq
  exact mul_pos (rq_pos (ν := ν) hH hΔ hε) (lamq_pos (ν := ν) hH hΔ hε)

include hH hν hΔ hε in
lemma lamq_pow : lamq H ν Δ ε ^ ν = rq H ν Δ ε * Mq H ν Δ ε / H := by
  unfold lamq
  have h1 := rq_pos (ν := ν) hH hΔ hε
  have h2 := Mq_pos (ν := ν) hH hΔ hε
  rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hν.ne', Real.rpow_one]

lemma le_rpow_mul {a A B : ℝ} (ha : 0 ≤ a) (hA : a ≤ A) (hB : a ≤ B) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    a ≤ A ^ (1 - ν) * B ^ ν := by
  rcases eq_or_lt_of_le ha with h0 | hpos
  · rw [← h0]
    have h1 : 0 ≤ A ^ (1 - ν) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ B ^ ν := Real.rpow_nonneg (by linarith) _
    positivity
  · have e : a = a ^ (1 - ν) * a ^ ν := by
      rw [← Real.rpow_add hpos]; simp
    calc a = a ^ (1 - ν) * a ^ ν := e
      _ ≤ A ^ (1 - ν) * B ^ ν :=
          mul_le_mul (Real.rpow_le_rpow ha hA (by linarith)) (Real.rpow_le_rpow ha hB hν.le)
            (Real.rpow_nonneg ha _) (Real.rpow_nonneg (by linarith) _)

include hH hΔ hε hν hν1 in
lemma Mq_ge : (2 * (2 ^ 11 * Real.sqrt (Pq H ν Δ ε))) ^ (1 - ν) * (2 ^ 21 * Pq H ν Δ ε) ^ ν ≤
    Mq H ν Δ ε := by
  have hP := Pq_ge_one (ν := ν) hH hΔ hε
  have hP0 : 0 < Pq H ν Δ ε := by linarith
  set P := Pq H ν Δ ε with hPdef
  have hs : Real.sqrt P = P ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow P
  have e1 : (2 * (2 ^ 11 * Real.sqrt P)) ^ (1 - ν) =
      (2 ^ 12 : ℝ) ^ (1 - ν) * P ^ ((1 - ν) / 2) := by
    rw [hs, show (2 : ℝ) * (2 ^ 11 * P ^ (1 / 2 : ℝ)) = 2 ^ 12 * P ^ (1 / 2 : ℝ) by ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hP0.le _), ← Real.rpow_mul hP0.le]
    congr 2
    ring
  have e2 : (2 ^ 21 * P) ^ ν = (2 ^ 21 : ℝ) ^ ν * P ^ ν := Real.mul_rpow (by positivity) hP0.le
  have h1 : (2 ^ 12 : ℝ) ^ (1 - ν) ≤ 2 ^ 12 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2 ^ 12)
      (by linarith : 1 - ν ≤ 1)
    simpa using this
  have h2 : (2 ^ 21 : ℝ) ^ ν ≤ 2 ^ 21 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2 ^ 21) hν1
    simpa using this
  have e3 : P ^ ((1 - ν) / 2) * P ^ ν = P ^ ((1 + ν) / 2) := by
    rw [← Real.rpow_add hP0]
    congr 1
    ring
  unfold Mq
  rw [← hPdef, e1, e2]
  have hA : 0 ≤ P ^ ((1 - ν) / 2) := Real.rpow_nonneg hP0.le _
  have hB : 0 ≤ P ^ ν := Real.rpow_nonneg hP0.le _
  have h3 : 0 < (2 ^ 12 : ℝ) ^ (1 - ν) := Real.rpow_pos_of_pos (by positivity) _
  have h4 : 0 < (2 ^ 21 : ℝ) ^ ν := Real.rpow_pos_of_pos (by positivity) _
  calc (2 ^ 12 : ℝ) ^ (1 - ν) * P ^ ((1 - ν) / 2) * ((2 ^ 21 : ℝ) ^ ν * P ^ ν)
      = ((2 ^ 12 : ℝ) ^ (1 - ν) * (2 ^ 21 : ℝ) ^ ν) * (P ^ ((1 - ν) / 2) * P ^ ν) := by ring
    _ ≤ (2 ^ 12 * 2 ^ 21) * (P ^ ((1 - ν) / 2) * P ^ ν) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hA hB)
        exact mul_le_mul h1 h2 h4.le (by positivity)
    _ = 2 ^ 33 * P ^ ((1 + ν) / 2) := by rw [e3]; norm_num

include hH hν1 hΔ hε in
lemma scale_core :
    (18 * rq H ν Δ ε) ^ ν * rq H ν Δ ε * Mq H ν Δ ε ≤
      2 ^ 72 * Pq H ν Δ ε ^ (2 * (1 + ν)) * ε ^ (1 + ν) := by
  have hP := Pq_ge_one (ν := ν) hH hΔ hε
  have hP0 : 0 < Pq H ν Δ ε := by linarith
  have hr := rq_pos (ν := ν) hH hΔ hε
  set P := Pq H ν Δ ε with hPdef
  set r := rq H ν Δ ε with hrdef
  have h18 : (18 : ℝ) ^ ν ≤ 18 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 18) hν1
    simpa using this
  have e1 : (18 * r) ^ ν = (18 : ℝ) ^ ν * r ^ ν := Real.mul_rpow (by norm_num) hr.le
  have e2 : r ^ ν * r = r ^ (1 + ν) := by
    rw [Real.rpow_add hr, Real.rpow_one]; ring
  have hp32 : 0 < P ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP0 _
  have e3 : r ^ (1 + ν) = (2 ^ 17 : ℝ) ^ (1 + ν) * ε ^ (1 + ν) * P ^ (3 / 2 * (1 + ν)) := by
    rw [hrdef]
    unfold rq
    rw [← hPdef, Real.mul_rpow (by positivity) hp32.le, Real.mul_rpow (by positivity) hε.le,
      ← Real.rpow_mul hP0.le]
  have h217 : (2 ^ 17 : ℝ) ^ (1 + ν) ≤ 2 ^ 34 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2 ^ 17)
      (by linarith : 1 + ν ≤ 2)
    have e : ((2 : ℝ) ^ 17) ^ (2 : ℝ) = 2 ^ 34 := by
      rw [Real.rpow_two]; norm_num
    rw [e] at this
    exact this
  have e4 : P ^ (3 / 2 * (1 + ν)) * P ^ ((1 + ν) / 2) = P ^ (2 * (1 + ν)) := by
    rw [← Real.rpow_add hP0]
    congr 1
    ring
  have hεp : 0 < ε ^ (1 + ν) := Real.rpow_pos_of_pos hε _
  have hPp : 0 < P ^ (2 * (1 + ν)) := Real.rpow_pos_of_pos hP0 _
  have h18p : 0 < (18 : ℝ) ^ ν := Real.rpow_pos_of_pos (by norm_num) _
  have h217p : 0 < (2 ^ 17 : ℝ) ^ (1 + ν) := Real.rpow_pos_of_pos (by positivity) _
  unfold Mq
  rw [← hPdef]
  calc (18 * r) ^ ν * r * (2 ^ 33 * P ^ ((1 + ν) / 2))
      = (18 : ℝ) ^ ν * (r ^ ν * r) * (2 ^ 33 * P ^ ((1 + ν) / 2)) := by rw [e1]; ring
    _ = (18 : ℝ) ^ ν * ((2 ^ 17 : ℝ) ^ (1 + ν) * ε ^ (1 + ν) * P ^ (3 / 2 * (1 + ν))) *
          (2 ^ 33 * P ^ ((1 + ν) / 2)) := by rw [e2, e3]
    _ = ((18 : ℝ) ^ ν * (2 ^ 17 : ℝ) ^ (1 + ν)) * 2 ^ 33 *
          (P ^ (3 / 2 * (1 + ν)) * P ^ ((1 + ν) / 2)) * ε ^ (1 + ν) := by ring
    _ = ((18 : ℝ) ^ ν * (2 ^ 17 : ℝ) ^ (1 + ν)) * 2 ^ 33 * P ^ (2 * (1 + ν)) * ε ^ (1 + ν) := by
        rw [e4]
    _ ≤ (18 * 2 ^ 34) * 2 ^ 33 * P ^ (2 * (1 + ν)) * ε ^ (1 + ν) := by
        apply mul_le_mul_of_nonneg_right _ hεp.le
        apply mul_le_mul_of_nonneg_right _ hPp.le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul h18 h217 h217p.le (by norm_num)
    _ ≤ 2 ^ 72 * P ^ (2 * (1 + ν)) * ε ^ (1 + ν) := by
        apply mul_le_mul_of_nonneg_right _ hεp.le
        apply mul_le_mul_of_nonneg_right _ hPp.le
        norm_num

include hH hν hν1 hΔ hε in
lemma gap_core : 18 * aq H ν Δ ε * H ^ (1 / ν) ≤ Dq H ν Δ ε * ε ^ ((1 + ν) / ν) := by
  have hP := Pq_ge_one (ν := ν) hH hΔ hε
  have hP0 : 0 < Pq H ν Δ ε := by linarith
  have hr := rq_pos (ν := ν) hH hΔ hε
  have hM := Mq_pos (ν := ν) hH hΔ hε
  have hcore := scale_core hH hν1 hΔ hε
  have hinv : 0 ≤ 1 / ν := by positivity
  have hY0 : 0 ≤ (18 * rq H ν Δ ε) ^ ν * rq H ν Δ ε * Mq H ν Δ ε := by
    have : 0 ≤ (18 * rq H ν Δ ε) ^ ν := Real.rpow_nonneg (by positivity) _
    positivity
  have hmono := Real.rpow_le_rpow hY0 hcore hinv
  have eL : ((18 * rq H ν Δ ε) ^ ν * rq H ν Δ ε * Mq H ν Δ ε) ^ (1 / ν) =
      18 * aq H ν Δ ε * H ^ (1 / ν) := by
    have h18r : 0 ≤ 18 * rq H ν Δ ε := by positivity
    rw [mul_assoc, Real.mul_rpow (Real.rpow_nonneg h18r _) (by positivity),
      ← Real.rpow_mul h18r, mul_one_div, div_self hν.ne', Real.rpow_one]
    unfold aq lamq
    rw [Real.div_rpow (by positivity) hH.le]
    have hHp : 0 < H ^ (1 / ν) := Real.rpow_pos_of_pos hH _
    field_simp
  have eR : (2 ^ 72 * Pq H ν Δ ε ^ (2 * (1 + ν)) * ε ^ (1 + ν)) ^ (1 / ν) =
      Dq H ν Δ ε * ε ^ ((1 + ν) / ν) := by
    have hPp : 0 ≤ Pq H ν Δ ε ^ (2 * (1 + ν)) := Real.rpow_nonneg hP0.le _
    have hεp : 0 ≤ ε ^ (1 + ν) := Real.rpow_nonneg hε.le _
    rw [Real.mul_rpow (by positivity) hεp, Real.mul_rpow (by positivity) hPp,
      ← Real.rpow_mul hP0.le, ← Real.rpow_mul hε.le]
    unfold Dq
    have e72 : ((2 : ℝ) ^ 72) ^ (1 / ν) = 2 ^ (72 / ν) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    rw [e72]
    congr 2
    · congr 1; ring
    · ring
  rw [eL, eR] at hmono
  exact hmono

include hH hν hν1 hΔ hε in
lemma gap_final : 18 * aq H ν Δ ε * (Nq H ν Δ ε : ℝ) ≤ Δ := by
  have hD := Dq_ge_one hH hν hΔ hε
  have ha := aq_pos (ν := ν) hH hΔ hε
  have hN := Nq_mul_le hH hν hΔ hε
  have hcore := gap_core hH hν hν1 hΔ hε
  have hHp : 0 < H ^ (1 / ν) := Real.rpow_pos_of_pos hH _
  have hεp : 0 < ε ^ ((1 + ν) / ν) := Real.rpow_pos_of_pos hε _
  have hX : Xq H ν Δ ε * ε ^ ((1 + ν) / ν) = Δ * H ^ (1 / ν) := by
    unfold Xq; field_simp
  have h1 : 18 * aq H ν Δ ε * (Nq H ν Δ ε : ℝ) * (Dq H ν Δ ε * ε ^ ((1 + ν) / ν)) ≤
      18 * aq H ν Δ ε * (Δ * H ^ (1 / ν)) := by
    have h2 : (Nq H ν Δ ε : ℝ) * Dq H ν Δ ε * ε ^ ((1 + ν) / ν) ≤ Δ * H ^ (1 / ν) := by
      rw [← hX]
      exact mul_le_mul_of_nonneg_right hN hεp.le
    have h3 : (0 : ℝ) ≤ 18 * aq H ν Δ ε := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have h4 : 18 * aq H ν Δ ε * (Δ * H ^ (1 / ν)) ≤ Δ * (Dq H ν Δ ε * ε ^ ((1 + ν) / ν)) := by
    nlinarith [mul_le_mul_of_nonneg_left hcore hΔ]
  have hpos : 0 < Dq H ν Δ ε * ε ^ ((1 + ν) / ν) := by positivity
  have h5 := h1.trans h4
  exact le_of_mul_le_mul_right h5 hpos

end lemmas

end LongTails.Proofs.HolderLowerScale

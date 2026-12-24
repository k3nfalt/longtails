import LongTails.Proofs.SeparableLogisticSGDSlowDrift

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSGDPingPong

open LongTails.Proofs.SeparableLogisticSGDSlowDrift

section Count

variable {d : ℕ} {ι : Type*} (η : ℝ) (z : ι → EuclideanSpace ℝ (Fin d)) (idx : ℕ → ι)

noncomputable def stepMass (t : ℕ) : ℝ :=
  η * Real.sigmoid (-⟪iterate η z idx t, z (idx t)⟫)

lemma iterate_succ_inner (u : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ⟪iterate η z idx (t + 1), u⟫ = ⟪iterate η z idx t, u⟫ + stepMass η z idx t * ⟪z (idx t), u⟫ := by
  simp [iterate, stepMass, inner_add_left, real_inner_smul_left]

noncomputable def count (S : Set ι) [DecidablePred (· ∈ S)] (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun s => idx s ∈ S).card

end Count

lemma sigmoid_neg_le_exp (u : ℝ) : Real.sigmoid (-u) ≤ Real.exp (-u) := by
  rw [Real.sigmoid_def, neg_neg, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos u) (by linarith)

lemma pp_step_pos {α η X Y m θ : ℝ} (hm : 0 < m) (hαη : α * η = 2 * m)
    (hθ : θ = 2 * m * Real.exp (-(m / 2))) (hX0 : 0 ≤ X) (hX : X ≤ m / 4)
    (hYl : 3 * m / 4 ≤ Y) (hYu : Y ≤ 5 * m / 4) (hθm : θ ≤ m / 4) :
    |(|Y + α * (η * Real.sigmoid (-(X + Y)))|) - m| ≤ |Y - m| + θ ∧
    |(|Y - α * (η * Real.sigmoid (-(X - Y)))|) - m| ≤ |Y - m| + θ := by
  have hexp : ∀ u, m / 2 ≤ u → 2 * m * Real.sigmoid (-u) ≤ θ := by
    intro u hu
    have h1 := sigmoid_neg_le_exp u
    have h2 : Real.exp (-u) ≤ Real.exp (-(m / 2)) := Real.exp_le_exp.2 (by linarith)
    rw [hθ]
    nlinarith
  constructor
  · have hq := hexp (X + Y) (by linarith)
    have hq0 : 0 ≤ 2 * m * Real.sigmoid (-(X + Y)) := by
      have := (Real.sigmoid_pos (-(X + Y))).le
      positivity
    have he : α * (η * Real.sigmoid (-(X + Y))) = 2 * m * Real.sigmoid (-(X + Y)) := by
      rw [← mul_assoc, hαη]
    rw [he, abs_of_nonneg (show 0 ≤ Y + 2 * m * Real.sigmoid (-(X + Y)) by linarith)]
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Y - m)]
    · linarith [le_abs_self (Y - m)]
  · have hs : Real.sigmoid (-(X - Y)) = 1 - Real.sigmoid (-(Y - X)) := by
      rw [← Real.sigmoid_neg, neg_neg, neg_sub]
    have hq := hexp (Y - X) (by linarith)
    have hq0 : 0 ≤ 2 * m * Real.sigmoid (-(Y - X)) := by
      have := (Real.sigmoid_pos (-(Y - X))).le
      positivity
    have he : Y - α * (η * Real.sigmoid (-(X - Y))) =
        -(2 * m - Y - 2 * m * Real.sigmoid (-(Y - X))) := by
      rw [← mul_assoc, hαη, hs]; ring
    rw [he, abs_neg,
      abs_of_nonneg (show 0 ≤ 2 * m - Y - 2 * m * Real.sigmoid (-(Y - X)) by linarith)]
    rw [abs_le]
    constructor
    · linarith [le_abs_self (Y - m)]
    · linarith [neg_abs_le (Y - m)]

lemma pp_step {α η X Y m θ : ℝ} (hm : 0 < m) (hαη : α * η = 2 * m)
    (hθ : θ = 2 * m * Real.exp (-(m / 2))) (hX0 : 0 ≤ X) (hX : X ≤ m / 4)
    (hYl : 3 * m / 4 ≤ |Y|) (hYu : |Y| ≤ 5 * m / 4) (hθm : θ ≤ m / 4) :
    |(|Y + α * (η * Real.sigmoid (-(X + Y)))|) - m| ≤ |(|Y|) - m| + θ ∧
    |(|Y - α * (η * Real.sigmoid (-(X - Y)))|) - m| ≤ |(|Y|) - m| + θ := by
  rcases le_total 0 Y with hY | hY
  · rw [abs_of_nonneg hY] at hYl hYu ⊢
    exact pp_step_pos hm hαη hθ hX0 hX hYl hYu hθm
  · rw [abs_of_nonpos hY] at hYl hYu ⊢
    obtain ⟨ha, hb⟩ := pp_step_pos hm hαη hθ hX0 hX hYl hYu hθm
    constructor
    · have he : Y + α * (η * Real.sigmoid (-(X + Y))) =
          -(-Y - α * (η * Real.sigmoid (-(X - -Y)))) := by
        rw [sub_neg_eq_add]; ring
      rw [he, abs_neg]; exact hb
    · have he : Y - α * (η * Real.sigmoid (-(X - Y))) =
          -(-Y + α * (η * Real.sigmoid (-(X + -Y)))) := by
        rw [← sub_eq_add_neg]; ring
      rw [he, abs_neg]; exact ha

lemma pp_inv_step {α β η m θ P Q c : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hη : 0 < η)
    (hm : m = α * η / 2) (hθ : θ = 2 * m * Real.exp (-(m / 2))) (hc1 : 1 ≤ c)
    (h1 : β * η * (c + 1) ≤ m / 4) (h2 : (c + 1) * θ ≤ m / 4)
    (hX0 : 0 ≤ P + Q) (hX : (P + Q) / 2 ≤ β * η * c)
    (hdev : |(|(P - Q) / 2|) - m| ≤ (c - 1) * θ) :
    (0 ≤ (P + η * Real.sigmoid (-P) * (α + β)) + (Q + η * Real.sigmoid (-P) * (β - α)) ∧
      ((P + η * Real.sigmoid (-P) * (α + β)) + (Q + η * Real.sigmoid (-P) * (β - α))) / 2 ≤
        β * η * (c + 1) ∧
      |(|((P + η * Real.sigmoid (-P) * (α + β)) - (Q + η * Real.sigmoid (-P) * (β - α))) / 2|)
        - m| ≤ (c + 1 - 1) * θ) ∧
    (0 ≤ (P + η * Real.sigmoid (-Q) * (β - α)) + (Q + η * Real.sigmoid (-Q) * (α + β)) ∧
      ((P + η * Real.sigmoid (-Q) * (β - α)) + (Q + η * Real.sigmoid (-Q) * (α + β))) / 2 ≤
        β * η * (c + 1) ∧
      |(|((P + η * Real.sigmoid (-Q) * (β - α)) - (Q + η * Real.sigmoid (-Q) * (α + β))) / 2|)
        - m| ≤ (c + 1 - 1) * θ) := by
  have hmpos : 0 < m := by rw [hm]; positivity
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hαη : α * η = 2 * m := by rw [hm]; ring
  have hβη : 0 ≤ β * η := by positivity
  have hθm : θ ≤ m / 4 := by nlinarith
  have hdev4 : |(|(P - Q) / 2|) - m| ≤ m / 4 := by nlinarith
  obtain ⟨hl, hu⟩ := abs_le.1 hdev4
  have hXm : (P + Q) / 2 ≤ m / 4 := by nlinarith
  obtain ⟨hsa, hsb⟩ := pp_step (α := α) (η := η) (X := (P + Q) / 2) (Y := (P - Q) / 2)
    hmpos hαη hθ (by linarith) hXm (by linarith) (by linarith) hθm
  rw [show (P + Q) / 2 + (P - Q) / 2 = P by ring] at hsa
  rw [show (P + Q) / 2 - (P - Q) / 2 = Q by ring] at hsb
  have hpP0 : 0 ≤ η * Real.sigmoid (-P) := mul_nonneg hη.le (Real.sigmoid_pos _).le
  have hpP1 : η * Real.sigmoid (-P) ≤ η := by nlinarith [Real.sigmoid_le_one (-P)]
  have hpQ0 : 0 ≤ η * Real.sigmoid (-Q) := mul_nonneg hη.le (Real.sigmoid_pos _).le
  have hpQ1 : η * Real.sigmoid (-Q) ≤ η := by nlinarith [Real.sigmoid_le_one (-Q)]
  refine ⟨⟨by nlinarith, by nlinarith, ?_⟩, ⟨by nlinarith, by nlinarith, ?_⟩⟩
  · rw [show ((P + η * Real.sigmoid (-P) * (α + β)) - (Q + η * Real.sigmoid (-P) * (β - α))) / 2 =
      (P - Q) / 2 + α * (η * Real.sigmoid (-P)) by ring]
    linarith
  · rw [show ((P + η * Real.sigmoid (-Q) * (β - α)) - (Q + η * Real.sigmoid (-Q) * (α + β))) / 2 =
      (P - Q) / 2 - α * (η * Real.sigmoid (-Q)) by ring]
    linarith

lemma pp_inv_first {α β η m θ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hη : 0 < η)
    (hm : m = α * η / 2) :
    (0 ≤ (0 + η * Real.sigmoid (-0) * (α + β)) + (0 + η * Real.sigmoid (-0) * (β - α)) ∧
      ((0 + η * Real.sigmoid (-0) * (α + β)) + (0 + η * Real.sigmoid (-0) * (β - α))) / 2 ≤
        β * η * (0 + 1) ∧
      |(|((0 + η * Real.sigmoid (-0) * (α + β)) - (0 + η * Real.sigmoid (-0) * (β - α))) / 2|)
        - m| ≤ ((0 : ℝ) + 1 - 1) * θ) ∧
    (0 ≤ (0 + η * Real.sigmoid (-0) * (β - α)) + (0 + η * Real.sigmoid (-0) * (α + β)) ∧
      ((0 + η * Real.sigmoid (-0) * (β - α)) + (0 + η * Real.sigmoid (-0) * (α + β))) / 2 ≤
        β * η * (0 + 1) ∧
      |(|((0 + η * Real.sigmoid (-0) * (β - α)) - (0 + η * Real.sigmoid (-0) * (α + β))) / 2|)
        - m| ≤ ((0 : ℝ) + 1 - 1) * θ) := by
  have hmpos : 0 < m := by rw [hm]; positivity
  have hβη : 0 ≤ β * η := by positivity
  rw [neg_zero, Real.sigmoid_zero]
  refine ⟨⟨by nlinarith, by nlinarith, ?_⟩, ⟨by nlinarith, by nlinarith, ?_⟩⟩
  · rw [show ((0 + η * 2⁻¹ * (α + β)) - (0 + η * 2⁻¹ * (β - α))) / 2 = m by rw [hm]; ring,
      abs_of_pos hmpos]
    simp
  · rw [show ((0 + η * 2⁻¹ * (β - α)) - (0 + η * 2⁻¹ * (α + β))) / 2 = -m by
      rw [hm]; ring, abs_neg, abs_of_pos hmpos]
    simp

section Vector

variable {d : ℕ} {ι : Type*} (η : ℝ) (z : ι → EuclideanSpace ℝ (Fin d)) (idx : ℕ → ι)

lemma count_succ (S : Set ι) [DecidablePred (· ∈ S)] (t : ℕ) :
    count idx S (t + 1) = count idx S t + if idx t ∈ S then 1 else 0 := by
  unfold count
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

variable {η z}

lemma pp_invariant {S : Set ι} [DecidablePred (· ∈ S)] {a b : EuclideanSpace ℝ (Fin d)}
    {α β m θ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hη : 0 < η) (hm : m = α * η / 2)
    (hθ : θ = 2 * m * Real.exp (-(m / 2)))
    (haa : ⟪a, a⟫ = α + β) (hbb : ⟪b, b⟫ = α + β) (hab : ⟪a, b⟫ = β - α)
    (hz : ∀ k, (k ∈ S → z k = a ∨ z k = b) ∧ (k ∉ S → ⟪z k, a⟫ = 0 ∧ ⟪z k, b⟫ = 0)) (t : ℕ)
    (h1 : β * η * count idx S t ≤ m / 4) (h2 : count idx S t * θ ≤ m / 4) :
    (count idx S t = 0 ∧ ⟪iterate η z idx t, a⟫ = 0 ∧ ⟪iterate η z idx t, b⟫ = 0) ∨
    (1 ≤ count idx S t ∧ 0 ≤ ⟪iterate η z idx t, a⟫ + ⟪iterate η z idx t, b⟫ ∧
      (⟪iterate η z idx t, a⟫ + ⟪iterate η z idx t, b⟫) / 2 ≤ β * η * count idx S t ∧
      |(|(⟪iterate η z idx t, a⟫ - ⟪iterate η z idx t, b⟫) / 2|) - m| ≤
        ((count idx S t : ℝ) - 1) * θ) := by
  have hθ0 : 0 ≤ θ := by
    have hmpos : 0 < m := by rw [hm]; positivity
    rw [hθ]; positivity
  have hba : ⟪b, a⟫ = β - α := by rw [real_inner_comm]; exact hab
  induction t with
  | zero => left; simp [count, iterate]
  | succ t ih =>
    have hc := count_succ idx S t
    have eP := iterate_succ_inner η z idx a t
    have eQ := iterate_succ_inner η z idx b t
    by_cases hS : idx t ∈ S
    · rw [ite_eq_left hS] at hc
      have hcR : (count idx S (t + 1) : ℝ) = count idx S t + 1 := by rw [hc]; push_cast; ring
      rw [hcR] at h1 h2 ⊢
      have hc0 : (0 : ℝ) ≤ count idx S t := Nat.cast_nonneg _
      have hβη : 0 ≤ β * η := by positivity
      have ih' := ih (by nlinarith) (by nlinarith)
      right
      refine ⟨by omega, ?_⟩
      rcases ih' with ⟨hj, hP, hQ⟩ | ⟨hj, hX0, hX, hdev⟩
      · have hjR : (count idx S t : ℝ) = 0 := by exact_mod_cast hj
        obtain ⟨fa, fb⟩ := pp_inv_first (θ := θ) hα hβ hη hm
        rcases (hz (idx t)).1 hS with hza | hzb
        · have hp : stepMass η z idx t = η * Real.sigmoid (-0) := by
            unfold stepMass; rw [hza, hP]
          rw [eP, eQ, hza, haa, hab, hP, hQ, hp, hjR]
          exact fa
        · have hp : stepMass η z idx t = η * Real.sigmoid (-0) := by
            unfold stepMass; rw [hzb, hQ]
          rw [eP, eQ, hzb, hba, hbb, hP, hQ, hp, hjR]
          exact fb
      · have hj1 : (1 : ℝ) ≤ count idx S t := by exact_mod_cast hj
        obtain ⟨fa, fb⟩ := pp_inv_step hα hβ hη hm hθ hj1 h1 h2 hX0 hX hdev
        rcases (hz (idx t)).1 hS with hza | hzb
        · have hp : stepMass η z idx t = η * Real.sigmoid (-⟪iterate η z idx t, a⟫) := by
            unfold stepMass; rw [hza]
          rw [eP, eQ, hza, haa, hab, hp]
          exact fa
        · have hp : stepMass η z idx t = η * Real.sigmoid (-⟪iterate η z idx t, b⟫) := by
            unfold stepMass; rw [hzb]
          rw [eP, eQ, hzb, hba, hbb, hp]
          exact fb
    · rw [ite_eq_right hS, add_zero] at hc
      rw [hc] at h1 h2 ⊢
      rw [eP, eQ, ((hz (idx t)).2 hS).1, ((hz (idx t)).2 hS).2, mul_zero, add_zero, add_zero]
      exact ih h1 h2

lemma pp_misclassified {S : Set ι} [DecidablePred (· ∈ S)] {a b : EuclideanSpace ℝ (Fin d)}
    {α β m θ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hη : 0 < η) (hm : m = α * η / 2)
    (hθ : θ = 2 * m * Real.exp (-(m / 2)))
    (haa : ⟪a, a⟫ = α + β) (hbb : ⟪b, b⟫ = α + β) (hab : ⟪a, b⟫ = β - α)
    (hz : ∀ k, (k ∈ S → z k = a ∨ z k = b) ∧ (k ∉ S → ⟪z k, a⟫ = 0 ∧ ⟪z k, b⟫ = 0)) (t : ℕ)
    (h1 : β * η * count idx S t ≤ m / 4) (h2 : count idx S t * θ ≤ m / 4) :
    ⟪iterate η z idx t, a⟫ ≤ 0 ∨ ⟪iterate η z idx t, b⟫ ≤ 0 := by
  have hmpos : 0 < m := by rw [hm]; positivity
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hinv := pp_invariant idx hα hβ hη hm hθ haa hbb hab hz t h1 h2
  generalize ⟪iterate η z idx t, a⟫ = P at hinv ⊢
  generalize ⟪iterate η z idx t, b⟫ = Q at hinv ⊢
  generalize (count idx S t : ℝ) = c at hinv h1 h2
  rcases hinv with ⟨-, hP, -⟩ | ⟨-, -, hX, hdev⟩
  · exact Or.inl hP.le
  · have hdev4 : |(|(P - Q) / 2|) - m| ≤ m / 4 := by nlinarith
    obtain ⟨hl, -⟩ := abs_le.1 hdev4
    rcases le_total 0 ((P - Q) / 2) with hY | hY
    · rw [abs_of_nonneg hY] at hl
      right; linarith
    · rw [abs_of_nonpos hY] at hl
      left; linarith

end Vector

end LongTails.Proofs.SeparableLogisticSGDPingPong

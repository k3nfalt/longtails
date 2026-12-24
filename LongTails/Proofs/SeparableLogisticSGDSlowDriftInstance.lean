import LongTails.Proofs.SeparableLogisticSGDExecution

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSGDSlowDriftInstance

open LongTails.Setups.SeparableLogisticLossSGD

lemma radius_of_witness {p : Params} (D : Data p) {R : ℝ} (h : ∀ i, ‖D.x i‖ ≤ R)
    (i : Fin p.n) (hi : R ≤ ‖D.x i‖) : radius D = R := by
  apply le_antisymm (ciSup_le h)
  exact hi.trans (le_ciSup (Finite.bddAbove_range (fun j => ‖D.x j‖)) i)

lemma margin_of_witness {p : Params} (D : Data p) (u : Point p) {g : ℝ} (hu : ‖u‖ = 1)
    (hsep : ∀ i, g ≤ ⟪u, signed D i⟫) (j : Fin p.n) (hj : signed D j = g • u)
    (hg : 0 ≤ g) : margin D = g := by
  let low := fun w : {w : Point p // ‖w‖ = 1} => ⨅ i, ⟪w.val, signed D i⟫
  have bound (w : {w : Point p // ‖w‖ = 1}) : low w ≤ g := by
    have hs : low w ≤ ⟪w.val, signed D j⟫ :=
      ciInf_le (Finite.bddBelow_range (fun k => ⟪w.val, signed D k⟫)) j
    rw [hj, real_inner_smul_right] at hs
    have hle := real_inner_le_norm w.val u
    rw [w.property, hu, one_mul] at hle
    nlinarith [mul_le_mul_of_nonneg_left hle hg]
  have hbd : BddAbove (Set.range low) := ⟨g, by rintro _ ⟨w, rfl⟩; exact bound w⟩
  have : Nonempty {w : Point p // ‖w‖ = 1} := ⟨⟨u, hu⟩⟩
  exact le_antisymm (ciSup_le bound) ((le_ciInf hsep).trans (le_ciSup hbd ⟨u, hu⟩))

variable (p : Params) (hd : 2 ≤ (p.d : ℕ)) (hn : 2 ≤ (p.n : ℕ))

def i0 : Fin p.d := ⟨0, by omega⟩
def i1 : Fin p.d := ⟨1, by omega⟩
def j0 : Fin p.n := ⟨0, by omega⟩

noncomputable def drift : Data p where
  x i := if (i : ℕ) = 0 then
      p.γ • EuclideanSpace.single (i0 p hd) 1 +
        Real.sqrt (p.R ^ 2 - p.γ ^ 2) • EuclideanSpace.single (i1 p hd) 1
    else p.γ • EuclideanSpace.single (i0 p hd) 1
  positive _ := true

lemma i0_ne_i1 : i0 p hd ≠ i1 p hd := by
  simp [i0, i1, Fin.ext_iff]

variable {p hd}

lemma drift_coord (i : Fin p.n) (j : Fin p.d) :
    signed (drift p hd) i j =
      (if j = i0 p hd then p.γ else 0) +
        (if (i : ℕ) = 0 ∧ j = i1 p hd then Real.sqrt (p.R ^ 2 - p.γ ^ 2) else 0) := by
  have h01 := i0_ne_i1 p hd
  dsimp only [signed, drift]
  rw [ite_eq_left rfl]
  by_cases hi : (i : ℕ) = 0
  · rw [ite_eq_left hi]
    simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
      smul_eq_mul, hi, true_and]
    by_cases hj0 : j = i0 p hd
    · subst hj0; simp [h01]
    · by_cases hj1 : j = i1 p hd
      · subst hj1; simp [Ne.symm h01]
      · simp [hj0, hj1]
  · rw [ite_eq_right hi]
    simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, hi,
      false_and, ite_false, add_zero]
    split_ifs <;> simp

lemma drift_coord0 (i : Fin p.n) : signed (drift p hd) i (i0 p hd) = p.γ := by
  rw [drift_coord]; simp [i0_ne_i1 p hd]

lemma drift_coord1_nonneg (i : Fin p.n) : 0 ≤ signed (drift p hd) i (i1 p hd) := by
  rw [drift_coord]
  simp only [Ne.symm (i0_ne_i1 p hd), ite_false, zero_add]
  split_ifs <;> simp [Real.sqrt_nonneg]

lemma drift_coord_other (i : Fin p.n) (j : Fin p.d) (h0 : j ≠ i0 p hd) (h1 : j ≠ i1 p hd) :
    signed (drift p hd) i j = 0 := by
  rw [drift_coord]; simp [h0, h1]

lemma drift_signed (i : Fin p.n) : signed (drift p hd) i = (drift p hd).x i := by
  simp [signed, drift]

lemma drift_norm_sq (hγR : p.γ ≤ p.R) (hγ : 0 ≤ p.γ) (i : Fin p.n) :
    ‖(drift p hd).x i‖ ^ 2 = p.γ ^ 2 + (if (i : ℕ) = 0 then p.R ^ 2 - p.γ ^ 2 else 0) := by
  rw [← drift_signed, EuclideanSpace.norm_sq_eq, Fintype.sum_eq_add (i0 p hd) (i1 p hd) (i0_ne_i1 p hd)]
  · rw [drift_coord0]
    rw [drift_coord]
    by_cases hi : (i : ℕ) = 0
    · simp [hi, Ne.symm (i0_ne_i1 p hd), Real.sq_sqrt (show 0 ≤ p.R ^ 2 - p.γ ^ 2 by nlinarith)]
    · simp [hi, Ne.symm (i0_ne_i1 p hd)]
  · intro j hj
    rw [drift_coord_other i j hj.1 hj.2]; simp

lemma drift_radius (hγR : p.γ ≤ p.R) (hγ : 0 ≤ p.γ) (hn : 2 ≤ (p.n : ℕ)) :
    radius (drift p hd) = p.R := by
  have hR : 0 ≤ p.R := hγ.trans hγR
  have hnorm (i : Fin p.n) : ‖(drift p hd).x i‖ ≤ p.R := by
    have h := drift_norm_sq (hd := hd) hγR hγ i
    have : ‖(drift p hd).x i‖ ^ 2 ≤ p.R ^ 2 := by
      rw [h]; split_ifs <;> nlinarith
    nlinarith [norm_nonneg ((drift p hd).x i)]
  refine radius_of_witness _ hnorm ⟨0, by omega⟩ ?_
  have h := drift_norm_sq (hd := hd) hγR hγ ⟨0, by omega⟩
  simp only [ite_true, add_sub_cancel] at h
  nlinarith [norm_nonneg ((drift p hd).x ⟨0, by omega⟩)]

lemma drift_margin (hγ : 0 ≤ p.γ) (hn : 2 ≤ (p.n : ℕ)) :
    margin (drift p hd) = p.γ := by
  have hu : ‖(EuclideanSpace.single (i0 p hd) (1 : ℝ) : Point p)‖ = 1 := by simp
  refine margin_of_witness _ _ hu ?_ ⟨1, by omega⟩ ?_ hγ
  · intro i
    rw [EuclideanSpace.inner_single_left, drift_coord0]; simp
  · rw [drift_signed]
    simp [drift]

lemma drift_inner_other (w : Point p) (i : Fin p.n) (hi : (i : ℕ) ≠ 0) :
    ⟪w, signed (drift p hd) i⟫ = p.γ * w (i0 p hd) := by
  rw [drift_signed]
  dsimp only [drift]
  rw [ite_eq_right hi, real_inner_smul_right, EuclideanSpace.inner_single_right]
  simp

lemma drift_loss_ge (hn : 2 ≤ (p.n : ℕ)) (w : Point p) :
    Real.log (1 + Real.exp (-(p.γ * w (i0 p hd)))) / 2 ≤ loss (drift p hd) w := by
  have hnpos : (0 : ℝ) < p.n := by exact_mod_cast p.n.pos
  have hterm (i : Fin p.n) : 0 ≤ Real.log (1 + Real.exp (-⟪w, signed (drift p hd) i⟫)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-⟪w, signed (drift p hd) i⟫)])
  set c := Real.log (1 + Real.exp (-(p.γ * w (i0 p hd))))
  have hc : 0 ≤ c := Real.log_nonneg (by linarith [Real.exp_pos (-(p.γ * w (i0 p hd)))])
  have hsum : ((p.n : ℝ) - 1) * c ≤ ∑ i, Real.log (1 + Real.exp (-⟪w, signed (drift p hd) i⟫)) := by
    let j : Fin p.n := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j, Real.log (1 + Real.exp (-⟪w, signed (drift p hd) i⟫)) =
        ((p.n : ℝ) - 1) * c := by
      rw [Finset.sum_congr rfl (g := fun _ => c)]
      · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [Nat.cast_sub (by omega)]; simp
      · intro i hi
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        have : (i : ℕ) ≠ 0 := fun h => hij (Fin.ext h)
        rw [drift_inner_other w i this]
    rw [hrest]; linarith [hterm j]
  unfold loss
  rw [le_div_iff₀ hnpos]
  have hn2 : (2 : ℝ) ≤ p.n := by exact_mod_cast hn
  nlinarith

lemma drift_execute_loss_ge (hn : 2 ≤ (p.n : ℕ)) (hγ : 0 < p.γ) {η : ℝ} (hη : 0 ≤ η)
    (hηγ : η * p.γ ^ 2 ≤ 1) (O : Oracle (Point p) (Point p)) (index : (k : ℕ) → O.Seed k → Fin p.n)
    (hO : ∀ history q seed,
      O.answer history q seed = exampleGradient (drift p hd) (index history.length seed) q.2)
    (K : ℕ) (ξ : (k : ℕ) → O.Seed k) :
    1 / (4 * (1 + Real.exp 1 * (η * p.γ ^ 2) * K)) ≤
      loss (drift p hd) (execute O (sgd p η) (fun _ => K) () ξ) := by
  rw [LongTails.Proofs.SeparableLogisticSGDExecution.execute_sgd_eq_iterate p (drift p hd) η O index hO K ξ]
  have h1 := drift_loss_ge (hd := hd) hn
    (LongTails.Proofs.SeparableLogisticSGDSlowDrift.iterate η (signed (drift p hd))
      (fun k => index k (ξ k)) K)
  have h2 := LongTails.Proofs.SeparableLogisticSGDSlowDrift.iterate_log_loss_ge
    (i0 := i0 p hd) (i1 := i1 p hd) (z := signed (drift p hd)) (fun k => index k (ξ k))
    (i0_ne_i1 p hd) (fun k j h0 h1 => drift_coord_other k j h0 h1) hγ hη hηγ
    drift_coord0 drift_coord1_nonneg K
  have hpos : 0 < 1 + Real.exp 1 * (η * p.γ ^ 2) * K := by
    have := Real.exp_pos 1; positivity
  calc 1 / (4 * (1 + Real.exp 1 * (η * p.γ ^ 2) * K))
      = (1 / (2 * (1 + Real.exp 1 * (η * p.γ ^ 2) * K))) / 2 := by field_simp; ring
    _ ≤ _ := by linarith

end LongTails.Proofs.SeparableLogisticSGDSlowDriftInstance

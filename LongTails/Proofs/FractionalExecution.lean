import LongTails.Proofs.FractionalAccuracy
import LongTails.Proofs.FractionalTuning
import LongTails.Proofs.ExecutionHistory

noncomputable section

open Finset Matrix OracleTemplate LongTails.Algorithms.Fractional
  LongTails.Setups.RelativeMonotoneEquations

namespace LongTails.Proofs.Fractional

variable {P : Params} {n : ℕ} {p η b : ℝ} {F : Point P → Point P}

def Consistent (F : Point P → Point P) (p η : ℝ) (s : Transcript P n) (k : ℕ) :=
  ∀ i : Fin n, i.val < k →
    (s i).1 = point (triangle p n) η s i ∧
    ‖(s i).2 - F (s i).1‖ ≤ P.α * ‖(s i).2‖

lemma point_update (s : Transcript P n) (i j : Fin n) (hij : i ≤ j)
    (v : Point P × Point P) :
    point (triangle p n) η (Function.update s j v) i = point (triangle p n) η s i := by
  unfold point past
  congr 1
  apply sum_congr rfl
  intro k _
  by_cases hk : k < i
  · simp [hk, shifted, Function.update_of_ne (ne_of_lt (hk.trans_le hij))]
  simp [hk]

lemma add_reply (hv : spec.valid P) (s : Transcript P n) (k : Fin n)
    (hs : Consistent F p η s k.val) (r : Point P)
    (hr : ‖r - F (point (triangle p n) η s k)‖ ≤ P.α * ‖F (point (triangle p n) η s k)‖) :
    Consistent F p η (Function.update s k
      (point (triangle p n) η s k, rescale P.α r)) (k.val + 1) := by
  intro i hi
  have hik : i ≤ k := Nat.le_of_lt_succ hi
  rw [point_update _ _ _ hik]
  rcases hik.eq_or_lt with he | hl
  · subst i
    rw [Function.update_self]
    exact ⟨rfl, rescale_error hv.2.2.1 hv.2.2.2.1 hr⟩
  rw [Function.update_of_ne hl.ne]
  exact hs i hl

lemma execution (hv : spec.valid P) (O : Oracle (Point P) (Point P))
    (hO : spec.admissible P F O) (ξ : (k : ℕ) → O.Seed k) (p η : ℝ) (n : ℕ) :
    ∃ s : Transcript P n, Consistent F p η s n ∧
      execute O (algorithm P n p η) (fun _ => n) () ξ = output s := by
  let A := algorithm P n p η
  let state := fun k => executeIndexedState O A () ξ k
  have h (k : ℕ) (hk : k ≤ n) :
      ∃ s : Transcript P n, (state k).1 = (k, s) ∧ Consistent F p η s k := by
    induction k with
    | zero => exact ⟨0, rfl, fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨s, hs, hc⟩ := ih (by omega)
      let i : Fin n := ⟨k, hk⟩
      let x := point (triangle p n) η s i
      let r := O.answer (state k).2 (0, x) (ξ (state k).2.length)
      refine ⟨_, ?_, add_reply hv s i hc r (hO.2.2.2 _ _ _)⟩
      have hnext : (state (k + 1)).1 =
          A.update (state k).1 (O.answer (state k).2 (A.query (state k).1)
            (ξ (state k).2.length)) := rfl
      rw [hnext, hs]
      simp only [A, algorithm, show k < n from hk, ↓reduceDIte]
      rfl
  obtain ⟨s, hs, hc⟩ := h n le_rfl
  refine ⟨s, hc, ?_⟩
  unfold OracleTemplate.execute
  refine (congrArg Prod.fst (executeWithTrace_eq_executeIndexedState O A n () ξ)).trans ?_
  change A.output (state n).1 = _
  rw [hs]
  rfl

lemma matrix_run (hp : 0 < p) (hp' : p < 1) (s : Transcript P n)
    (hs : Consistent F p η s n) :
    mix (triangle p n) (fun i => weight (triangle p n) i • shifted η s i) =
      fun i => (-η) • (weight (triangle p n) i • (s i).2) := by
  funext i
  let A := triangle p n
  let w := weight A
  have hw : w i ≠ 0 := (weight_pos (tri_unit p n) (gram_neg hp hp') i).ne'
  have he : mix A (fun j => w j • shifted η s j) i =
      past A η s i + w i • shifted η s i := by
    rw [show w i • shifted η s i =
        ∑ j : Fin n, if i = j then w j • shifted η s j else 0 by simp]
    unfold past
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy j i with h | rfl | h
    · simp [w, h, h.ne']
    · simp [A, w]
    · have hzero : A i j = 0 := tri_lower p n (show i < j from h)
      simp [hzero, h.ne]
  change mix A _ i = (-η) • (w i • (s i).2)
  rw [he, shifted, (hs i i.isLt).1]
  change past A η s i + w i • (-(w i)⁻¹ • past A η s i - η • (s i).2) = _
  rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hw, neg_one_smul, smul_comm (w i) η]
  module

lemma certified (hv : spec.valid P) (ht : Tuning P p b η n)
    (O : Oracle (Point P) (Point P)) (hO : spec.admissible P F O)
    (ξ : (k : ℕ) → O.Seed k) :
    ‖F (execute O (algorithm P n p η) (fun _ => n) () ξ)‖ ≤ P.ε := by
  obtain ⟨s, hs, hout⟩ := execution hv O hO ξ p η n
  obtain ⟨hm, hl, ⟨z, hz, hr⟩, _⟩ := hO
  let h := fun i => (s i).2
  let H := fun i => weight (triangle p n) i • h i
  have he (i : Fin n) : ‖h i - F (shifted η s i)‖ ≤ (P.α + b / 2) * ‖h i‖ :=
    shifted_error hl ht.step ht.step_eq (hs i i.isLt).2
  have hg := trajectory_bound hm hz ht.positive ht.below hv.2.2.1 ht.margin
    ht.step ht.angle ht.cap (shifted η s) h he (matrix_run ht.positive ht.below s hs)
  have ht' : η * (b / 2) * (∑ i, ‖H i‖ ^ 2) ≤ 2 * P.R * ∑ i, ‖H i‖ :=
    le_trans hg (mul_le_mul_of_nonneg_right (by gcongr)
      (sum_nonneg fun _ _ => norm_nonneg _))
  have hs' : 4 * P.L * (η * (b / 2)) = b ^ 2 := by
    linear_combination 2 * b * ht.step_eq
  have hh := minimum_rate (P := P) ht.positive ht.below ht.calls
    (mul_pos ht.step (half_pos ht.margin)) ht.margin hv.1 hv.2.1 hs' ht.accuracy h ht'
  rw [hout, output, dite_eq_left ht.calls]
  let m := univ.exists_min_image (fun i => ‖h i‖) (show (univ : Finset (Fin n)).Nonempty from
    ⟨⟨0, ht.calls⟩, mem_univ _⟩)
  let j := Classical.choose m
  have hm' := hh j (fun i => (Classical.choose_spec m).2 i (mem_univ i))
  have he' := (hs j j.isLt).2
  have hup := norm_sub_norm_le (F (s j).1) (h j)
  rw [norm_sub_rev] at hup
  change ‖F (s j).1‖ ≤ P.ε
  change ‖h j - F (s j).1‖ ≤ P.α * ‖h j‖ at he'
  linarith only [hm', he', hup, mul_le_mul_of_nonneg_right hv.2.2.2.1.le (norm_nonneg (h j))]

lemma initial (hv : spec.valid P) (h : P.L * P.R ≤ P.ε)
    (O : Oracle (Point P) (Point P)) (hO : spec.admissible P F O)
    (p η : ℝ) (ξ : (k : ℕ) → O.Seed k) :
    ‖F (execute O (algorithm P 0 p η) (fun _ => 0) () ξ)‖ ≤ P.ε := by
  obtain ⟨s, _, hs⟩ := execution hv O hO ξ p η 0
  obtain ⟨z, hz, hr⟩ := hO.2.2.1
  have hl := hO.2.1 0 z
  rw [hz, sub_zero, zero_sub, norm_neg] at hl
  rw [hs, output, dite_eq_right (by omega)]
  exact hl.trans ((mul_le_mul_of_nonneg_left hr hv.1.le).trans h)

end LongTails.Proofs.Fractional

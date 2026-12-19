import LongTails.Proofs.PooledFeedbackFilter

open OracleTemplate
open LongTails.Setups.PooledErrorFeedback LongTails.Algorithms.PooledErrorFeedback

namespace LongTails.Proofs.PooledFeedback

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def walk (L : ℝ) (m : ℕ) (g : E → E) (r : List E → E)
    (w : State E × List E) (j : ℕ) : State E × List E :=
  (step g r (method L m))^[j] w

def error (m : ℕ) (r : List E → E) (w : State E × List E) : E :=
  (2 * (m : ℝ))⁻¹ • (w.1.total + r w.2 - w.1.prev)

def ready (w : State E × List E) : Prop := w.1.count = 0

lemma endpoint_congr {m : ℕ} {S T : ℕ → E} (h : ∀ i < 2 * m, S i = T i) :
    endpoint m S = endpoint m T := by
  unfold endpoint
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [h _ (by omega), h (2*i+1) (by omega)]

lemma block {m : ℕ} (hm : 0 < m) (L : ℝ) (g : E → E) (r : List E → E)
    (w : State E × List E) (hw : ready w) :
    let v := walk L m g r w (2*m)
    ready v ∧ v.2.length = w.2.length + 2*m ∧
    v.1.s = advance L w.1.s (g (center w.1.s) + error m r w - error m r v) ∧
    4 * (m : ℝ) ^ 3 * ‖error m r v‖ ^ 2 ≤ 10 * (energy r v.2 - energy r w.2) := by
  let W := walk L m g r w
  let y := center w.1.s
  let G := g y
  let H (j : ℕ) := List.replicate j y ++ w.2
  let T := w.1.total + r w.2
  let V (j : ℕ) := T + (j : ℝ) • G - r (H j)
  let S (i : ℕ) := V (i+1)
  let R (i : ℕ) := r (H (i+1))
  have eq (j : ℕ) : W (j+1) =
      let u := W j
      let x := center u.1.s
      (update L m u.1 (g x + r u.2 - r (x :: u.2)), x :: u.2) := by
    unfold W walk
    exact Function.iterate_succ_apply' (step g r (method L m)) j w
  have hh (j : ℕ) : H (j+1) = y :: H j := by simp [H, List.replicate_succ]
  have hv (j : ℕ) : V j + (G + r (H j) - r (y :: H j)) = V (j+1) := by
    unfold V
    rw [hh, Nat.cast_succ, add_smul, one_smul]
    abel
  have fill (j : ℕ) (F : ℕ → E) (h : ∀ i < j, F i = S i) :
      ∀ i < j+1, Function.update F j (V (j+1)) i = S i := by
    intro i hi
    by_cases he : i = j
    · subst i; exact Function.update_self ..
    rw [Function.update_of_ne he]
    exact h i (by omega)
  have partialRun (j : ℕ) (hj : j < 2*m) :
      (W j).1.s = w.1.s ∧ (W j).1.prev = w.1.prev ∧ (W j).1.total = V j ∧
      (W j).1.count = j ∧ (W j).2 = H j ∧ ∀ i < j, (W j).1.sums i = S i := by
    induction j with
    | zero =>
      change w.1.s = _ ∧ w.1.prev = _ ∧ w.1.total = V 0 ∧ w.1.count = 0 ∧
        w.2 = H 0 ∧ ∀ i < 0, w.1.sums i = S i
      simp [V, T, H, show w.1.count = 0 from hw]
    | succ j ih =>
      obtain ⟨hs,hp,ht,hc,hx,hf⟩ := ih (by omega)
      rw [eq]
      simp only [update, hs, hp, ht, hc, hx, ite_eq_right (ne_of_lt hj)]
      rw [hv, hh]
      exact ⟨trivial, trivial, rfl, trivial, rfl, fill j _ hf⟩
  have last :
      W (2*m) = (fresh (advance L w.1.s
        ((2 * (m : ℝ))⁻¹ • (endpoint m S - w.1.prev))) (endpoint m S) (V (2*m)), H (2*m)) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2*m ≠ 0)
    obtain ⟨hs,hp,ht,hc,hx,hf⟩ := partialRun j (by omega)
    rw [hj, eq]
    simp only [update, hs, hp, ht, hc, hx, ite_eq_left hj.symm]
    rw [hv, hh, endpoint_congr (m := m) (T := S) (by rw [hj]; exact fill j _ hf)]
  have he : endpoint m S = T + (2 * (m : ℝ)) • G - endpoint m R := by
    apply endpoint_affine hm
    intro i _
    simp only [S, V, R, Nat.cast_succ]
  have herr : error m r (W (2*m)) = (2 * (m : ℝ))⁻¹ • endpoint m R := by
    rw [last]
    simp only [error, fresh, V, he, Nat.cast_mul, Nat.cast_ofNat]
    module
  have henergy (j : ℕ) :
      energy r (H j) = energy r w.2 + ∑ i ∈ Finset.range j, ‖R i‖ ^ 2 := by
    induction j with
    | zero => simp [H]
    | succ j ih =>
      rw [hh, energy, ih, Finset.sum_range_succ, ← add_assoc]
      simp only [R, hh]
  dsimp only
  change ready (W (2*m)) ∧ _
  constructor
  · rw [last]; rfl
  constructor
  · change (W (2*m)).2.length = _
    rw [last]
    simp [H, Nat.add_comm]
  constructor
  · change (W (2*m)).1.s = advance L w.1.s (G + error m r w - error m r (W (2*m)))
    rw [herr, last]
    simp only [fresh, he]
    congr 1
    rw [show error m r w = (2 * (m : ℝ))⁻¹ • (T - w.1.prev) from rfl]
    rw [smul_sub, smul_sub, smul_sub, smul_add, inv_smul_smul₀ (by positivity : 2 * (m : ℝ) ≠ 0)]
    abel
  · change 4 * (m : ℝ) ^ 3 * ‖error m r (W (2*m))‖ ^ 2 ≤
      10 * (energy r (W (2*m)).2 - _)
    rw [herr, last, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 * (m : ℝ))⁻¹)]
    simp only [henergy, add_sub_cancel_left]
    have ha := endpoint_energy hm R
    convert ha using 1
    field_simp
    ring

end

end LongTails.Proofs.PooledFeedback

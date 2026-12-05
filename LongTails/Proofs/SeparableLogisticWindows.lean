import LongTails.Proofs.SeparableLogisticCoverage

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open LongTails.Proofs.SeparableLogisticCounting
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticWindows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma window_limit (x : ι → E) {B θ γ m : ℝ} (u : E) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hu : ‖u‖ = 1) (hsep : ∀ i, γ ≤ ⟪u, x i⟫) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hB : 0 < B) (hθ : 0 < θ) (hm : 0 < m) {s l K T : ℕ} (hend : s+l ≤ T)
    (hfeas : ∀ t < l, ∀ i, 0 ≤ ⟪point x B (s+t), x i⟫)
    (hmass : ∀ t < T, m ≤ ∑ i, weight x B t i)
    (hsize : (Fintype.card ι : ℝ)*θ ≤ γ^2*m/8) (htau : 1 / (B*θ) ≤ γ^2*m/4)
    (hghost : total x B T * ((Fintype.card ι : ℝ) * T * θ) ≤ γ^2*m^2/4)
    (hgrowth : total x B T < (1+γ^2/2)^K*m)
    {A : Finset ι} {r : ℕ} (hcard : A.card = r+1) (hconf : confined (touch x B θ) A s l) :
    l < 2*(K+1)^r := by
  let f := fun t => touch x B θ (s+t)
  have hone (C : Finset ι) (a : ℕ) (hC : C.card = 1) (ha : a+2 ≤ l) :
      ¬ confined f C a 2 := by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hC
    intro h
    apply no_singleton x u i (s+a) hx hu (hsep i) hγ hγ' hm hB hθ hsize htau
      (hfeas a (by omega) i) (hmass _ (by omega)) (hmass _ (by omega))
    exact ⟨by simpa [f] using h 0 (by omega), by simpa [f, Nat.add_assoc] using h 1 (by omega)⟩
  have hmiss (C : Finset ι) (a w : ℕ) (hw : 0 < w) (ha : a+(K+1)*w ≤ l)
      (hconf' : confined f C a ((K+1)*w)) (_ : 2 ≤ C.card) :
      ∃ k < K+1, ∃ i ∈ C, ∀ j < w, i ∉ f (a+k*w+j) := by
    have hP : 0 < (K+1)*w := Nat.mul_pos (by omega) hw
    have hC (t : ℕ) (hat : s+a ≤ t) (ht : t < s+a+(K+1)*w) :
        touch x B θ t ⊆ C := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hat
      simpa [f, Nat.add_assoc] using hconf' j (by omega)
    have he := missing_block x u hx hu hsep hγ hB hθ hm (s := s+a) (l := w)
      (K := K) (T := T) hw (by omega) C (hfeas a (by omega)) hC
      (hmass _ (by omega)) htau hghost hgrowth
    simpa [f, Nat.add_assoc] using he
  by_contra! hn
  apply interval_count f l (K+1) (by omega) hone hmiss r A 0 hcard (by simpa using hn)
  intro t ht
  simpa [f] using hconf t (by omega)

omit [DecidableEq ι] in
lemma positive_row [Nonempty ι] (x : ι → E) {B γ : ℝ} (u : E) (hu : ‖u‖ = 1)
    (hsep : ∀ i, γ ≤ ⟪u, x i⟫) (hγ : 0 < γ) {t : ℕ} (ht : 0 < t) :
    ∃ i, γ^2*(Fintype.card ι : ℝ)/2 ≤ ⟪point x B t, x i⟫ := by
  have hS : (Fintype.card ι : ℝ)/2 ≤ total x B t := by
    have h := total_mono x B (show 1 ≤ t by omega)
    rw [show 1 = 0+1 by decide, total_succ] at h
    simpa [point, total, coeff, weight, div_eq_mul_inv] using h
  have hp : 0 < total x B t := lt_of_lt_of_le (by positivity) hS
  have hnorm := SeparableLogisticMass.displacement_lower x (coeff x B t) hu (coeff_nonneg x B t) hsep
  rw [← point_eq] at hnorm
  have hsq := pow_le_pow_left₀ (mul_nonneg hγ.le hp.le) hnorm 2
  have he : (∑ i, coeff x B t i * ⟪point x B t, x i⟫) = ‖point x B t‖^2 := by
    calc
      _ = ⟪point x B t, ∑ i, coeff x B t i • x i⟫ := by simp [inner_sum, real_inner_smul_right]
      _ = _ := by rw [← point_eq, real_inner_self_eq_norm_sq]
  by_contra! hn
  have hw (i : ι) : 0 < coeff x B t i := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simpa [coeff, weight, Finset.sum_range_succ] using add_pos_of_nonneg_of_pos
      (coeff_nonneg x B t i) (Real.sigmoid_pos (-(B * ⟪point x B t, x i⟫)))
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι))
    (fun i _ => mul_lt_mul_of_pos_left (hn i) (hw i))
  rw [he, ← Finset.sum_mul] at hsum
  change _ < total x B t * _ at hsum
  nlinarith [mul_le_mul_of_nonneg_right hS (mul_nonneg (sq_nonneg γ) hp.le)]

end LongTails.Proofs.SeparableLogisticWindows

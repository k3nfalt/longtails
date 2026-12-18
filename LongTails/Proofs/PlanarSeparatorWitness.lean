import LongTails.Proofs.PlanarSeparatorOrbit
import LongTails.Proofs.PlanarSeparatorShortPoint
import LongTails.Setups.PlanarTunedSeparatorGD

open LongTails.Setups.TunedSeparatorGD
open LongTails.Proofs.PlanarSeparatorRows LongTails.Proofs.PlanarSeparatorOrbit
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PlanarSeparatorWitness

lemma frozen_agrees {p : Params} (D : Data p) (η : ℝ) (t : ℕ)
    (h : ∀ j < t, ¬ Separates D ((rawStep D η)^[j] 0)) :
    (TunedSeparatorGDUpper.step η D)^[t] 0 = (rawStep D η)^[t] 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj => h j (by omega)),
      TunedSeparatorGDUpper.step_of_not (h t (by omega)), Function.iterate_succ_apply']
    rfl

lemma oscillating_instance (p : Params) (hd : (p.d : ℕ) = 2) (hn : 128 ≤ (p.n : ℕ))
    (hg : 0 < p.γ) (hR : 8*p.γ ≤ p.R) (η : ℝ) (hη : 0 < η) (hs : 384 ≤ η*p.R^2) :
    ∃ D : Instance p, ∀ t : ℕ, (t : ℝ) ≤ (p.R/p.γ)^2/1024 →
      ¬ Separates D.val ((TunedSeparatorGDUpper.step η D.val)^[t] 0) := by
  classical
  obtain ⟨k,r,hk,hsum,hm,hmr⟩ := balanced_counts _ hn
  let index : Groups k r ≃ Fin p.n := Fintype.equivOfCardEq (by simp [Groups]; omega)
  let e : Fin 2 ↪ Fin p.d := Fin.castLEEmb hd.ge
  let b := Real.sqrt (p.R^2-p.γ^2)/2
  let m := (k : ℝ)/p.n
  let α := (r : ℝ)/p.n
  have hR' : 0 < p.R := by linarith
  have hgR : 64*p.γ^2 ≤ p.R^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 8*p.γ) hR 2]
  have hb0 : 0 < b := by dsimp [b]; positivity [show 0 < p.R^2-p.γ^2 by nlinarith]
  have hbsq : 4*b^2 = p.R^2-p.γ^2 := by
    dsimp [b]; nlinarith [Real.sq_sqrt (show 0 ≤ p.R^2-p.γ^2 by nlinarith)]
  have harea : 5/48*p.R^2 ≤ m*b^2 := by
    change 7/16 ≤ m at hm
    nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg b)]
  have hκ : 40 ≤ η*m*b^2 := by
    nlinarith [mul_le_mul_of_nonneg_left harea hη.le]
  let D := rows index e p.γ (2*b) b
  have hmg : margin D = p.γ := margin_rows index e hk hg.le (by positivity) hb0
  have hrad : radius D = p.R := radius_rows index e hk hR' hb0.le (by linarith) (by nlinarith)
  refine ⟨⟨D,hmg,hrad⟩,?_⟩
  intro t ht
  have hbad (j : ℕ) (hj : j ≤ t) : ¬ Separates D ((rawStep D η)^[j] 0) := by
    have htime := (Nat.cast_le.mpr hj : (j : ℝ) ≤ t).trans ht
    have hwin : 96*j*p.γ^2 ≤ m*b^2 := by
      have hmul := mul_le_mul_of_nonneg_right htime (sq_nonneg p.γ)
      have eq : (p.R/p.γ)^2/1024*p.γ^2 = p.R^2/1024 := by field_simp
      rw [eq] at hmul
      nlinarith [sq_nonneg p.R]
    have hα : 0 ≤ α := by dsimp [α]; positivity
    have hsign := unbalanced_score (m := m) (α := α) hg hb0 (by dsimp [m]; linarith) hα hmr hη hκ j hwin
    rw [show D = rows index e p.γ (2*b) b from rfl,actual_path]
    intro hsep
    have h1 := hsep (index (.inl ⟨0,hk⟩))
    have h2 := hsep (index (.inr (.inl ⟨0,hk⟩)))
    simp only [rows,data_at,row,Sum.elim_inl,Sum.elim_inr,inner_plane,mul_neg] at h1 h2
    dsimp only at hsign
    rcases hsign with h|h
    · exact (not_lt_of_ge h) h1
    · exact (not_lt_of_ge h) (by simpa only [sub_eq_add_neg] using h2)
  change ¬ Separates D ((TunedSeparatorGDUpper.step η D)^[t] 0)
  rw [frozen_agrees D η t (fun j hj => hbad j hj.le)]
  exact hbad t le_rfl

lemma small_horizon {p : Params} {η : ℝ} (g : PlanarSeparatorTwoCluster.Gate p η)
    (hn : 128 ≤ (p.n : ℕ)) (hs : η*p.R^2 ≤ 384) :
    (p.R/p.γ)^2/1024 ≤ PlanarSeparatorTwoCluster.horizon p η := by
  have hη := g.ηpos
  have hg := g.γpos
  have hn' : 128 ≤ (p.n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < p.n := by linarith
  have hθ : η*p.R^2/p.n ≤ 3 := by rw [div_le_iff₀ hn0]; linarith
  have he : Real.exp 4 ≤ (11/4 : ℝ)^4 := by
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 4
  have hlog : 4 ≤ Real.log (((p.n : ℝ)-3)/2) := by
    apply (Real.le_log_iff_exp_le (by linarith)).2
    linarith
  unfold PlanarSeparatorTwoCluster.horizon PlanarSeparatorTwoCluster.θ PlanarSeparatorTwoCluster.hgt
  rw [le_div_iff₀ (by positivity)]
  have eq : (p.R/p.γ)^2/1024 * (16*η*p.γ^2) = η*p.R^2/64 := by field_simp; ring
  rw [eq]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ Real.log (((p.n : ℝ)-3)/2)-η*p.R^2/p.n by linarith) hn0.le]

lemma hard_instance (p : Params) (hd : (p.d : ℕ) = 2) (hn : 128 ≤ (p.n : ℕ))
    (hg : 0 < p.γ) (hR : 8*p.γ ≤ p.R) (η : ℝ) (hη : 0 < η) (t : ℕ)
    (ht : (t : ℝ) ≤ max (p.n*(p.R/p.γ)/8) ((p.R/p.γ)^2/1024)) :
    ∃ D : Instance p, ¬ Separates D.val ((TunedSeparatorGDUpper.step η D.val)^[t] 0) := by
  have hR' : 0 < p.R := by linarith
  have gate : PlanarSeparatorShortPoint.Gate8 p η :=
    ⟨by omega, hd.ge, hg, hη, by nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 8*p.γ) hR 2], hR'.le⟩
  rcases le_max_iff.mp ht with h | h
  · refine ⟨PlanarSeparatorShortPoint.inst gate, PlanarSeparatorShortPoint.no_separation gate t ?_⟩
    convert h using 1
    ring
  · by_cases hs : 384 ≤ η*p.R^2
    · obtain ⟨D,hD⟩ := oscillating_instance p hd hn hg hR η hη hs
      exact ⟨D,hD t h⟩
    · exact ⟨PlanarSeparatorTwoCluster.inst gate.toGate,
        PlanarSeparatorTwoCluster.no_separation gate.toGate t (h.trans (small_horizon gate.toGate hn (le_of_not_ge hs)))⟩

end LongTails.Proofs.PlanarSeparatorWitness

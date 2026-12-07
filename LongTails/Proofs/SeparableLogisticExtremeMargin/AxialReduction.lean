import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Axial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma split (T : ℕ) (Q : ℕ → E →ₗ[ℝ] E) (ell : ℕ → E →ₗ[ℝ] ℝ)
    (a e x : ℕ → ℝ) (d z z₀ f : ℕ → E) (s K h J F : ℝ)
    (hs : 0 ≤ s) (hK : 0 ≤ K) (hh : 0 ≤ h) (hJ : 0 ≤ J) (hF : 0 ≤ F)
    (hT : s*(T:ℝ) ≤ J)
    (hd : ∀ t<T,‖d t‖ ≤ h) (hl : ∀ t<T,∀ v,|ell t v| ≤ h*‖v‖)
    (he : ∀ t<T,|e t| ≤ F) (hf : ∀ t<T,‖f t‖ ≤ F)
    (hx : ∀ t<T,x t+s*e t=x (t+1)-s*(a t*x (t+1)+ell t (z (t+1))))
    (hz : ∀ t<T,Q t (z (t+1))=z t+f t+x (t+1) • d t)
    (hbase₀ : z₀ 0=z 0) (hbase : ∀ t<T,Q t (z₀ (t+1))=z₀ t+f t)
    (hcenter : ∀ (u r : ℕ → E) (B : ℝ),0 ≤ B → (∀ t<T,‖r t‖ ≤ B) →
      (∀ t<T,Q t (u (t+1))=u t+r t) → ∀ j≤T,‖u j‖ ≤ K*(‖u 0‖+B))
    (hfull : ∀ (v : ℕ → E) (r : ℕ → ℝ),v 0=0 →
      (∀ t<T,x t+s*r t=x (t+1)-s*(a t*x (t+1)+ell t (v (t+1)))) →
      (∀ t<T,Q t (v (t+1))=v t+x (t+1) • d t) →
      ∀ j≤T,|x j| ≤ 4*(|x 0|+s*(∑ t ∈ Finset.range T, |r t|))) :
    let B := K*(‖z 0‖+F)
    let A := 4*(|x 0|+J*(F+h*B))
    ∀ j≤T,|x j| ≤ A ∧ ‖z j‖ ≤ K*(‖z 0‖+F+A*h) := by
  let B := K*(‖z 0‖+F)
  let A := 4*(|x 0|+J*(F+h*B))
  have hpB : 0 ≤ B := mul_nonneg hK (add_nonneg (norm_nonneg _) hF)
  have hpA : 0 ≤ A := by dsimp only [A]; positivity
  have bound (j : ℕ) (hj : j≤T) : ‖z₀ j‖ ≤ B := by
    simpa only [hbase₀,B] using hcenter z₀ f F hF hf hbase j hj
  let v := fun t => z t-z₀ t
  let r := fun t => e t+ell t (z₀ (t+1))
  have hv : v 0=0 := by simp [v,hbase₀]
  have hvx (t : ℕ) (ht : t<T) : x t+s*r t=x (t+1)-s*(a t*x (t+1)+ell t (v (t+1))) := by
    dsimp only [r,v]
    rw [map_sub]
    linarith only [hx t ht]
  have hvz (t : ℕ) (ht : t<T) : Q t (v (t+1))=v t+x (t+1) • d t := by
    dsimp only [v]; rw [map_sub,hz t ht,hbase t ht]; abel
  have h₁ (t : ℕ) (ht : t<T) : |r t| ≤ F+h*B :=
    (abs_add_le ..).trans (add_le_add (he t ht) ((hl t ht _).trans
      (mul_le_mul_of_nonneg_left (bound _ (by omega)) hh)))
  have hc := Finset.sum_le_sum (s := Finset.range T) fun t ht => h₁ t (Finset.mem_range.mp ht)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hc
  have hc' : s*(∑ t ∈ Finset.range T,|r t|) ≤ J*(F+h*B) := by
    calc _ ≤ s*((T:ℝ)*(F+h*B)) := mul_le_mul_of_nonneg_left hc hs
         _ = (s*(T:ℝ))*(F+h*B) := by ring
         _ ≤ J*(F+h*B) := mul_le_mul_of_nonneg_right hT (by positivity)
  have raw (j : ℕ) (hj : j≤T) : |x j| ≤ A := by
    apply (hfull v r hv hvx hvz j hj).trans
    dsimp only [A]; linarith
  let ef := fun t => f t+x (t+1) • d t
  have hef (t : ℕ) (ht : t<T) : ‖ef t‖ ≤ F+A*h := by
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add (hf t ht) (mul_le_mul (raw _ (by omega)) (hd t ht) (norm_nonneg _) hpA)
  have eqf (t : ℕ) (ht : t<T) : Q t (z (t+1))=z t+ef t := by rw [hz t ht]; dsimp only [ef]; abel
  change ∀ j≤T,|x j| ≤ A ∧ ‖z j‖ ≤ K*(‖z 0‖+F+A*h)
  intro j hj
  refine ⟨raw j hj,?_⟩
  simpa only [B,A,add_assoc] using hcenter z ef (F+A*h) (by positivity) hef eqf j hj

end LongTails.Proofs.SeparableLogisticExtremeMargin.Axial

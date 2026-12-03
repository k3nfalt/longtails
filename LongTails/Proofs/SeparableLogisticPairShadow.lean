import LongTails.Proofs.SeparableLogisticPairReference
import LongTails.Proofs.SeparableLogisticShadow

open LongTails.Proofs.SeparableLogisticShadow

namespace LongTails.Proofs.SeparableLogisticPairShadow

variable {ι : Type*} [Fintype ι]

noncomputable def update (G : ι → ι → ℝ) (B : ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  v i+∑ j,Real.sigmoid (-(B*v j))*G j i

lemma lips (G : ι → ι → ℝ) (hG : ∀ i j,|G i j| ≤ 1) {B d : ℝ} (hB : 0 ≤ B)
    (u v : ι → ℝ) (h : ∀ i,|u i-v i| ≤ d) (i : ι) :
    |update G B u i-update G B v i| ≤ (1+(Fintype.card ι : ℝ)*B)*d := by
  have hh (j : ι) : |Real.sigmoid (-(B*u j))-Real.sigmoid (-(B*v j))| ≤ B*d := by
    apply (sigmoid_lip _ _).trans
    rw [show -(B*u j)- -(B*v j) = -B*(u j-v j) by ring,abs_mul,abs_neg,abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_left (h j) hB
  have he : update G B u i-update G B v i =
      (u i-v i)+∑ j,(Real.sigmoid (-(B*u j))-Real.sigmoid (-(B*v j)))*G j i := by
    simp [update,sub_mul,Finset.sum_sub_distrib]; ring
  rw [he]
  calc
    _ ≤ |u i-v i|+∑ j,|(Real.sigmoid (-(B*u j))-Real.sigmoid (-(B*v j)))*G j i| :=
      (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ d+∑ _j : ι,B*d := by
      apply add_le_add (h i) (Finset.sum_le_sum _)
      intro j _
      rw [abs_mul]; simpa using mul_le_mul (hh j) (hG j i) (abs_nonneg _) ((abs_nonneg _).trans (hh j))
    _ = _ := by simp; ring

lemma error (G : ι → ι → ℝ) (hG : ∀ i j,|G i j| ≤ 1) {B H : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H)
    (T : ℕ) (u v : ℕ → ι → ℝ) (hinit : u 0=v 0)
    (exactStep : ∀ t < T, u (t+1)=update G B (u t))
    (defect : ∀ t < T, ∀ i, |update G B (v t) i-v (t+1) i| ≤ H) :
    ∀ t ≤ T, ∀ i, |u t i-v t i| ≤ t*H*(1+(Fintype.card ι : ℝ)*B)^t := by
  let L := 1+(Fintype.card ι : ℝ)*B
  have hL : 1 ≤ L := by dsimp [L]; linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _) hB]
  intro t
  induction t with
  | zero => simp [hinit]
  | succ t ih =>
    intro ht i
    have hh : t < T := by omega
    have hl := lips G hG hB (u t) (v t) (ih (by omega)) i
    rw [exactStep t hh,show update G B (u t) i-v (t+1) i=(update G B (u t) i-update G B (v t) i)+
      (update G B (v t) i-v (t+1) i) by ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add hl (defect t hh i)).trans
    change L*((t:ℝ)*H*L^t)+H ≤ ((t+1:ℕ):ℝ)*H*L^(t+1)
    have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := t+1) hL) hH
    rw [Nat.cast_succ,pow_succ] at *
    linarith

end LongTails.Proofs.SeparableLogisticPairShadow

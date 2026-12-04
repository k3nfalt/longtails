import LongTails.Proofs.SeparableLogisticEnergyBlocks

namespace LongTails.Proofs.SeparableLogisticPrefixCharge

open LongTails.Proofs.SeparableLogisticEnergyBlocks

noncomputable def prefixMass (a E w : ℕ → ℝ) (z : ℝ) (t : ℕ) :=
  (accum w (t+1)-accum w (start a E z t))/z

lemma sum_prefix (a E w : ℕ → ℝ) {z : ℝ} (hz : 0<z) (q : ℝ) (T : ℕ) :
    2*q*accum w T ≤ 2*accum (fun t => w t*prefixMass a E w z t) T+
      q^2*z*(1+cuts a E z T) := by
  let f := fun s : ℝ => 2*q*s-s^2/z
  have hf (s : ℝ) : f s ≤ q^2*z := by
    dsimp [f]; rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hz]
    nlinarith only [sq_nonneg (s-q*z)]
  suffices H : ∀ t,2*q*accum w t ≤ 2*accum (fun j => w j*prefixMass a E w z j) t+
      q^2*z*cuts a E z t+f (accum w t-accum w (start a E z t)) by
    linarith only [H T,hf (accum w T-accum w (start a E z T))]
  intro t
  induction t with
  | zero => simp [start,cuts,accum,f]
  | succ t ih =>
    let s := accum w t-accum w (start a E z t)
    have hp : 2*q*w t ≤ 2*w t*prefixMass a E w z t+f (s+w t)-f s := by
      dsimp only [prefixMass,f,s]; rw [accum_succ]
      field_simp
      nlinarith only [sq_nonneg (w t)]
    change 2*q*accum w t ≤ _+_+f s at ih
    rw [accum_succ,accum_succ,show cuts a E z (t+1)=cuts a E z t+
        (if z<a t ∨ z^2 ≤ E (t+1)-E (start a E z t) then 1 else 0) from Finset.sum_range_succ _ _,start]
    split
    · simp only [accum_succ,sub_self,show f 0=0 by simp [f],add_zero]
      nlinarith only [ih,hp,hf (s+w t)]
    · simp only [add_zero]
      rw [show accum w t+w t-accum w (start a E z t)=s+w t by dsimp [s]; ring]
      linarith only [ih,hp]

lemma accum_interval_mono {w a : ℕ → ℝ} (hw : ∀ t,w t ≤ a t) {s t : ℕ} (hst : s ≤ t) :
    accum w t-accum w s ≤ accum a t-accum a s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hst
  simp only [accum,Finset.sum_range_add,add_sub_cancel_left]
  exact Finset.sum_le_sum fun i _ => hw _

lemma selected (a e w : ℕ → ℝ) (hw : ∀ t,0 ≤ w t) (ha : ∀ t,w t ≤ a t) (he : ∀ t,0 ≤ e t)
    {z : ℝ} (hz : 0<z) (q : ℝ) (T : ℕ) :
    2*q*accum w T ≤ 2*accum (fun t => w t*prefixMass a (accum e) a z t) T+
      q^2*(z+accum (fun t => charge a e z t/z) T) := by
  have h := sum_prefix a (accum e) w hz q T
  have hm : accum (fun t => w t*prefixMass a (accum e) w z t) T ≤
      accum (fun t => w t*prefixMass a (accum e) a z t) T := by
    apply Finset.sum_le_sum; intro t _
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (accum_interval_mono ha ((start_le a (accum e) z t).trans (Nat.le_succ t))) hz.le) (hw t)
  have hc := mul_le_mul_of_nonneg_left (cut_bound a e he hz T) (sq_nonneg q)
  nlinarith only [h,hm,hc]

end LongTails.Proofs.SeparableLogisticPrefixCharge

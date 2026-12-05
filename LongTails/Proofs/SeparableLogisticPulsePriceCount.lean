import LongTails.Proofs.SeparableLogisticPulseCount

namespace LongTails.Proofs.SeparableLogisticPulsePriceCount

open SeparableLogisticPulseCount

lemma count (A : ℕ → ℝ) (N : ℕ) {m b r U V : ℝ} (mp : 0<m) (bp : 1<b) (rp : 1<r)
    (up : 0≤U) (vp : 0≤V) (start : m≤A 1) (mono : Monotone A)
    (advance : ∀ k, 2≤k → k≤N → ∃ j<k,
      ((k:ℝ)≤j+U ∧ (j=0 ∨ r*A j≤A k)) ∨ ((k:ℝ)≤j+V ∧ (j=0 ∨ b*A j≤A k)))
    (positive : 1≤N) :
    (N:ℝ)≤1+max U V+U*(Real.log (A N/m)/Real.log r)+V*(Real.log (A N/m)/Real.log b) := by
  let S := fun i=>Real.log (A i/m)
  have f (i : ℕ) (hi : 1≤ i) : m≤A i := start.trans (mono hi)
  have ln (i : ℕ) (hi : 1≤ i) : 0≤S i :=
    Real.log_nonneg ((le_div_iff₀ mp).mpr (by simpa using f i hi))
  have gr (i j : ℕ) (hi : 1≤ i) (ij : i≤j) : S i≤S j :=
    Real.log_le_log (div_pos (mp.trans_le (f i hi)) mp) (div_le_div_of_nonneg_right (mono ij) mp.le)
  have all (k : ℕ) (kn : k≤N) (one : 1≤k) :
      (k:ℝ)≤1+max U V+U*(S k/Real.log r)+V*(S k/Real.log b) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have rn:=(Real.log_pos rp).le
      have bn:=(Real.log_pos bp).le
      have left:=mul_nonneg up (div_nonneg (ln k one) rn)
      have right:=mul_nonneg vp (div_nonneg (ln k one) bn)
      by_cases init : k≤1
      · have bound : (k:ℝ)≤1 := by exact_mod_cast init
        linarith only [bound,left,right,up,le_max_left U V]
      obtain ⟨j,jk,step⟩:=advance k (by omega) kn
      by_cases zero : j=0
      · subst j
        rcases step with ⟨cost,_⟩|⟨cost,_⟩ <;> norm_num only [Nat.cast_zero,zero_add] at cost
        · linarith only [cost,left,right,le_max_left U V]
        · linarith only [cost,left,right,le_max_right U V]
      have jp : 1≤j := by omega
      have past:=ih j jk (jk.le.trans kn) jp
      have aj:=mp.trans_le (f j jp)
      rcases step with ⟨cost,alt⟩|⟨cost,alt⟩
      · have gain:=mul_le_mul_of_nonneg_left (logarithmic_gain mp rp aj (alt.resolve_left zero)) up
        change U*(S j/Real.log r+1)≤U*(S k/Real.log r) at gain
        have other:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (gr j k jp jk.le) bn) vp
        linarith only [cost,past,gain,other]
      · have gain:=mul_le_mul_of_nonneg_left (logarithmic_gain mp bp aj (alt.resolve_left zero)) vp
        change V*(S j/Real.log b+1)≤V*(S k/Real.log b) at gain
        have other:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (gr j k jp jk.le) rn) up
        linarith only [cost,past,gain,other]
  exact all N le_rfl positive

end LongTails.Proofs.SeparableLogisticPulsePriceCount

import LongTails.Proofs.SeparableLogisticSuffixEnergy
import LongTails.Proofs.SeparableLogisticRelayGeometry

namespace LongTails.Proofs.SeparableLogisticSuffixPacking

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticIntervalEnergy
open LongTails.Proofs.SeparableLogisticDistanceKernel
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

noncomputable def unitCost (x : ι → E) (B A : ℝ) (t : ℕ) :=
  3*(mass x B t)^2+2*(A/B)*mass x B t

noncomputable def energy (x : ι → E) (B A : ℝ) (t : ℕ) := ∑ j ∈ Finset.range t,unitCost x B A j

lemma energy_mono (x : ι → E) {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) :
    Monotone (energy x B A) := by
  apply monotone_nat_of_le_succ; intro t
  simp only [energy,Finset.sum_range_succ,le_add_iff_nonneg_right]
  have hm : 0 ≤ mass x B t := Finset.sum_nonneg fun i _ => Real.sigmoid_nonneg _
  dsimp [unitCost]; positivity

lemma pair (x : ι → E) {B A : ℝ} (hB : 0 < B) (hx : ∀ i,‖x i‖ ≤ 1)
    {s r t : ℕ} (hs : s ≤ t) (hr : r ≤ t) (hw : ∀ i,0 ≤ ⟪point x B s,x i⟫)
    (hv : ∀ i,0 ≤ ⟪point x B r,x i⟫)
    (hcut : ∀ j<t,(Fintype.card ι:ℝ)*Real.exp (-A) ≤ B*(mass x B j)^2) :
    ⟪point x B t-point x B s,point x B t-point x B r⟫ ≤
      min (energy x B A t-energy x B A s) (energy x B A t-energy x B A r) := by
  have hbound (v : E) (hvn : ∀ i,0 ≤ ⟪v,x i⟫) {s : ℕ} (hs : s ≤ t) (hw : ∀ i,0 ≤ ⟪point x B s,x i⟫) :
      ⟪point x B t-v,point x B t-point x B s⟫ ≤ energy x B A t-energy x B A s := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hs
    have hh := SeparableLogisticSuffixEnergy.nested x hB hx v hvn s l hw
      (fun j hj => hcut (s+j) (by omega))
    simpa only [energy,Finset.sum_range_add,add_sub_cancel_left,unitCost] using hh
  apply le_min
  · rw [real_inner_comm]; exact hbound _ hv hs hw
  · exact hbound _ hw hr hv

lemma scale_gram {b : ℝ} (hb : 0<b) (i j : ℕ) :
    min ((b/2^i)^2) ((b/2^j)^2)/((b/2^i)*(b/2^j))=(1/2:ℝ)^sep i j := by
  suffices h : ∀ i j : ℕ,i ≤ j →
      min ((b/2^i)^2) ((b/2^j)^2)/((b/2^i)*(b/2^j))=(1/2:ℝ)^sep i j by
    rcases le_total i j with hij|hji
    · exact h i j hij
    · rw [min_comm,mul_comm,show sep i j=sep j i by dsimp only [sep]; omega]; exact h j i hji
  intro i j hij
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  have h : b/2^(i+k) ≤ b/2^i := div_le_div_of_nonneg_left hb.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)
  rw [min_eq_right (pow_le_pow_left₀ (by positivity) h 2),show sep i (i+k)=k by dsimp [sep]; omega,pow_add]
  rw [div_pow (1:ℝ),one_pow]
  field_simp [hb.ne']

lemma norm_axis (x : ι → E) (u : E) {B g : ℝ} (hs : ∀ i,g ≤ ⟪u,x i⟫)
    {s t : ℕ} (ht : s ≤ t) : g*(total x B t-total x B s) ≤ ⟪u,point x B t-point x B s⟫ := by
  have he := point_interval x B s t
  rw [show point x B t-point x B s=∑ i,(coeff x B t i-coeff x B s i) • x i by rw [← he]; abel]
  simp only [total,← Finset.sum_sub_distrib,Finset.mul_sum,inner_sum,real_inner_smul_right]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_comm g]; exact mul_le_mul_of_nonneg_left (hs i) (sub_nonneg.mpr (coeff_mono x B i ht))

lemma bound (x : ι → E) (u : E) {B A g b : ℝ} (hB : 0<B)
    (hg : 0 ≤ g) (hb : 0<b) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖ ≤ 1) (hs : ∀ i,g ≤ ⟪u,x i⟫)
    (t k : ℕ) (s : Fin k → ℕ) (ht : ∀ j,s j ≤ t) (hv : ∀ j,s j<t → ∀ i,0 ≤ ⟪point x B (s j),x i⟫)
    (henergy : ∀ j,energy x B A t-energy x B A (s j) ≤ 8*(b/2^(j:ℕ))^2)
    (hcut : ∀ j<t,(Fintype.card ι:ℝ)*Real.exp (-A) ≤ B*(mass x B j)^2) :
    ∑ j : Fin k,(g*(total x B t-total x B (s j))/(b/2^(j:ℕ)))^2 ≤ 32 := by
  cases k with
  | zero => simp
  | succ k =>
    let z := fun j : Fin (k+1) => b/2^(j:ℕ)
    let v := fun j : Fin (k+1) => (z j)⁻¹ • (point x B t-point x B (s j))
    let K := fun i j : Fin (k+1) => 8*(1/2:ℝ)^sep i j
    have hz (j : Fin (k+1)) : 0<z j := by dsimp [z]; positivity
    refine SeparableLogisticSuffixEnergy.packing v u hu _ ?_ ?_ K ?_ ?_ ?_ (by norm_num) ?_
    · intro j; exact div_nonneg (mul_nonneg hg (sub_nonneg.mpr (total_mono x B (ht j)))) (hz j).le
    · intro j
      dsimp only [v]; rw [real_inner_smul_right,← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (norm_axis x u hs (ht j)) (hz j).le
    · intro i j; dsimp [K]; positivity
    · intro i j; dsimp [K,sep]; rw [Nat.add_comm]
    · intro i j
      by_cases hi : s i=t
      · simp only [v,hi,sub_self,smul_zero,inner_zero_left]
        dsimp only [K]; positivity
      by_cases hj : s j=t
      · simp only [v,hj,sub_self,smul_zero,inner_zero_right]
        dsimp only [K]; positivity
      have hd := pair x hB hx (ht i) (ht j) (hv i (lt_of_le_of_ne (ht i) hi)) (hv j (lt_of_le_of_ne (ht j) hj)) hcut
      have hh := hd.trans (min_le_min (henergy i) (henergy j))
      dsimp only [v,K]; rw [real_inner_smul_left,real_inner_smul_right]
      rw [← scale_gram hb]
      change (z i)⁻¹*((z j)⁻¹*_) ≤ 8*(min ((z i)^2) ((z j)^2)/(z i*z j))
      rw [← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤8)] at hh
      change _ ≤ 8 * min ((z i)^2) ((z j)^2) at hh
      simpa only [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr (mul_nonneg (hz i).le (hz j).le))
    · intro i
      have h := radial k i (fun d => (1/2:ℝ)^d) (fun d => by positivity)
      have hgeom (n : ℕ) : (∑ j ∈ Finset.range n,(1/2:ℝ)^j) ≤ 2 := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ',pow_zero]
          simp_rw [pow_succ',← Finset.mul_sum]
          linarith
      simp only [K,← Finset.mul_sum]
      linarith only [h,hgeom (k+1)]

end LongTails.Proofs.SeparableLogisticSuffixPacking

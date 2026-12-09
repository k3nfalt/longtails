import LongTails.Proofs.SeparableLogisticTrajectory

namespace LongTails.Proofs.SeparableLogisticIntervalEnergy

open LongTails.Proofs.SeparableLogisticMass
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma shifted_work (s A : ℝ) : (s-A)*Real.sigmoid (-s) ≤ Real.exp (-A) := by
  rw [Real.sigmoid_def,neg_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have h := Real.add_one_le_exp (s-A)
  rw [sub_eq_add_neg,Real.exp_add] at h
  nlinarith only [h,Real.exp_pos (-A)]

lemma update (x : ι → E) (v w : E) {B A : ℝ} (hB : 0 < B)
    (hx : ∀ i,‖x i‖ ≤ 1) (hv : ∀ i,0 ≤ ⟪v,x i⟫) :
    let q := fun i => Real.sigmoid (-(B*⟪w,x i⟫))
    let M := ∑ i,q i
    ‖w+(∑ i,q i • x i)-v‖^2 ≤ ‖w-v‖^2+M^2+2*(A*M+(Fintype.card ι:ℝ)*Real.exp (-A))/B := by
  let q := fun i => Real.sigmoid (-(B*⟪w,x i⟫))
  let M := ∑ i,q i
  let d := ∑ i,q i • x i
  have hq (i : ι) : 0 ≤ q i := Real.sigmoid_nonneg _
  have hd : ‖d‖ ≤ M := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum; intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hq i)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx i) (hq i)
  have hdot : B*⟪w-v,d⟫ ≤ A*M+(Fintype.card ι:ℝ)*Real.exp (-A) := by
    have h (i : ι) : B*(q i*⟪w-v,x i⟫) ≤ A*q i+Real.exp (-A) := by
      have hs := shifted_work (B*⟪w,x i⟫) A
      change (B*⟪w,x i⟫-A)*q i ≤ _ at hs
      rw [inner_sub_left]
      nlinarith only [hs,mul_nonneg (mul_nonneg hB.le (hq i)) (hv i)]
    simpa only [d,M,inner_sum,real_inner_smul_right,Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  change ‖w+d-v‖^2 ≤ ‖w-v‖^2+M^2+_
  rw [show w+d-v=(w-v)+d by abel,norm_add_sq_real]
  have he := (le_div_iff₀ hB).mpr (show (2*⟪w-v,d⟫)*B ≤ 2*(A*M+(Fintype.card ι:ℝ)*Real.exp (-A)) by linarith)
  linarith only [he,pow_le_pow_left₀ (norm_nonneg d) hd 2]

noncomputable def mass (x : ι → E) (B : ℝ) (t : ℕ) := ∑ i,weight x B t i

lemma growth (x : ι → E) (v : E) {B A : ℝ} (hB : 0 < B) (hx : ∀ i,‖x i‖ ≤ 1)
    (hv : ∀ i,0 ≤ ⟪v,x i⟫) (s l : ℕ)
    (hcut : ∀ j<l,(Fintype.card ι:ℝ)*Real.exp (-A) ≤ B*(mass x B (s+j))^2) :
    ‖point x B (s+l)-v‖^2 ≤ ‖point x B s-v‖^2+
      ∑ j ∈ Finset.range l,(3*(mass x B (s+j))^2+2*(A/B)*mass x B (s+j)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hp := ih (fun j hj => hcut j (by omega))
    have h := update x v (point x B (s+l)) (A:=A) hB hx hv
    change ‖point x B ((s+l)+1)-v‖^2 ≤ ‖point x B (s+l)-v‖^2+
      (mass x B (s+l))^2+2*(A*mass x B (s+l)+(Fintype.card ι:ℝ)*Real.exp (-A))/B at h
    have he : 2*(A*mass x B (s+l)+(Fintype.card ι:ℝ)*Real.exp (-A))/B ≤
        2*(A/B)*mass x B (s+l)+2*(mass x B (s+l))^2 := by
      rw [div_le_iff₀ hB]; field_simp
      nlinarith only [hcut l (by omega)]
    rw [Finset.sum_range_succ]
    change ‖point x B ((s+l)+1)-v‖^2 ≤ _
    linarith only [h,hp,he]

lemma interval (x : ι → E) (u : E) {B A g : ℝ} (hB : 0 < B) (hg : 0 ≤ g)
    (hu : ‖u‖=1) (hx : ∀ i,‖x i‖ ≤ 1) (hs : ∀ i,g ≤ ⟪u,x i⟫)
    (s l : ℕ) (hv : ∀ i,0 ≤ ⟪point x B s,x i⟫)
    (hcut : ∀ j<l,(Fintype.card ι:ℝ)*Real.exp (-A) ≤ B*(mass x B (s+j))^2) :
    (g*(total x B (s+l)-total x B s))^2 ≤
      ∑ j ∈ Finset.range l,(3*(mass x B (s+j))^2+2*(A/B)*mass x B (s+j)) := by
  have hen := growth x (point x B s) hB hx hv s l hcut
  rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add] at hen
  have hs' : s ≤ s+l := Nat.le_add_right _ _
  have hd := displacement_lower x (fun i => coeff x B (s+l) i-coeff x B s i) hu
    (fun i => sub_nonneg.mpr (coeff_mono x B i hs')) hs
  have he := point_interval x B s (s+l)
  have hd' : (∑ i,(coeff x B (s+l) i-coeff x B s i) • x i)=point x B (s+l)-point x B s := by
    rw [← he]; abel
  rw [hd',Finset.sum_sub_distrib] at hd
  exact (pow_le_pow_left₀ (mul_nonneg hg (sub_nonneg.mpr (total_mono x B hs'))) hd 2).trans hen

end LongTails.Proofs.SeparableLogisticIntervalEnergy

import LongTails.Proofs.SeparableLogisticIsotonic.InformationWindow
namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Information
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι]

lemma logsum (a b : ι→ℝ) (ap : ∀ i,0<a i) (bp : ∀ i,0<b i) :
    (∑ i,a i*Real.log (b i/a i)) ≤ (∑ i,a i)*Real.log ((∑ i,b i)/(∑ i,a i)) := by
  let A:=∑ i,a i
  let B:=∑ i,b i
  have pa : 0<A := Finset.sum_pos (fun i _=>ap i) Finset.univ_nonempty
  have pb : 0<B := Finset.sum_pos (fun i _=>bp i) Finset.univ_nonempty
  have each i : a i*Real.log (b i/a i)-a i*Real.log (B/A)≤(A/B)*b i-a i := by
    have h:=Real.log_le_sub_one_of_pos (div_pos (div_pos (bp i) (ap i)) (div_pos pb pa))
    rw [Real.log_div (div_pos (bp i) (ap i)).ne' (div_pos pb pa).ne'] at h
    have id : a i*((b i/a i)/(B/A)-1)=A/B*b i-a i := by field_simp [(ap i).ne',pa.ne',pb.ne']
    nlinarith only [mul_le_mul_of_nonneg_left h (ap i).le,id]
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,
    show (∑ i,a i)=A from rfl,show (∑ i,b i)=B from rfl,div_mul_cancel₀ _ pb.ne',sub_self] at h
  linarith

lemma relative (x : ι→E) (B : ℝ) (s j : ℕ) :
    B*⟪point x B j-point x B s,jump (point x B) j⟫ ≤ m x B j*Real.log (O x B s/m x B j) := by
  let q:=weight x B j
  have wp i : 0<q i:=Real.sigmoid_pos _
  have op i : 0<odds x B s i:=Real.exp_pos _
  have jp i : 0<odds x B j i:=Real.exp_pos _
  have self (i : ι) : q i≤odds x B j i := by
    dsimp only [q];rw [odds_weight];apply (div_le_iff₀ (by linarith only [jp i] : 0<1+odds x B j i)).mpr
    nlinarith only [sq_nonneg (odds x B j i)]
  have h:=logsum q (odds x B s) wp op
  apply le_trans _ h
  rw [jump_sum,inner_sum,Finset.mul_sum]
  apply Finset.sum_le_sum;intro i _
  have log:=Real.log_le_log (wp i) (self i)
  rw [inner_sub_left,real_inner_smul_right,Real.log_div (op i).ne' (wp i).ne']
  simp only [odds,Real.log_exp] at log ⊢
  rw [real_inner_smul_right]
  change B*(q i*⟪point x B j,x i⟫-q i*⟪point x B s,x i⟫)≤q i*_
  nlinarith only [mul_le_mul_of_nonneg_left log (wp i).le]

omit [Nonempty ι] in
lemma feasible_odds (x : ι→E) {B : ℝ} (bp : 0≤B) (s : ℕ) (feas : ∀ i,0≤⟪point x B s,x i⟫) :
    O x B s≤2*m x B s := by
  unfold O m
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum;intro i _
  have p : 0<odds x B s i:=Real.exp_pos _
  have u : odds x B s i≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg bp (feas i)))
  rw [odds_weight,←mul_div_assoc,le_div_iff₀ (by linarith only [p])]
  nlinarith only [mul_le_mul_of_nonneg_right u p.le]
end
end LogisticRenewal.Thermal

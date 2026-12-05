import LongTails.Proofs.SeparableLogisticIsotonic.InformationRates

namespace LogisticRenewal.Information
noncomputable section
open LongTails.Proofs.SeparableLogisticTrajectory
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
lemma odds_bound (x : ι→E) (B : ℝ) (t : ℕ) (small : m x B t≤1/2) :
    O x B t≤2*m x B t := by
  unfold O m
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have q0 : 0≤weight x B t i := Real.sigmoid_nonneg _
  have hm : weight x B t i≤m x B t :=
    Finset.single_le_sum (f:=weight x B t) (fun j _=>Real.sigmoid_nonneg _) (Finset.mem_univ i)
  have hq:=hm.trans small
  have o0 : 0<odds x B t i:=Real.exp_pos _
  have eq := (eq_div_iff (show 1+odds x B t i≠0 by positivity)).mp (odds_weight x B t i)
  nlinarith only [eq,mul_le_mul_of_nonneg_right hq o0.le]

omit [Nonempty ι] in
lemma jump_bound (x : ι→E) (B : ℝ) (t : ℕ) (unit : ∀ i,‖x i‖≤1) :
    ‖jump (point x B) t‖≤m x B t := by
  rw [jump_sum];apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have wi : 0≤weight x B t i := (Real.sigmoid_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg wi]
  exact (mul_le_mul_of_nonneg_left (unit i) (Real.sigmoid_nonneg _)).trans_eq (mul_one _)

omit [Nonempty ι] in
lemma total_mass (x : ι→E) (B : ℝ) (a l : ℕ) : S x B a l=∑ j ∈ Finset.range l,m x B (a+j) := by
  unfold S C m
  rw [Finset.sum_comm]

theorem window (x : ι→E) (unit : ∀ i,‖x i‖≤1) {B b δ : ℝ} (bp : 0≤B)
    (bpos : 0<b) (small : b≤1/2) (dp : 0<δ) (a l : ℕ) (length : 0<l)
    (lo : ∀ j<l,δ*b≤m x B (a+j)) (hi : ∀ j≤l,m x B (a+j)≤b) :
    rate x B a l/S x B a l≤B*b/2+Real.log (2/δ) := by
  have ma : m x B a≤b := by simpa using hi 0 (Nat.zero_le _)
  have mt:=hi l le_rfl
  have oa:=(odds_bound x B a (ma.trans small)).trans (mul_le_mul_of_nonneg_left ma (by norm_num))
  have ot:=(odds_bound x B (a+l) (mt.trans small)).trans (mul_le_mul_of_nonneg_left mt (by norm_num))
  have se:=sp x B a l length
  have energy : (∑ j ∈ Finset.range l,‖jump (point x B) (a+j)‖^2)≤b*S x B a l := by
    rw [total_mass,Finset.mul_sum]
    apply Finset.sum_le_sum;intro j hj
    have mu:=hi j (Finset.mem_range.mp hj).le
    have mp':=(mp x B (a+j)).le
    have nu:=jump_bound x B (a+j) unit
    nlinarith only [sq_le_sq' (by linarith only [mp',norm_nonneg (jump (point x B) (a+j))]) nu,
      mul_le_mul_of_nonneg_right mu mp']
  have logsum : (∑ j ∈ Finset.range l,m x B (a+j)*Real.log ((O x B a*O x B (a+l))/(m x B (a+j))^2))≤
      (2*Real.log (2/δ))*S x B a l := by
    rw [total_mass,Finset.mul_sum]
    apply Finset.sum_le_sum;intro j hj
    rw [mul_comm (m x B _)]; apply mul_le_mul_of_nonneg_right _ (mp x B _).le
    have low := lo j (Finset.mem_range.mp hj)
    have npos:=mp x B (a+j)
    have ca : O x B a≤(2/δ)*m x B (a+j) := by
      apply oa.trans
      calc 2*b=(2/δ)*(δ*b) := by field_simp
           _≤_ := mul_le_mul_of_nonneg_left low (by positivity)
    have ct : O x B (a+l)≤(2/δ)*m x B (a+j) := by
      apply ot.trans
      calc 2*b=(2/δ)*(δ*b) := by field_simp
           _≤_ := mul_le_mul_of_nonneg_left low (by positivity)
    have ab:=mul_le_mul ca ct (op x B _).le (by positivity)
    have comp : (O x B a*O x B (a+l))/(m x B (a+j))^2≤(2/δ)^2 := by
      apply (div_le_iff₀ (sq_pos_of_pos npos)).mpr
      nlinarith only [ab]
    have log:=Real.log_le_log (div_pos (mul_pos (op x B a) (op x B (a+l))) (sq_pos_of_pos npos)) comp
    simpa only [Real.log_pow,Nat.cast_ofNat] using log
  apply (div_le_iff₀ se).mpr
  nlinarith only [mutual_energy x B a l length,divergence_nn x B a l a length,divergence_nn x B a l (a+l) length,
    tax_nn x B a l,mul_le_mul_of_nonneg_left energy bp,logsum]

end
end LogisticRenewal.Information

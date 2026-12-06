import LongTails.Proofs.SeparableLogisticIntervalEnergy
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticIntervals
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma sumPrice (u:E)(D:ℕ→E)(M b:ℕ→ℝ)(k:ℕ){g:ℝ}(gp:0<g)(un:‖u‖≤1)
    (mp:∀i<k,0<M i)(one:∀i<k,1≤b i)
    (diag:∀i<k,b i*‖D i‖^2≤(M i)^2)
    (margin:∀i<k,g*M i≤⟪u,D i⟫)
    (cross:∀i j,i<j→j<k→⟪D i,D j⟫≤2*(M j)^2)
    (shrink:∀i,i+1<k→2*b i*M (i+1)≤M i):
    g^2*(∑i∈Finset.range k,b i)≤5:=by
  let a:=fun i=>b i/M i
  let Z:=fun j=>∑i∈Finset.range j,a i • D i
  let A:=fun j=>∑i∈Finset.range j,a i
  have an i (ik:i<k):0≤a i:=div_nonneg (zero_le_one.trans (one i ik)) (mp i ik).le
  have exactM i (ik:i<k):a i*M i=b i:=div_mul_cancel₀ _ (mp i ik).ne'
  have reserve(j:ℕ)(jk:j<k):A j*M j≤1:=by
    induction j with
    | zero=>simp [A]
    | succ j ih=>
      have ik:j<k:=by omega
      have pn:0≤A j:=Finset.sum_nonneg (fun i hi=>an i ((Finset.mem_range.mp hi).trans ik))
      have ak:0≤A j+a j:=add_nonneg pn (an j ik)
      have cap:=mul_le_mul_of_nonneg_left (shrink j jk) ak
      change (∑i∈Finset.range (j+1),a i)*M (j+1)≤1
      rw [Finset.sum_range_succ]
      change (A j+a j)*M (j+1)≤1
      apply le_of_mul_le_mul_right (show ((A j+a j)*M (j+1))*(2*b j)≤1*(2*b j) from ?_) (by linarith only [one j ik])
      nlinarith only [cap,ih ik,exactM j ik,one j ik]
  have norm(j:ℕ)(jk:j≤k):‖Z j‖^2≤5*(∑i∈Finset.range j,b i):=by
    induction j with
    | zero=>simp [Z]
    | succ j ih=>
      have ik:j<k:=by omega
      have dot:⟪Z j,D j⟫≤2*M j:=by
        dsimp only [Z];rw [sum_inner]
        simp_rw [real_inner_smul_left]
        have h:=Finset.sum_le_sum (s:=Finset.range j) (fun i hi=>
          mul_le_mul_of_nonneg_left (cross i j (Finset.mem_range.mp hi) ik) (an i ((Finset.mem_range.mp hi).trans ik)))
        rw [←Finset.sum_mul] at h
        change _≤A j*(2*M j^2) at h
        nlinarith only [h,mul_le_mul_of_nonneg_right (reserve j ik) (mp j ik).le]
      have dsq:(a j)^2*‖D j‖^2≤b j:=by
        dsimp only [a];rw [div_pow,div_mul_eq_mul_div]
        apply (div_le_iff₀ (sq_pos_of_pos (mp j ik))).mpr
        nlinarith only [mul_le_mul_of_nonneg_left (diag j ik) (zero_le_one.trans (one j ik))]
      rw [show Z (j+1)=Z j+(a j) • D j from Finset.sum_range_succ ..,norm_add_sq_real,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg (an j ik),mul_pow,real_inner_smul_right,Finset.sum_range_succ]
      nlinarith only [ih (by omega),dsq,mul_le_mul_of_nonneg_left dot (an j ik),exactM j ik]
  let S:=∑i∈Finset.range k,b i
  have sn:0≤S:=Finset.sum_nonneg (fun i hi=>zero_le_one.trans (one i (Finset.mem_range.mp hi)))
  have mass:g*S≤⟪u,Z k⟫:=by
    dsimp only [Z,S];rw [inner_sum,Finset.mul_sum]
    apply Finset.sum_le_sum;intro i hi
    have ik:=Finset.mem_range.mp hi
    rw [real_inner_smul_right]
    nlinarith only [mul_le_mul_of_nonneg_left (margin i ik) (an i ik),congrArg (g*·) (exactM i ik)]
  have normLower:g*S≤‖Z k‖:=mass.trans ((real_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) un))
  rcases sn.lt_or_eq with pos|zero
  · apply le_of_mul_le_mul_right (show (g^2*S)*S≤5*S from ?_) pos
    nlinarith only [pow_le_pow_left₀ (mul_nonneg gp.le sn) normLower 2,norm k le_rfl]
  · change g^2*S≤5;rw [←zero];norm_num
end LongTails.Proofs.SeparableLogisticIntervals

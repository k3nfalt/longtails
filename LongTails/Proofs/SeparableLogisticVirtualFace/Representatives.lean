import LongTails.Proofs.SeparableLogisticFiniteFace.Geometry

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFiniteFace LongTails.Proofs.SeparableLogisticTrajectory
namespace LongTails.Proofs.SeparableLogisticVirtualFace
variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [Fintype J]

omit [Fintype I] in
lemma core [DecidableEq I] (x : I → E) (A : Finset I) (a : I → ℝ) (sz : ∀ i, ‖x i‖ ≤ 1)
    (lo : ∀ i, 0 ≤ a i) (hi : ∀ i, a i ≤ 1) {δ : ℝ} (dp : 0 ≤ δ)
    (gram : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ⟪x i,x j⟫ ≤ δ) :
    ‖∑ i ∈ A, a i • x i‖ ^ 2 ≤ (1+A.card*δ) * ∑ i ∈ A, a i := by
  let V := ∑ i ∈ A, a i • x i
  have cap : (∑ i ∈ A, a i) ≤ A.card := by
    simpa using Finset.sum_le_sum (s:=A) (fun i _ => hi i)
  have each i (ei:i∈A) : ⟪x i,V⟫ ≤ 1+A.card*δ := by
    have off (j:I) (ej:j∈A.erase i) : a j * ⟪x i,x j⟫ ≤ a j*δ := by
      obtain ⟨ne,el⟩ := Finset.mem_erase.mp ej
      exact mul_le_mul_of_nonneg_left (gram i ei j el ne.symm) (lo j)
    have sq := pow_le_pow_left₀ (norm_nonneg _) (sz i) 2
    have diag : a i * ⟪x i,x i⟫ ≤ 1 := by
      rw [real_inner_self_eq_norm_sq]
      have q:=mul_le_mul_of_nonneg_left sq (lo i)
      norm_num at q; exact q.trans (hi i)
    dsimp only [V];rw [inner_sum]
    simp only [real_inner_smul_right]
    rw [←Finset.sum_erase_add _ _ ei]
    have other := Finset.sum_le_sum off
    have all := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i A) (fun i _ _=>lo i)
    rw [←Finset.sum_mul] at other
    linarith only [other,diag,mul_le_mul_of_nonneg_right (all.trans cap) dp]
  change ‖V‖^2 ≤ _
  rw [←real_inner_self_eq_norm_sq V]
  change ⟪∑ i ∈ A, a i • x i,V⟫ ≤ _
  rw [sum_inner]
  simp only [real_inner_smul_left]
  rw [mul_comm (1+_),Finset.sum_mul]
  exact Finset.sum_le_sum fun i ei=>mul_le_mul_of_nonneg_left (each i ei) (lo i)

lemma closeRow (x : I → E) (a : I → ℝ) (lo : ∀ i, 0 ≤ a i) (one : ∑ i,a i = 1)
    (sz : ∀ i, ‖x i‖ ≤ 1) : ∃ i, ‖x i-mix x a‖^2 ≤ 1-‖mix x a‖^2 := by
  let v := mix x a
  have moment : (∑ i, a i * ‖x i‖^2) ≤ 1 := by
    rw [←one];apply Finset.sum_le_sum;intro i _
    simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (sz i) 2) (lo i)
  have eq : ∑ i,a i * ⟪x i,v⟫ = ‖v‖^2 := by
    calc _ = ⟪mix x a,v⟫ := by simp [mix,sum_inner,real_inner_smul_left]
         _ = ‖v‖^2 := real_inner_self_eq_norm_sq _
  have ident : (∑ i,a i*‖x i-v‖^2) = (∑ i,a i*‖x i‖^2)-‖v‖^2 := by
    have fx (i:I) : a i*‖x i-v‖^2 = a i*‖x i‖^2 - a i*(2*⟪x i,v⟫) + a i*‖v‖^2 := by rw [norm_sub_sq_real];ring
    simp_rw [fx]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,one,one_mul]
    have mid : ∑ i,a i*(2*⟪x i,v⟫) = 2*‖v‖^2 := by
      rw [←eq,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
    rw [mid];ring
  by_contra! bad
  have positive : ∃ i,0<a i := by
    by_contra! z
    have := Finset.sum_nonpos (s:=Finset.univ) fun i _=>z i
    linarith only [this,one]
  obtain ⟨i,ai⟩:=positive
  have strict := Finset.sum_lt_sum (s:=Finset.univ)
    (fun j _=>mul_le_mul_of_nonneg_left (bad j).le (lo j))
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (bad i) ai⟩
  change (∑ j, a j*(1-‖v‖^2)) < ∑ j,a j*‖x j-v‖^2 at strict
  rw [←Finset.sum_mul,one,one_mul,ident] at strict
  linarith

lemma gramUnit (v : J → E) {δ:ℝ} (dp:0≤δ) (off : ∀ i j, i ≠ j → ⟪v i,v j⟫ ≤ δ) :
    ‖∑ i,v i‖^2 ≤ (∑ i,‖v i‖^2)+(Fintype.card J:ℝ)^2*δ := by
  classical
  let S := ∑ i,v i
  have row (i:J) : ⟪v i,S⟫ ≤ ‖v i‖^2 + Fintype.card J*δ := by
    dsimp only [S];rw [inner_sum,←Finset.sum_erase_add _ _ (Finset.mem_univ i),real_inner_self_eq_norm_sq]
    have oth := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j hj=>off i j (Finset.mem_erase.mp hj).1.symm)
    simp only [Finset.sum_const,nsmul_eq_mul] at oth
    have ct : ((Finset.univ.erase i).card:ℝ) ≤ Fintype.card J := by exact_mod_cast Finset.card_le_univ _
    linarith only [oth,mul_le_mul_of_nonneg_right ct dp]
  have s := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>row i)
  rw [←sum_inner,Finset.sum_add_distrib] at s
  change ⟪S,S⟫ ≤ _ at s
  rw [real_inner_self_eq_norm_sq] at s
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_two,mul_assoc] using s

lemma deficit (u:E) (v:J→E) {c δ : ℝ} (cp:0<c) (dp:0≤δ) (un:‖u‖^2≤c)
    (sep:∀ i,1≤⟪u,v i⟫) (off : ∀ i j, i≠j → ⟪v i,v j⟫≤δ) :
    ∑ i,(1-‖v i‖^2) ≤ c-Fintype.card J+(Fintype.card J:ℝ)^2*δ := by
  have m:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>sep i)
  rw [←inner_sum] at m
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at m
  have b:=pow_le_pow_left₀ (Nat.cast_nonneg _) (m.trans (real_inner_le_norm ..)) 2
  rw [mul_pow] at b
  have h:=mul_le_mul un (gramUnit v dp off) (sq_nonneg _) cp.le
  have bound:=b.trans h
  rw [Finset.sum_sub_distrib];simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  apply (mul_le_mul_iff_right₀ cp).mp
  nlinarith only [bound,sq_nonneg (c-(Fintype.card J:ℝ))]

omit [Fintype I] [Fintype J] in
lemma separation (v:J→E) (x:I→E) (rep:J→I) (near:∀i,‖x (rep i)-v i‖^2≤1-‖v i‖^2)
    {δ:ℝ} (du:δ≤1/4) (off:∀i j,i≠j→⟪v i,v j⟫≤δ) {i j:J}
    (gi:1-‖v i‖^2≤1/16) (gj:1-‖v j‖^2≤1/16) (same:rep i=rep j) : i=j := by
  by_contra ne
  have ni:= (near i).trans gi
  have nj:= (near j).trans gj
  rw [same] at ni
  have xi:‖x (rep j)-v i‖≤1/4 := by nlinarith only [ni,sq_nonneg (‖x (rep j)-v i‖-1/4)]
  have xj:‖x (rep j)-v j‖≤1/4 := by nlinarith only [nj,sq_nonneg (‖x (rep j)-v j‖-1/4)]
  have tri := norm_sub_le_norm_sub_add_norm_sub (v i) (x (rep j)) (v j)
  rw [norm_sub_rev (v i) (x (rep j))] at tri
  have dd : ‖v i-v j‖ ≤ 1/2 := by linarith only [tri,xi,xj]
  have sq:=pow_le_pow_left₀ (norm_nonneg _) dd 2
  rw [norm_sub_sq_real] at sq
  linarith only [gi,gj,sq,off i j ne,du]

end LongTails.Proofs.SeparableLogisticVirtualFace

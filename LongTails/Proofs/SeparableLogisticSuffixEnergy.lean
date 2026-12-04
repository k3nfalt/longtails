import LongTails.Proofs.SeparableLogisticIntervalEnergy

namespace LongTails.Proofs.SeparableLogisticSuffixEnergy

open LongTails.Proofs.SeparableLogisticIntervalEnergy
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma nested (x : ι → E) {B A : ℝ} (hB : 0 < B) (hx : ∀ i,‖x i‖ ≤ 1)
    (v : E) (hv : ∀ i,0 ≤ ⟪v,x i⟫) (s l : ℕ) (hs : ∀ i,0 ≤ ⟪point x B s,x i⟫)
    (hcut : ∀ j<l,(Fintype.card ι:ℝ)*Real.exp (-A) ≤ B*(mass x B (s+j))^2) :
    ⟪point x B (s+l)-v,point x B (s+l)-point x B s⟫ ≤
      ∑ j ∈ Finset.range l,(3*(mass x B (s+j))^2+2*(A/B)*mass x B (s+j)) := by
  let y := point x B (s+l)-v
  let z := point x B (s+l)-point x B s
  have hp := growth x v hB hx hv s l hcut
  have hs' := growth x (point x B s) hB hx hs s l hcut
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] at hs'
  have he : y-z=point x B s-v := by dsimp only [y,z]; abel
  have ht := norm_sub_sq_real y z
  rw [he] at ht
  change ‖y‖^2 ≤ _ at hp
  change ‖z‖^2 ≤ _ at hs'
  change ⟪y,z⟫ ≤ _
  linarith only [hp,hs',ht]

omit [Fintype ι] in
lemma packing {J : Type*} [Fintype J] (v : J → E) (u : E) (hu : ‖u‖=1)
    (b : J → ℝ) (hb : ∀ j,0 ≤ b j) (hm : ∀ j,b j ≤ ⟪u,v j⟫)
    (A : J → J → ℝ) (ha : ∀ i j,0 ≤ A i j) (hsym : ∀ i j,A i j=A j i)
    (hdot : ∀ i j,⟪v i,v j⟫ ≤ A i j) {K : ℝ} (hK : 0 ≤ K) (hrow : ∀ i,(∑ j,A i j) ≤ K) :
    ∑ i,(b i)^2 ≤ K := by
  classical
  let w := ∑ i,b i • v i
  let M := ∑ i,(b i)^2
  have hM : M ≤ ⟪u,w⟫ := by
    simp only [M,w,inner_sum,real_inner_smul_right,pow_two]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (hb i)
  have hnorm : M ≤ ‖w‖ := hM.trans (by simpa only [hu,one_mul] using real_inner_le_norm u w)
  have hC (i j : J) : 2*(b i*b j*⟪v i,v j⟫) ≤ (b i)^2*A i j+(b j)^2*A j i := by
    rw [hsym j i]
    nlinarith only [mul_le_mul_of_nonneg_left (hdot i j) (mul_nonneg (hb i) (hb j)),
      mul_nonneg (sq_nonneg (b i-b j)) (ha i j)]
  have hdouble := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => hC i j
  have hdiag : ∑ i,∑ j,(b i)^2*A i j ≤ M*K := by
    simp only [M,← Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
  have hnorm' : ∑ i,∑ j,b i*b j*⟪v i,v j⟫=‖w‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [real_inner_comm (v i) (v j)]
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at hdouble
  rw [hnorm',Finset.sum_comm (f:=fun i j => (b j)^2*A j i)] at hdouble
  simp only [Finset.mul_sum] at hdouble
  have hM₀ : 0 ≤ M := Finset.sum_nonneg fun i _ => sq_nonneg _
  change M ≤ K
  by_cases hpos : 0<M
  · apply le_of_mul_le_mul_left (a:=M) _ hpos
    nlinarith only [pow_le_pow_left₀ hM₀ hnorm 2,hdiag,hdouble]
  · linarith only [hM₀,hK,hpos]

end LongTails.Proofs.SeparableLogisticSuffixEnergy

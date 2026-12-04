import LongTails.Proofs.SeparableLogisticTriple
import LongTails.Proofs.SeparableLogisticCriticalRegion

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCriticalPulse

open SeparableLogisticTrajectory SeparableLogisticTriple SeparableLogisticCriticalRegion

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma pulse (x : ι → E) {i j k : ι} (C : Triple i j k) {B θ m δ a b q : ℝ}
    (hB : 0<B) (hθ : 0<θ) (hm : 0<m) (hm' : m≤1/2) (he : 1/(B*θ)≤δ)
    (hθm : θ≤m/10000) (hδ : δ≤m/10000)
    (H : Estimates (x i) (x j) (x k) a b q) (hxy : -(1/40:ℝ)≤⟪x i,x j⟫)
    (h₁ : m≤∑ l,weight x B 1 l) (h₂ : m≤∑ l,weight x B 2 l) :
    7/10<weight x B 1 k := by
  have hif : 11/40≤score x B 1 i := (C.first x B i) ▸ H.firstX
  have hjf : 11/40≤score x B 1 j := (C.first x B j) ▸ H.firstY
  have hkf : -(27/200:ℝ)≤score x B 1 k := by
    rw [C.first,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq]
    linarith only [H.xz.1,H.yz.1,H.zz]
  have ci := cold x hB hθ he 1 i (by linarith only [hif,hδ,hm'])
  have cj := cold x hB hθ he 1 j (by linarith only [hjf,hδ,hm'])
  have hp (l) : 0≤weight x B 1 l := Real.sigmoid_nonneg _
  rw [C.sum] at h₁ h₂
  by_contra! hk
  have c₂i : weight x B 2 i≤θ := by
    apply cold x hB hθ he
    rw [C.update x B 1 i,real_inner_self_eq_norm_sq,show ⟪x j,x i⟫=⟪x i,x j⟫ from real_inner_comm _ _,
      show ⟪x k,x i⟫=⟪x i,x k⟫ from real_inner_comm _ _]
    nlinarith only [hif,ci,cj,hδ,hθm,hm',hk,mul_nonneg (hp i) (sq_nonneg ‖x i‖),
      mul_le_mul_of_nonneg_left hxy (hp j),mul_le_mul_of_nonneg_left H.xz.1 (hp k)]
  have c₂j : weight x B 2 j≤θ := by
    apply cold x hB hθ he
    rw [C.update x B 1 j,real_inner_self_eq_norm_sq,show ⟪x k,x j⟫=⟪x j,x k⟫ from real_inner_comm _ _]
    nlinarith only [hjf,ci,cj,hδ,hθm,hm',hk,mul_nonneg (hp j) (sq_nonneg ‖x j‖),
      mul_le_mul_of_nonneg_left hxy (hp i),mul_le_mul_of_nonneg_left H.yz.1 (hp k)]
  have cz : weight x B 2 k≤θ := by
    apply cold x hB hθ he
    rw [C.update x B 1 k,real_inner_self_eq_norm_sq]
    have hz := mul_le_mul_of_nonneg_left H.zz (hp k)
    have hx := mul_le_mul_of_nonneg_left H.xz.1 (hp i)
    have hy := mul_le_mul_of_nonneg_left H.yz.1 (hp j)
    by_cases hhalf : 1/2≤weight x B 1 k
    · nlinarith only [hkf,hhalf,hz,hx,hy,ci,cj,hδ,hθm,hm']
    · have hz₁ : 0≤score x B 1 k := by
        by_contra! hn
        have HH := Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hB.le hn.le))
        rw [Real.sigmoid_zero] at HH
        exact hhalf (by simpa only [one_div,weight,score] using HH)
      nlinarith only [hz₁,hz,hx,hy,ci,cj,hδ,hθm,h₁,hm]
  linarith only [c₂i,c₂j,cz,h₂,hθm,hm]

lemma positive (x : ι → E) {i j k : ι} (C : Triple i j k) {B a b q : ℝ} (t : ℕ)
    (H : Estimates (x i) (x j) (x k) a b q) (hi : coeff x B t i=q*a) (hj : coeff x B t j=q*b)
    (hh : 7/10<weight x B 1 k) (h : ℕ) (hl : 2≤h) (ht : h≤t) :
    1/25<score x B h k := by
  have h₁ : -(27/200:ℝ)≤score x B 1 k := by
    rw [C.first,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq]
    linarith only [H.xz.1,H.yz.1,H.zz]
  have hf (l : ι) : coeff x B 1 l=1/2 := by simp [coeff,weight,point,one_div]
  have h₂ := coeff_mono x B k hl
  change coeff x B (1+1) k≤coeff x B h k at h₂
  rw [show coeff x B (1+1) k=coeff x B 1 k+weight x B 1 k by exact Finset.sum_range_succ _ _] at h₂
  have hk : 7/10≤coeff x B h k-coeff x B 1 k := by
    change coeff x B 1 k+weight x B 1 k≤coeff x B h k at h₂
    linarith only [hh,h₂]
  have nc (l) : 0≤coeff x B h l-coeff x B 1 l := sub_nonneg.mpr (coeff_mono x B l (by omega))
  have hm : coeff x B h i-coeff x B 1 i+(coeff x B h j-coeff x B 1 j)≤2/5 := by
    rw [hf,hf]
    nlinarith only [H.core,hi,hj,coeff_mono x B i ht,coeff_mono x B j ht]
  have he := congrArg (fun w => ⟪w,x k⟫) (point_interval x B 1 h)
  change ⟪point x B 1+∑ l,(coeff x B h l-coeff x B 1 l) • x l,x k⟫=⟪point x B h,x k⟫ at he
  rw [inner_add_left,sum_inner] at he
  simp only [real_inner_smul_left] at he
  rw [C.sum,real_inner_self_eq_norm_sq] at he
  change score x B 1 k+_=score x B h k at he
  nlinarith only [he,h₁,hm,hk,mul_le_mul_of_nonneg_right H.xz.1 (nc i),
    mul_le_mul_of_nonneg_right H.yz.1 (nc j),mul_le_mul_of_nonneg_right H.zz (nc k)]

end LongTails.Proofs.SeparableLogisticCriticalPulse

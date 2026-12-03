import LongTails.Proofs.SeparableLogisticAngles

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticAngles
open LongTails.Proofs.SeparableLogisticComparator
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCriticalGeometry

noncomputable def row {p : Params} (D : Data p) (i : Fin p.n) := p.R⁻¹ • signed D i

lemma row_norm {p : Params} (D : Instance p) (hR : 0 < p.R) (i : Fin p.n) :
    ‖row D.val i‖ ≤ 1 := by
  rw [row,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
  have h := mul_le_mul_of_nonneg_left ((norm_signed_le D.val i).trans_eq D.property.2) (inv_pos.mpr hR).le
  simpa [hR.ne'] using h

lemma row_pair {p : Params} (D : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ) (i j : Fin p.n) :
    2*(p.γ/p.R)^2-1 ≤ ⟪row D.val i,row D.val j⟫ := by
  simp only [row,real_inner_smul_left,real_inner_smul_right]
  have h := pair_dot D hγ i j
  field_simp
  nlinarith only [h]

lemma cone_margin {p : Params} (D : Instance p) (hR : 0 < p.R)
    (c : Fin p.n → ℝ) (hc : ∀ i,0 ≤ c i) (ht : 0 < ∑ i,c i) :
    (∑ i,c i)*(p.γ/p.R) ≤ ‖∑ i,c i • row D.val i‖ := by
  let e : Point p := EuclideanSpace.single (0 : Fin p.n) (1 : ℝ)
  have : Nonempty {u : Point p // ‖u‖=1} := ⟨⟨e,by simp [e]⟩⟩
  let W := ∑ i,c i • row D.val i
  have hlim : margin D.val ≤ p.R*‖W‖/(∑ i,c i) := by
    apply ciSup_le
    intro u
    rw [le_div_iff₀ ht]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left
        (ciInf_le (Finite.bddBelow_range (fun j => ⟪u.val,signed D.val j⟫)) i) (hc i))
    have he : (∑ i,c i*⟪u.val,signed D.val i⟫) = p.R*⟪u.val,W⟫ := by
      simp only [W,inner_sum,real_inner_smul_right,row,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp
    rw [← Finset.sum_mul,he] at h
    have hinner := real_inner_le_norm u.val W
    rw [u.property,one_mul] at hinner
    nlinarith only [h,mul_le_mul_of_nonneg_left hinner hR.le]
  rw [D.property.1,le_div_iff₀ ht] at hlim
  change _ ≤ ‖W‖
  rw [← mul_div_assoc,div_le_iff₀ hR]
  linarith

lemma three_margin {p : Params} (D : Instance p) (hR : 0 < p.R)
    (c : Fin p.n → ℝ) (hc : ∀ i,0 ≤ c i) (ht : ∑ i,c i=1)
    (i j : Fin p.n) : 3*(p.γ/p.R) ≤ ‖row D.val i+row D.val j+∑ k,c k • row D.val k‖ := by
  classical
  let b := fun k => (if k=i then (1:ℝ) else 0)+(if k=j then 1 else 0)+c k
  have hb (k) : 0 ≤ b k := by dsimp only [b]; split <;> split <;> linarith [hc k]
  have hs : ∑ k,b k=3 := by simp [b,Finset.sum_add_distrib,ht]; norm_num
  have hg := cone_margin D hR b hb (by rw [hs]; norm_num)
  rw [hs] at hg
  simpa [b,add_smul,Finset.sum_add_distrib,ite_smul] using hg

lemma weak_angles {p : Params} (D : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ)
    (c : Fin p.n → ℝ) (hc : ∀ i,0 ≤ c i) (ht : ∑ i,c i=1) (i j : Fin p.n)
    (δ : ℝ) (hi : ⟪∑ k,c k • row D.val k,row D.val i⟫ ≤ δ)
    (hj : ⟪∑ k,c k • row D.val k,row D.val j⟫ ≤ δ) :
    (9*(p.γ/p.R)^2-3-4*δ)/2 ≤ ⟪row D.val i,row D.val j⟫ := by
  let W := ∑ k,c k • row D.val k
  have h := pow_le_pow_left₀ (by positivity) (three_margin D hR c hc ht i j) 2
  change _ ≤ ‖row D.val i+row D.val j+W‖^2 at h
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,real_inner_comm W (row D.val i),
    real_inner_comm W (row D.val j)] at h
  change ⟪W,row D.val i⟫ ≤ δ at hi
  change ⟪W,row D.val j⟫ ≤ δ at hj
  have hw : ‖W‖≤1 := by
    apply (norm_sum_le _ _).trans
    rw [← ht]
    apply Finset.sum_le_sum
    intro k _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hc k)]
    simpa using (mul_le_mul_of_nonneg_left (row_norm D hR k) (hc k))
  nlinarith only [h,hi,hj,pow_le_pow_left₀ (norm_nonneg _) (row_norm D hR i) 2,
    pow_le_pow_left₀ (norm_nonneg _) (row_norm D hR j) 2,pow_le_pow_left₀ (norm_nonneg _) hw 2]

end LongTails.Proofs.SeparableLogisticCriticalGeometry

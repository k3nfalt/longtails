import LongTails.Proofs.SeparableLogisticTriple

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCriticalExit

open SeparableLogisticTrajectory SeparableLogisticTriple

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma active {P Q Z U V Z' S S' X Y G δ m θ : ℝ} (p : 0≤P) (q : 0≤Q) (z : 0≤Z)
    (pu : P≤1) (_qu : Q≤1) (u : 0≤U) (_v : 0≤V) (z₀ : Z≤θ) (z₁ : Z'≤θ)
    (s₀ : 0≤S) (s₁ : S'=S+P*Y+Q*X+Z*G)
    (hg : -(40*δ)≤Y) (hx : 19/20≤X) (hG : -1≤G)
    (h₀ : m≤P+Q+Z) (h₁ : m≤U+V+Z') (hm : 0<m) (hδ : 0≤δ)
    (hd : δ≤m/10000) (ht : θ≤m/10000) (cold : δ<S' → V≤θ) : m/4≤P+U := by
  by_contra! hh
  have hv : m/2≤V := by linarith only [p,hh,h₁,z₁,ht,hm]
  have hq : m/2≤Q := by linarith only [u,hh,h₀,z₀,ht,hm]
  have hs : δ<S' := by
    nlinarith only [s₀,s₁,hq,mul_le_mul_of_nonneg_left hg p,mul_le_mul_of_nonneg_left hx q,
      mul_le_mul_of_nonneg_left hG z,mul_le_mul_of_nonneg_right pu hδ,z₀,ht,hd,hm]
  linarith only [cold hs,hv,ht,hm]

lemma exit (x : ι → E) {i j k : ι} (C : Triple i j k) {B θ δ m : ℝ} (t : ℕ)
    (hB : 0<B) (hθ : 0<θ) (hm : 0<m) (he : 1/(B*θ)≤δ) (hδ : δ≤m/10000)
    (hθm : θ≤m/10000) (hδ' : 0≤δ) (hi : 19/20≤‖x i‖^2) (hj : 19/20≤‖x j‖^2)
    (hxy : -(40*δ)≤⟪x i,x j⟫) (hxz : -1≤⟪x k,x i⟫) (hyz : -1≤⟪x k,x j⟫)
    (fi : 0≤score x B t i) (fj : 0≤score x B t j)
    (h₀ : m≤∑ l,weight x B t l) (h₁ : m≤∑ l,weight x B (t+1) l)
    (cz : ∀ r, r≤2 → weight x B (t+r) k≤θ) : (∑ l,weight x B (t+2) l)<m := by
  let w := fun r l => weight x B (t+r) l
  have p (r l) : 0≤w r l := Real.sigmoid_nonneg _
  have u (r l) : w r l≤1 := Real.sigmoid_le_one _
  have cc : ⟪x j,x i⟫=⟪x i,x j⟫ := real_inner_comm _ _
  have ei (r) : score x B (t+r+1) i=score x B (t+r) i+w r i*‖x i‖^2+w r j*⟪x i,x j⟫+w r k*⟪x k,x i⟫ := by
    rw [C.update,cc,real_inner_self_eq_norm_sq]
  have ej (r) : score x B (t+r+1) j=score x B (t+r) j+w r i*⟪x i,x j⟫+w r j*‖x j‖^2+w r k*⟪x k,x j⟫ := by
    rw [C.update,real_inner_self_eq_norm_sq]
  have ei₀ := ei 0
  have ej₀ := ej 0
  have ei₁ := ei 1
  have ej₁ := ej 1
  simp only [Nat.add_zero] at ei₀ ej₀
  rw [Nat.add_assoc] at ei₁ ej₁
  change score x B (t+2) i=_ at ei₁
  change score x B (t+2) j=_ at ej₁
  rw [C.sum] at h₀ h₁ ⊢
  change m≤w 0 i+w 0 j+w 0 k at h₀
  change m≤w 1 i+w 1 j+w 1 k at h₁
  have co (l) := cold x hB hθ he (t+1) l
  have hI := active (p 0 i) (p 0 j) (p 0 k) (u 0 i) (u 0 j) (p 1 i) (p 1 j) (cz 0 (by decide))
    (cz 1 (by decide)) fj (ej 0) hxy hj hyz h₀ h₁ hm hδ' hδ hθm (co j)
  have hJ := active (p 0 j) (p 0 i) (p 0 k) (u 0 j) (u 0 i) (p 1 j) (p 1 i) (cz 0 (by decide))
    (cz 1 (by decide)) fi (by linarith only [ei₀] : score x B (t+1) i=score x B t i+
      w 0 j*⟪x i,x j⟫+w 0 i*‖x i‖^2+w 0 k*⟪x k,x i⟫) hxy hi hxz
    (by linarith only [h₀]) (by linarith only [h₁]) hm hδ' hδ hθm (co i)
  have finish (l r : ι) (X G : ℝ) (hX : 19/20≤X) (hG : -1≤G) (h : m/4≤w 0 l+w 1 l)
      (hstart : 0≤score x B t l)
      (hs : score x B (t+2) l=score x B t l+(w 0 l+w 1 l)*X+(w 0 r+w 1 r)*⟪x i,x j⟫+
        (w 0 k+w 1 k)*G) : weight x B (t+2) l≤θ := by
    apply cold x hB hθ he
    nlinarith only [hs,hstart,mul_le_mul_of_nonneg_right hX (add_nonneg (p 0 l) (p 1 l)),
      mul_le_mul_of_nonneg_right hxy (add_nonneg (p 0 r) (p 1 r)),mul_le_mul_of_nonneg_right hG
      (add_nonneg (p 0 k) (p 1 k)),mul_le_mul_of_nonneg_right (u 0 r) hδ',
      mul_le_mul_of_nonneg_right (u 1 r) hδ',cz 0 (by decide),cz 1 (by decide),h,hδ,hθm,hm]
  have ai := finish i j _ _ hi hxz hI fi (by nlinarith only [ei₀,ei₁])
  have aj := finish j i _ _ hj hyz hJ fj (by nlinarith only [ej₀,ej₁])
  linarith only [ai,aj,cz 2 le_rfl,hθm,hm]

end LongTails.Proofs.SeparableLogisticCriticalExit

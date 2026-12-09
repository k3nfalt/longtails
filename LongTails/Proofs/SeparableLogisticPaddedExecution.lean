import LongTails.Proofs.SeparableLogisticOrthogonalPadding

namespace LongTails.Proofs.SeparableLogisticPaddedExecution

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticSimplexFrame
open LongTails.Proofs.SeparableLogisticReplication
open LongTails.Proofs.SeparableLogisticOrthogonalPadding
open scoped RealInnerProductSpace

variable {p q : Params} {k r : ℕ}

noncomputable def project (e : Fin p.n ↪ Fin q.n) : Point q →ₗ[ℝ] Point p where
  toFun := pull e
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

lemma project_base (e : Fin p.n ↪ Fin q.n) (b : Fin q.n) (hb : ∀ i,e i ≠ b) :
    project e (base b)=0 := by
  have h := orth e b hb (pull e (base b))
  rw [real_inner_comm] at h
  change ⟪base b,push e (pull e (base b))⟫=0 at h
  rw [inner_push,real_inner_self_eq_norm_sq] at h
  change pull e (base b)=0
  simpa using h

lemma split_sum {M : Type*} [AddCommMonoid M]
    (f : Fin p.n × Fin k ⊕ Fin r ≃ Fin q.n) (a : Fin p.n → M) (b : M) :
    ∑ i : Fin q.n,(f.symm i).elim (fun j => a j.1) (fun _ => b) =
      k • ∑ i,a i + r • b := by
  rw [← f.sum_comp (fun i => (f.symm i).elim (fun j => a j.1) (fun _ => b))]
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.smul_sum]

lemma loss_bound (D : Data p) (e : Fin p.n ↪ Fin q.n) (b : Fin q.n)
    (f : Fin p.n × Fin k ⊕ Fin r ≃ Fin q.n) (w : Point q) :
    (((k:ℝ)*(p.n:ℝ))/(q.n:ℝ))*loss D (project e w) ≤ loss (dataset D e b f) w := by
  let l := fun i => Real.log (1+Real.exp (-⟪project e w,signed D i⟫))
  let v := Real.log (1+Real.exp (-⟪w,q.R • base b⟫))
  have hs (i : Fin q.n) : Real.log (1+Real.exp (-⟪w,signed (dataset D e b f) i⟫))=
      (f.symm i).elim (fun j => l j.1) (fun _ => v) := by
    change Real.log (1+Real.exp (-⟪w,rows D e b (f.symm i)⟫))=_
    cases f.symm i with
    | inl j =>
      change Real.log (1+Real.exp (-⟪w,push e (signed D j.1)⟫))=Real.log (1+Real.exp (-⟪pull e w,signed D j.1⟫))
      rw [inner_push]
    | inr j => rfl
  unfold loss
  simp_rw [hs]
  rw [split_sum f,nsmul_eq_mul,nsmul_eq_mul]
  change _* ((∑ i,l i)/(p.n:ℝ)) ≤ _
  have hp : (p.n:ℝ)≠0 := by exact_mod_cast p.n.ne_zero
  have hq : 0 < (q.n:ℝ) := by exact_mod_cast q.n.pos
  have hv : 0 ≤ v := Real.log_nonneg (by linarith [Real.exp_pos (-⟪w,q.R • base b⟫)])
  field_simp
  nlinarith only [mul_nonneg (Nat.cast_nonneg r) hv,mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hv)
    (Nat.cast_nonneg (p.n:ℕ))]

lemma gradient_map (D : Data p) (e : Fin p.n ↪ Fin q.n) (b : Fin q.n) (hb : ∀ i,e i ≠ b)
    (f : Fin p.n × Fin k ⊕ Fin r ≃ Fin q.n) (w : Point q) :
    project e (gradient (dataset D e b f) w)=
      (((k:ℝ)*(p.n:ℝ))/(q.n:ℝ)) • gradient D (project e w) := by
  let a := fun i => Real.sigmoid (-⟪project e w,signed D i⟫) • signed D i
  have hs (i : Fin q.n) :
      Real.sigmoid (-⟪w,signed (dataset D e b f) i⟫) • project e (signed (dataset D e b f) i)
      =(f.symm i).elim (fun j => a j.1) (fun _ => 0) := by
    change Real.sigmoid (-⟪w,rows D e b (f.symm i)⟫) • project e (rows D e b (f.symm i))=_
    cases f.symm i with
    | inl j =>
      change Real.sigmoid (-⟪w,push e (signed D j.1)⟫) • pull e (push e (signed D j.1))=_
      rw [inner_push,pull_push]; rfl
    | inr j =>
      change _ • project e (q.R • base b)=0
      rw [map_smul,project_base e b hb,smul_zero,smul_zero]
  simp only [gradient,map_neg,map_smul,map_sum,smul_neg]
  simp_rw [hs]
  rw [split_sum f,smul_zero,add_zero,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_smul]
  have hp : (p.n:ℝ)≠0 := by exact_mod_cast p.n.ne_zero
  congr 2
  field_simp

lemma misses_core (D : Instance p) (e : Fin p.n ↪ Fin q.n) (b : Fin q.n) (hb : ∀ i,e i ≠ b)
    (f : Fin p.n × Fin k ⊕ Fin r ≃ Fin q.n)
    (hk : 0 < k) (η : ℝ) (t : ℕ) (hε : q.ε ≤ (((k:ℝ)*(p.n:ℝ))/(q.n:ℝ))*p.ε)
    (hm : p.ε < loss D.val ((stoppedStep D.val (η*(((k:ℝ)*(p.n:ℝ))/(q.n:ℝ))))^[t] 0)) :
    q.ε < loss (dataset D.val e b f) ((stoppedStep (dataset D.val e b f) η)^[t] 0) := by
  let I := dataset D.val e b f
  let μ := ((k:ℝ)*(p.n:ℝ))/(q.n:ℝ)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hmap (j : ℕ) : project e ((step I η)^[j] 0)=(step D.val (η*μ))^[j] 0 := by
    induction j with
    | zero => exact (project e).map_zero
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',step,map_sub,map_smul,
        gradient_map D.val e b hb f,smul_smul,ih]; rfl
  have hfail (j : ℕ) (hj : j ≤ t) : q.ε < loss I ((step I η)^[j] 0) := by
    have h₃ : p.ε < loss D.val ((step D.val (η*μ))^[j] 0) := by
      by_contra! h; exact hm.not_ge (stopped_reaches D.val _ hj h)
    have h := loss_bound D.val e b f ((step I η)^[j] 0)
    rw [hmap] at h
    exact hε.trans_lt ((mul_lt_mul_of_pos_left h₃ hμ).trans_le h)
  change q.ε < loss I ((stoppedStep I η)^[t] 0)
  rw [stopped_of_miss I η t (fun j hj => hfail j hj.le)]
  exact hfail t le_rfl

lemma lift (D : Instance p) (e : Fin p.n ↪ Fin q.n) (b : Fin q.n) (hb : ∀ i,e i ≠ b)
    (f : Fin p.n × Fin k ⊕ Fin r ≃ Fin q.n) (hk : 0 < k) (hr : 0 < r)
    {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (hγ : 0 < p.γ) (hR : 0 < q.R)
    (hsq : a^2+g^2=1) (h₁ : a*p.γ=q.γ) (h₂ : g*q.R=q.γ) (hRq : p.R=q.R)
    (η : ℝ) (t : ℕ) (hε : q.ε ≤ (((k:ℝ)*(p.n:ℝ))/(q.n:ℝ))*p.ε)
    (hm : p.ε < loss D.val ((stoppedStep D.val (η*(((k:ℝ)*(p.n:ℝ))/(q.n:ℝ))))^[t] 0)) :
    ∃ I : Instance q,q.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let I := dataset D.val e b f
  exact ⟨⟨I,margin_eq D e b hb f hk hr ha hg hγ hR hsq h₁ h₂,radius_eq D e b f hr hR hRq⟩,
    misses_core D e b hb f hk η t hε hm⟩

end LongTails.Proofs.SeparableLogisticPaddedExecution

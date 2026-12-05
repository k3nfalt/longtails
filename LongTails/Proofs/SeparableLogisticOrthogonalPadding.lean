import LongTails.Proofs.SeparableLogisticRepeatedExecution
import LongTails.Proofs.SeparableLogisticAccuracyRange

namespace LongTails.Proofs.SeparableLogisticOrthogonalPadding

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticSimplexFrame
open LongTails.Proofs.SeparableLogisticReplication
open LongTails.Proofs.SeparableLogisticInstances
open scoped RealInnerProductSpace

variable {p q : Params} {k r : ℕ}

noncomputable def rows (D : Data p) (e : Fin p.n ↪ Fin q.n) (b : Fin q.n)
    (j : Fin p.n × Fin k ⊕ Fin r) : Point q :=
  j.elim (fun v => embed e (signed D v.1)) (fun _ => q.R • base b)

noncomputable def dataset (D : Data p) (e : Fin p.n ↪ Fin q.n) (b : Fin q.n)
    (f : Fin p.n × Fin k ⊕ Fin r ≃ Fin q.n) : Data q :=
  ⟨fun i => rows D e b (f.symm i),fun _ => true⟩

lemma orth (e : Fin p.n ↪ Fin q.n) (b : Fin q.n) (hb : ∀ i,e i ≠ b) (v : Point p) :
    ⟪embed e v,base b⟫=0 := by
  change ⟪∑ i,v i • base (e i),base b⟫=0
  simp [sum_inner,real_inner_smul_left,base_inner,hb]

lemma norm_pair (e : Fin p.n ↪ Fin q.n) (b : Fin q.n) (hb : ∀ i,e i ≠ b)
    (v : Point p) (t : ℝ) : ‖embed e v+t • base b‖^2=‖v‖^2+t^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,orth e b hb,LinearIsometry.norm_map]
  simp [norm_smul,base]

lemma min_le_norm (D : Instance p) (hγ : 0 < p.γ) (v : Point p) :
    minScore D.val v ≤ ‖v‖*p.γ := by
  by_cases hz : v=0
  · simp [hz,minScore]
  have hv := norm_pos_iff.mpr hz
  have h := minScore_ball D.val (by rw [D.property.1]; exact hγ.le) (‖v‖⁻¹ • v) (by simp [norm_smul,hv.ne'])
  rw [D.property.1] at h
  have hlow : minScore D.val v/‖v‖ ≤ minScore D.val (‖v‖⁻¹ • v) := by
    apply le_ciInf; intro i
    rw [real_inner_smul_left,← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (ciInf_le (Finite.bddBelow_range _) i) hv.le
  linarith only [(div_le_iff₀ hv).mp (hlow.trans h)]

lemma coordinate_sq (e : Fin p.n ↪ Fin q.n) (b : Fin q.n) (hb : ∀ i,e i ≠ b)
    (v : Point q) : ‖pull e v‖^2+⟪v,base b⟫^2 ≤ ‖v‖^2 := by
  let z := embed e (pull e v)+⟪v,base b⟫ • base b
  have hnorm := norm_pair e b hb (pull e v) ⟪v,base b⟫
  have hin : ⟪v,z⟫=‖pull e v‖^2+⟪v,base b⟫^2 := by
    change ⟪v,push e (pull e v)+⟪v,base b⟫ • base b⟫=_
    rw [inner_add_right,real_inner_smul_right,inner_push,real_inner_self_eq_norm_sq]; ring
  have hpos := sq_nonneg ‖v-z‖
  rw [norm_sub_sq_real,hin] at hpos
  change ‖z‖^2=_ at hnorm
  linarith

lemma radius_eq (D : Instance p) (e : Fin p.n ↪ Fin q.n) (b : Fin q.n)
    (f : Fin p.n × Fin k ⊕ Fin r ≃ Fin q.n) (hr : 0 < r) (hR : 0 < q.R) (hRq : p.R=q.R) :
    radius (dataset D.val e b f)=q.R := by
  refine radius_of_witness _ ?_ (f (.inr ⟨0,hr⟩)) ?_
  · intro i
    change ‖rows D.val e b (f.symm i)‖ ≤ q.R
    cases f.symm i with
    | inl v =>
      exact ((embed e).norm_map _).le.trans ((SeparableLogisticComparator.norm_signed_le D.val v.1).trans_eq (D.property.2.trans hRq))
    | inr j => simp [rows,norm_smul,base,abs_of_pos hR]
  · simp [dataset,rows,norm_smul,base,abs_of_pos hR]

lemma margin_eq (D : Instance p) (e : Fin p.n ↪ Fin q.n) (b : Fin q.n) (hb : ∀ i,e i ≠ b)
    (f : Fin p.n × Fin k ⊕ Fin r ≃ Fin q.n) (hk : 0 < k) (hr : 0 < r)
    {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (hγ : 0 < p.γ) (hR : 0 < q.R)
    (hsq : a^2+g^2=1) (h₁ : a*p.γ=q.γ) (h₂ : g*q.R=q.γ) :
    margin (dataset D.val e b f)=q.γ := by
  let I := dataset D.val e b f
  let : Nonempty {w : Point q // ‖w‖=1} := ⟨⟨base b,by simp [base]⟩⟩
  let : Nonempty {w : Point p // ‖w‖=1} := ⟨⟨base 0,by simp [base]⟩⟩
  have hrow (j : Fin p.n × Fin k ⊕ Fin r) : signed I (f j)=rows D.val e b j := by
    simp [I,dataset,signed]
  refine le_antisymm (ciSup_le (fun w => ?_)) (le_of_forall_lt (fun t ht => ?_))
  · let m := minScore I w.val
    have hm (j : Fin p.n × Fin k ⊕ Fin r) : m ≤ ⟪w.val,rows D.val e b j⟫ := by
      rw [← hrow]; exact ciInf_le (Finite.bddBelow_range _) _
    have hm₁ : m ≤ ‖pull e w.val‖*p.γ := by
      apply le_trans _ (min_le_norm D hγ _)
      apply le_ciInf; intro i
      exact (hm (.inl (i,⟨0,hk⟩))).trans_eq (inner_push e w.val (signed D.val i))
    have hm₂ := hm (.inr ⟨0,hr⟩)
    change m ≤ ⟪w.val,q.R • base b⟫ at hm₂
    rw [real_inner_smul_right] at hm₂
    change m ≤ q.γ
    by_contra! h
    have hx : a<‖pull e w.val‖ := lt_of_mul_lt_mul_right (by linarith only [h₁,h,hm₁]) hγ.le
    have hy : g<⟪w.val,base b⟫ := lt_of_mul_lt_mul_left (by nlinarith only [h₂,h,hm₂]) hR.le
    have hnorm := coordinate_sq e b hb w.val
    rw [w.property] at hnorm
    nlinarith only [hsq,hnorm,pow_lt_pow_left₀ hx ha.le (by decide : (2:ℕ)≠0),
      pow_lt_pow_left₀ hy hg.le (by decide : (2:ℕ)≠0)]
  · obtain ⟨t',htt,htq⟩ := exists_between ht
    apply lt_of_lt_of_le htt
    clear ht htt
    have ht' : t'/a < margin D.val := by rw [D.property.1,div_lt_iff₀ ha]; linarith
    obtain ⟨w,hw⟩ := exists_lt_of_lt_ciSup ht'
    let z := embed e (a • w.val)+g • base b
    have hz : ‖z‖=1 := by
      have hz' := norm_pair e b hb (a • w.val) g
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,w.property,mul_one,hsq] at hz'
      change ‖z‖^2=1 at hz'
      nlinarith only [hz',norm_nonneg z]
    apply le_trans _ (le_ciSup (bound I) (⟨z,hz⟩ : {v : Point q // ‖v‖=1}))
    apply le_ciInf; intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [hrow]
    cases j with
    | inl v =>
      change t' ≤ ⟪embed e (a • w.val)+g • base b,embed e (signed D.val v.1)⟫
      have hh : t'/a ≤ ⟪w.val,signed D.val v.1⟫ := hw.le.trans (ciInf_le (Finite.bddBelow_range _) _)
      have hzero : ⟪base b,embed e (signed D.val v.1)⟫=0 := (real_inner_comm _ _).trans (orth e b hb _)
      rw [inner_add_left,LinearIsometry.inner_map_map,real_inner_smul_left,real_inner_smul_left,
        hzero,mul_zero,add_zero]
      linarith only [(div_le_iff₀ ha).mp hh]
    | inr j =>
      change t' ≤ ⟪embed e (a • w.val)+g • base b,q.R • base b⟫
      rw [real_inner_smul_right,inner_add_left,orth e b hb,real_inner_smul_left,real_inner_self_eq_norm_sq]
      have hb' : ‖base b‖=1 := by simp [base]
      rw [hb']; nlinarith only [htq,h₂]

end LongTails.Proofs.SeparableLogisticOrthogonalPadding

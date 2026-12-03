import LongTails.Proofs.SeparableLogisticReplication

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticReplication
open LongTails.Proofs.SeparableLogisticExecution
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticRepeatedExecution

variable {p p' : Params} {m : ℕ}

def row (e : Fin p.n × Fin m ≃ Fin p'.n) (i : Fin p'.n) : Fin p.n := (e.symm i).1

lemma onto (e : Fin p.n × Fin m ≃ Fin p'.n) (hm : 0 < m) : Function.Surjective (row e) :=
  fun i => ⟨e (i,⟨0,hm⟩),by simp [row]⟩

lemma repeated_sum {M : Type*} [AddCommMonoid M] (e : Fin p.n × Fin m ≃ Fin p'.n) (f : Fin p.n → M) :
    ∑ i,f (row e i) = m • ∑ j,f j := by
  rw [← e.sum_comp (fun i => f (row e i)),Fintype.sum_prod_type]
  simp [row,Finset.smul_sum]

lemma loss_map (e : Fin p.n × Fin m ≃ Fin p'.n) (a : Fin p.n ↪ Fin p'.n) (hm : 0 < m)
    (D : Data p) (w : Point p) : loss (data D a (row e)) (embed a w)=loss D w := by
  have hn := Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_fin] at hn
  have hnr : (p'.n : ℝ)=(p.n : ℝ)*m := by exact_mod_cast hn.symm
  have hmn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold loss
  simp only [signed_data,LinearIsometry.inner_map_map]
  rw [repeated_sum e (fun i => Real.log (1+Real.exp (-⟪w,signed D i⟫))),hnr,nsmul_eq_mul]
  field_simp

lemma gradient_map (e : Fin p.n × Fin m ≃ Fin p'.n) (a : Fin p.n ↪ Fin p'.n) (hm : 0 < m)
    (D : Data p) (w : Point p) : gradient (data D a (row e)) (embed a w)=embed a (gradient D w) := by
  have hn := Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_fin] at hn
  have hnr : (p'.n : ℝ)=(p.n : ℝ)*m := by exact_mod_cast hn.symm
  have hmn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold gradient
  simp only [signed_data,LinearIsometry.inner_map_map,map_neg,map_smul,map_sum]
  rw [repeated_sum e (fun i => Real.sigmoid (-⟪w,signed D i⟫) • embed a (signed D i)),hnr,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  congr 1
  have hh : ((p.n : ℝ)*m)⁻¹*m=(p.n : ℝ)⁻¹ := by field_simp
  rw [hh]

lemma stopped_map (e : Fin p.n × Fin m ≃ Fin p'.n) (a : Fin p.n ↪ Fin p'.n) (hm : 0 < m)
    (he : p'.ε=p.ε) (D : Data p) (η : ℝ) (t : ℕ) :
    (stoppedStep (data D a (row e)) η)^[t] 0 = embed a ((stoppedStep D η)^[t] 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    unfold stoppedStep
    rw [loss_map e a hm,he]
    split
    · rfl
    · simp only [step,gradient_map e a hm,map_sub,map_smul]

lemma repeat_instance (e : Fin p.n × Fin m ≃ Fin p'.n) (hm : 0 < m)
    (hg : 0 < p.γ) (he : p'.ε=p.ε) (hγ : p'.γ=p.γ) (hR : p'.R=p.R)
    (D : Instance p) (η : ℝ) :
    ∃ I : Instance p', ∀ t, loss I.val ((stoppedStep I.val η)^[t] 0)=loss D.val ((stoppedStep D.val η)^[t] 0) := by
  let a : Fin p.n ↪ Fin p'.n := ⟨fun i => e (i,⟨0,hm⟩),fun _ _ h => congrArg Prod.fst (e.injective h)⟩
  let I := data D.val a (row e)
  have hM : margin I=p'.γ := (margin_data D.val (by rw [D.property.1]; exact hg.le) a (onto e hm)).trans
    (D.property.1.trans hγ.symm)
  refine ⟨⟨I,hM,(radius_data D.val a (onto e hm)).trans (D.property.2.trans hR.symm)⟩,?_⟩
  intro t
  change loss I ((stoppedStep I η)^[t] 0)=_
  dsimp only [I]; rw [stopped_map e a hm he,loss_map e a hm]

end LongTails.Proofs.SeparableLogisticRepeatedExecution

import LongTails.Proofs.SeparableLogisticPeriodicSchedule

namespace LongTails.Proofs.SeparableLogisticPeriodicMix

open SeparableLogisticPeriodicSpill SeparableLogisticPeriodicSchedule SeparableLogisticPeriodicProgram
open SeparableLogisticPeriodicCalibration SeparableLogisticPeriodicReplay SeparableLogisticPeriodicExtended

variable {T r:ℕ} {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (S:Schedule T r ι κ)

noncomputable def G (g:A ι κ r→A ι κ r→ℝ) (σ:ℝ) (v:Controller T r ι κ) (i j:A ι κ r) := g i j+σ*delta S v i j
noncomputable def bias (b:A ι κ r→ℝ) (σ:ℝ) (v:Controller T r ι κ) (i:A ι κ r) := b i+σ*offset S v i

omit [Fintype ι] [Fintype κ] in
lemma zero_d (i j:A ι κ r) : delta S 0 i j=0 := by
  rcases i with i|(i|i) <;> rcases j with j|(j|j) <;> simp [delta,matrix,cross,change,restrictV]

lemma zero_b (i:A ι κ r) : offset S 0 i=0 := by
  cases i with
  | inl i=>rfl
  | inr j=>
    change 0-(∑k,past S.a S.row (S.when_ j) k*delta S 0 k (.inr j))=0
    simp [zero_d]

omit [Fintype ι] [Fintype κ] in
lemma diag (g:A ι κ r→A ι κ r→ℝ) (σ:ℝ) (v:Controller T r ι κ) (i:A ι κ r) :
    G S g σ v i i=g i i := by rcases i with i|(i|i) <;> simp [G,delta,matrix,cross]

omit [Fintype ι] [Fintype κ] in
lemma symm (g:A ι κ r→A ι κ r→ℝ) (σ:ℝ) (v:Controller T r ι κ) (h:∀i j,g i j=g j i) (i j:A ι κ r) :
    G S g σ v i j=G S g σ v j i := by
  unfold G delta matrix
  rw [h i j,symmetric S.marker _ i j]

lemma base_mix (g:A ι κ r→A ι κ r→ℝ) (b:A ι κ r→ℝ) (σ:ℝ) (v:Controller T r ι κ) (t:Fin T) (i:A ι κ r) :
    base (bias S b σ v) S.a S.row (G S g σ v) t i=
      base b S.a S.row g t i+σ*base (offset S v) S.a S.row (delta S v) t i := by
  unfold base G bias
  simp only [mul_add,Finset.mul_sum]
  have cell s:(if s<t then S.a s*(g (S.row s) i)+S.a s*(σ*delta S v (S.row s) i) else 0)=
      (if s<t then S.a s*g (S.row s) i else 0)+σ*(if s<t then S.a s*delta S v (S.row s) i else 0) := by
    split <;>ring
  simp_rw [cell,Finset.sum_add_distrib];ring

lemma effects (g:A ι κ r→A ι κ r→ℝ) (b:A ι κ r→ℝ) {σ P:ℝ} (sp:0≤σ) (pp:0≤P)
    (mass:∑s,S.a s≤P) (v w:Controller T r ι κ) :
    (∀i j,|G S g σ v i j-G S g σ w i j|≤2*σ*‖v-w‖) ∧
    (∀i,|bias S b σ v i-bias S b σ w i|≤(1+2*P)*σ*‖v-w‖) ∧
    ∀t i,|base (bias S b σ v) S.a S.row (G S g σ v) t i-base (bias S b σ w) S.a S.row (G S g σ w) t i|≤(1+4*P)*σ*‖v-w‖ := by
  obtain ⟨d,f,k⟩:=control S v w pp mass
  refine ⟨fun i j=>?_,fun i=>?_,fun t i=>?_⟩
  · simp only [G,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_nonneg sp]
    exact (mul_le_mul_of_nonneg_left (d i j) sp).trans_eq (by ring)
  · simp only [bias,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_nonneg sp]
    exact (mul_le_mul_of_nonneg_left (f i) sp).trans_eq (by ring)
  · rw [base_mix,base_mix,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_nonneg sp]
    exact (mul_le_mul_of_nonneg_left (k t i) sp).trans_eq (by ring)

lemma baseline (g:A ι κ r→A ι κ r→ℝ) (b:A ι κ r→ℝ) (σ:ℝ) :
    G S g σ 0=g ∧ bias S b σ 0=b := by
  constructor
  · funext i j;simp [G,zero_d]
  · funext i;simp [bias,zero_b]

end LongTails.Proofs.SeparableLogisticPeriodicMix

import LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleLoss

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.GroupedWeights
open LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticSampleCounts LongTails.Proofs.SeparableLogisticLevelWeights
variable {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

noncomputable def freq (f : Site k→ℝ) (μ ν P θ : ℝ) : Groups k→ℝ :=
  Sum.elim (Sum.elim (fun j => (μ/2)*f j.2.1) (fun _ => ν/2)) (Sum.elim (fun _ => 4*P) (fun _ => θ))

lemma exact_freq (n : ℕ) (hn : 512≤n) (hk : k+1≤n/256) (i : Groups k) :
    freq (fun i => prob k (n/256) i.1) ((copiesCore k n:ℝ)/n) ((copiesGate n:ℝ)/n)
      ((mover n:ℝ)/(4*n)) ((seed k n:ℝ)/n) i=(count k n i:ℝ)/n := by
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have sc : 0<(sumCount k (n/256):ℝ) := (show (0:ℝ)<(n/256:ℕ) by exact_mod_cast (show 0<n/256 by omega)).trans_le (total hk).1
  rcases i with ((⟨j,i,b⟩|⟨j,b⟩)|(⟨j,b⟩|⟨⟩))
  · simp [freq,copiesCore,count,prob,Nat.cast_mul];field_simp;ring
  · simp [freq,copiesGate,count,Nat.cast_mul];ring
  · simp [freq,count];field_simp
  · rfl

omit [Module ℝ E] in
lemma components (A : Groups k→E) :
    (∑ i,A i)=(∑ i : Site k,∑ j : Bool,∑ b : Bool,A (.inl (.inl (j,i,b))))+
      (∑ j : Bool,∑ b : Bool,A (.inl (.inr (j,b))))+(∑ j : Bool,∑ b : Bool,A (.inr (.inl (j,b))))+A (.inr (.inr ())) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,Fintype.sum_bool,Finset.sum_add_distrib];abel

lemma weighted (A : Groups k→E) (q : Groups k→ℝ) (f : Site k→ℝ) (h μ ν P θ : ℝ) :
    (∑ i,(h*freq f μ ν P θ i*q i) • A i)=
    (∑ i : Site k,∑ j : Bool,∑ b : Bool,(h*(μ/2*f i)*q (.inl (.inl (j,i,b)))) • A (.inl (.inl (j,i,b))))+
    (∑ j : Bool,∑ b : Bool,(h*(ν/2)*q (.inl (.inr (j,b)))) • A (.inl (.inr (j,b))))+
    (∑ j : Bool,∑ b : Bool,(h*(4*P)*q (.inr (.inl (j,b)))) • A (.inr (.inl (j,b))))+
    (h*θ*q (.inr (.inr ()))) • A (.inr (.inr ())) := components _

end LongTails.Proofs.SeparableLogisticExtremeMargin.GroupedWeights

import LongTails.Proofs.SeparableLogisticBoxInverse

namespace LongTails.Proofs.SeparableLogisticPeriodicSpill

abbrev Input (τ ι:Type*) := (τ ⊕ (τ × ι))→ℝ

variable {T:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]

noncomputable def spill (p:Input (Fin T) ι) (G:ι→ι→ℝ) (ν:ℝ) (row:Fin T→ι) (t:Fin T) (i:ι) : ℝ :=
  ν*∑ s:Fin T,∑ j:ι,if s<t ∧ j≠row s then p (.inr (s,j))*G j i else 0

omit [DecidableEq ι] in
lemma terms (F:Fin T→ι→ℝ) {A:ℝ} (bound:∀ s j,|F s j|≤A) :
    |∑s,∑j,F s j|≤(T:ℝ)*(Fintype.card ι)*A := by
  have sum (s:Fin T): |∑j,F s j|≤(Fintype.card ι)*A := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>bound s j)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have raw:=Finset.sum_le_sum (s:=Finset.univ) (fun s _=>sum s)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using raw

lemma bound (p:Input (Fin T) ι) (G:ι→ι→ℝ) (ν:ℝ) (row:Fin T→ι) (t:Fin T) (i:ι)
    (pn:∀ k,|p k|≤1) (gn:∀ j k,|G j k|≤1) (nn:0≤ν) :
    |spill p G ν row t i|≤ν*(T*(Fintype.card ι):ℝ) := by
  dsimp only [spill];rw [abs_mul,abs_of_nonneg nn];apply mul_le_mul_of_nonneg_left _ nn
  apply (terms _ (A:=1) (fun s j=>?_)).trans_eq (mul_one _)
  split
  next _=>rw [abs_mul];exact (mul_le_mul (pn _) (gn _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  next _=>norm_num

lemma diff (p w:Input (Fin T) ι) (G H:ι→ι→ℝ) (ν:ℝ) {K:ℝ} (row:Fin T→ι) (t:Fin T) (i:ι)
    (wn:∀ k,|w k|≤1) (gn:∀ j k,|G j k|≤1) (nn:0≤ν) (kn:0≤K)
    (lip:∀ j k,|G j k-H j k|≤K*‖p-w‖) :
    |spill p G ν row t i-spill w H ν row t i|≤ν*(T*(Fintype.card ι):ℝ)*(1+K)*‖p-w‖ := by
  have one (s:Fin T) (j:ι) :
      |(if s<t ∧ j≠row s then p (.inr (s,j))*G j i else 0)-
        (if s<t ∧ j≠row s then w (.inr (s,j))*H j i else 0)|≤(1+K)*‖p-w‖ := by
    split
    next h=>
      rw [show p (.inr (s,j))*G j i-w (.inr (s,j))*H j i=
        (p (.inr (s,j))-w (.inr (s,j)))*G j i+w (.inr (s,j))*(G j i-H j i) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      have dw : |p (.inr (s,j))-w (.inr (s,j))|≤‖p-w‖:=norm_le_pi_norm (p-w) _
      nlinarith only [mul_le_mul dw (gn j i) (abs_nonneg _) (norm_nonneg _),
        mul_le_mul (wn (.inr (s,j))) (lip j i) (abs_nonneg _) zero_le_one]
    next h=>simp only [sub_zero,abs_zero];positivity
  unfold spill;rw [←mul_sub,←Finset.sum_sub_distrib];simp_rw [←Finset.sum_sub_distrib]
  rw [abs_mul,abs_of_nonneg nn]
  calc
    _ ≤ ν*((T:ℝ)*(Fintype.card ι)*((1+K)*‖p-w‖)) := mul_le_mul_of_nonneg_left (terms _ one) nn
    _ = _ := by ring

end LongTails.Proofs.SeparableLogisticPeriodicSpill

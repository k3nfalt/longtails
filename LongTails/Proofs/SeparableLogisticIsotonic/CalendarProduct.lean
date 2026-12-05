import LongTails.Proofs.SeparableLogisticIsotonic.CoarseSplice

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarProduct
noncomputable section
open LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def mass (U D : E) (p s : ℝ) := p+s*⟪U,U⟫-⟪U,D⟫

def macroRow (U D : E) (b : F) (p s : ℝ) :=
  (mass U D p s)⁻¹ • combine (s • U-D) (p • b)

def cut (U D : E) (p s β : ℝ) := (⟪D,s • U-D⟫+p*β)/mass U D p s

lemma fires (U D : E) (b Q : F) {p s : ℝ} (hp : 0 < mass U D p s) :
    combine D Q + mass U D p s • macroRow U D b p s = combine (s • U) (Q+p • b) := by
  rw [macroRow,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  apply WithLp.ofLp_injective 2
  simp [combine]

lemma separates (U D : E) (V b : F) {p s : ℝ} (hp : 0 < mass U D p s) (sep : ⟪V,b⟫ = 1) :
    ⟪combine U V,macroRow U D b p s⟫ = 1 := by
  rw [macroRow,real_inner_smul_right,dot,inner_sub_right,real_inner_smul_right,real_inner_smul_right,sep,mul_one]
  unfold mass at *
  field_simp
  ring

lemma read (U D P : E) (Q b : F) (p s β : ℝ) :
    ⟪combine P Q,macroRow U D b p s⟫-cut U D p s β =
      (⟪D-P,D⟫-s*⟪D-P,U⟫+p*(⟪Q,b⟫-β))/mass U D p s := by
  rw [macroRow,real_inner_smul_right,dot,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    cut,inner_sub_right,real_inner_smul_right,inner_sub_left,inner_sub_left]
  ring

lemma support (U D P : E) (Q b : F) {p s β G S Δ : ℝ}
    (hp : 0 < mass U D p s) (p0 : 0 ≤ p) (sn : 0 ≤ s)
    (terminal : Δ ≤ ⟪D-P,D⟫) (sep : ⟪D-P,U⟫ ≤ S) (inactive : G ≤ ⟪Q,b⟫-β) :
    (Δ-s*S+p*G)/mass U D p s ≤ ⟪combine P Q,macroRow U D b p s⟫-cut U D p s β := by
  rw [read]
  apply div_le_div_of_nonneg_right _ hp.le
  linarith only [terminal,mul_le_mul_of_nonneg_left sep sn,mul_le_mul_of_nonneg_left inactive p0]

lemma after (U D : E) (Q b : F) {p s β ell G : ℝ} (hp : 0 < mass U D p s)
    (p0 : 0 ≤ p) (tail : G ≤ ⟪Q,b⟫-β) (kind : s=0 ∨ s=ell)
    (space : ell*⟪U,D⟫ ≤ ⟪D,D⟫) :
    p*G/mass U D p s ≤ ⟪combine (ell • U) Q,macroRow U D b p s⟫-cut U D p s β := by
  rw [read]
  apply div_le_div_of_nonneg_right _ hp.le
  have slack : 0 ≤ ⟪D-ell • U,D⟫-s*⟪D-ell • U,U⟫ := by
    rcases kind with h|h
    · rw [h,zero_mul,sub_zero,inner_sub_left,real_inner_smul_left];linarith only [space]
    · rw [h,←real_inner_smul_right,←inner_sub_right]
      exact real_inner_self_nonneg
  linarith only [slack,mul_le_mul_of_nonneg_left tail p0]

lemma exitGap (U P : E) (Q D : F) {ell S Δ : ℝ} (ln : 0 ≤ ell)
    (price : ⟪P,U⟫ ≤ S) (gap : Δ ≤ ⟪D-Q,D⟫) :
    Δ-ell*S ≤ ⟪combine (ell • U) D-combine P Q,combine (ell • U) D⟫ := by
  rw [inner_sub_left,dot,dot,real_inner_smul_right]
  have nn : 0 ≤ ⟪ell • U,ell • U⟫ := real_inner_self_nonneg
  rw [real_inner_smul_right] at nn
  rw [real_inner_smul_right,inner_sub_left] at *
  linarith only [gap,nn,mul_le_mul_of_nonneg_left price ln]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarProduct

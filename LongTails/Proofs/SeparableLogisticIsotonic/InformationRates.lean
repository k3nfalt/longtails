import LongTails.Proofs.SeparableLogisticIsotonic.LogisticInformation

namespace LogisticRenewal.Information
noncomputable section
open LongTails.Proofs.SeparableLogisticTrajectory
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι]

def m (x : ι→E) (B : ℝ) (j : ℕ) : ℝ := ∑ i,weight x B j i
def O (x : ι→E) (B : ℝ) (j : ℕ) : ℝ := ∑ i,odds x B j i
def C (x : ι→E) (B : ℝ) (a l : ℕ) (i : ι) : ℝ := ∑ j ∈ Finset.range l,weight x B (a+j) i
def S (x : ι→E) (B : ℝ) (a l : ℕ) : ℝ := ∑ i,C x B a l i
def rate (x : ι→E) (B : ℝ) (a l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range l,∑ i,weight x B (a+j) i*Real.log
    ((weight x B (a+j) i/m x B (a+j))/(C x B a l i/S x B a l))
def divergence (x : ι→E) (B : ℝ) (a l t : ℕ) : ℝ :=
  ∑ i,C x B a l i*Real.log ((C x B a l i/S x B a l)/(odds x B t i/O x B t))
def tax (x : ι→E) (B : ℝ) (a l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range l,∑ i, weight x B (a+j) i*(-Real.log (1-weight x B (a+j) i))

lemma op (x : ι→E) (B : ℝ) (t : ℕ) : 0<O x B t := Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty
lemma mp (x : ι→E) (B : ℝ) (t : ℕ) : 0<m x B t := Finset.sum_pos (fun _ _=>Real.sigmoid_pos _) Finset.univ_nonempty
omit [Nonempty ι] in
lemma cp (x : ι→E) (B : ℝ) (a l : ℕ) (hl : 0<l) (i : ι) : 0<C x B a l i :=
  Finset.sum_pos (fun _ _=>Real.sigmoid_pos _) ⟨0,Finset.mem_range.mpr hl⟩
lemma sp (x : ι→E) (B : ℝ) (a l : ℕ) (hl : 0<l) : 0<S x B a l :=
  Finset.sum_pos (fun i _=>cp x B a l hl i) Finset.univ_nonempty

omit [Nonempty ι] in
lemma unfoldDiv (x : ι→E) (B : ℝ) (a l t : ℕ) : divergence x B a l t=
    ∑ j ∈ Finset.range l,∑ i,weight x B (a+j) i*Real.log ((C x B a l i/S x B a l)/(odds x B t i/O x B t)) := by
  unfold divergence
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [C,Finset.sum_mul]

theorem mutual_energy (x : ι→E) (B : ℝ) (a l : ℕ) (hl : 0<l) :
    2*rate x B a l+divergence x B a l a+divergence x B a l (a+l)+2*tax x B a l =
    B*∑ j ∈ Finset.range l,‖jump (point x B) (a+j)‖^2+
    ∑ j ∈ Finset.range l,m x B (a+j)*Real.log ((O x B a*O x B (a+l))/(m x B (a+j))^2) := by
  rw [←exact,unfoldDiv,unfoldDiv,rate,tax]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [m,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (∑ i,weight x B (a+j) i)=m x B (a+j) from rfl]
  have hp : 0<weight x B (a+j) i := Real.sigmoid_pos _
  have oo (t : ℕ) : 0<odds x B t i:=Real.exp_pos _
  have om:=mp x B (a+j)
  have sa:=sp x B a l hl
  have cc:=cp x B a l hl i
  have oa:=op x B a
  have ot:=op x B (a+l)
  rw [Real.log_div (div_pos hp om).ne' (div_pos cc sa).ne',
    Real.log_div (div_pos cc sa).ne' (div_pos (oo a) oa).ne',
    Real.log_div (div_pos cc sa).ne' (div_pos (oo (a+l)) ot).ne',
    Real.log_div (mul_pos oa ot).ne' (pow_pos om 2).ne',
    Real.log_div hp.ne' om.ne',Real.log_div cc.ne' sa.ne',
    Real.log_div (oo a).ne' oa.ne',Real.log_div (oo (a+l)).ne' ot.ne',
    Real.log_div hp.ne' (oo a).ne',Real.log_div hp.ne' (oo (a+l)).ne',
    Real.log_mul oa.ne' ot.ne',Real.log_pow]
  ring

lemma divergence_nn (x : ι→E) (B : ℝ) (a l t : ℕ) (hl : 0<l) : 0≤divergence x B a l t := by
  have sp':=sp x B a l hl
  have op':=op x B t
  have each i : C x B a l i - (S x B a l/O x B t)*odds x B t i ≤
    C x B a l i * Real.log ((C x B a l i/S x B a l)/(odds x B t i/O x B t)) := by
    have p:=cp x B a l hl i
    have a' : 0<odds x B t i:=Real.exp_pos _
    let z := (C x B a l i/S x B a l)/(odds x B t i/O x B t)
    have zp : 0<z := div_pos (div_pos p sp') (div_pos a' op')
    have log:=Real.log_le_sub_one_of_pos (inv_pos.mpr zp)
    rw [Real.log_inv] at log
    have k:=mul_le_mul_of_nonneg_left log p.le
    have id : C x B a l i * z⁻¹=(S x B a l/O x B t)*odds x B t i := by dsimp [z];field_simp
    change _≤C x B a l i*Real.log z
    nlinarith only [k,id]
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,show (∑ i,C x B a l i)=S x B a l from rfl,
    show (∑ i,odds x B t i)=O x B t from rfl,div_mul_cancel₀ _ op'.ne',sub_self] at sum
  exact sum

omit [Nonempty ι] in
lemma tax_nn (x : ι→E) (B : ℝ) (a l : ℕ) : 0≤tax x B a l := by
  apply Finset.sum_nonneg; intro j _
  apply Finset.sum_nonneg; intro i _
  have p : 0<weight x B (a+j) i := Real.sigmoid_pos _
  have q : weight x B (a+j) i<1 := Real.sigmoid_lt_one _
  exact mul_nonneg p.le (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith)))

end
end LogisticRenewal.Information

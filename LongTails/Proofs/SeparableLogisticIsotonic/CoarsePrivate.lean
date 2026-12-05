import LongTails.Proofs.SeparableLogisticIsotonic.CoarseFlag
namespace LogisticRenewal.Motif
noncomputable section
open scoped RealInnerProductSpace
variable {m n:ℕ}
abbrev Space (n:ℕ):=EuclideanSpace ℝ (Fin n)
def tab (f:Fin n→ℝ):Space n:=WithLp.toLp 2 f

lemma tab_dot (f g:Fin n→ℝ): ⟪tab f,tab g⟫=∑i,f i*g i:=by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)

def finePrivate (d : ℝ) (i:Fin n) : WithLp 2 (Space n × Space m) :=
  combine (EuclideanSpace.single i d) 0

def outerPrivate (d : ℝ) (C : Fin m→Fin n→ℝ) (j:Fin m) : WithLp 2 (Space n × Space m) :=
  combine (tab (fun i=>d*C j i)) (EuclideanSpace.single j d)
def bias (d : ℝ) (C : Fin m→Fin n→ℝ) (b : Fin n→ℝ) (p : Fin m→ℝ) :=
  combine (tab (fun i=>b i/d)) (tab (fun j=>(p j-∑i,C j i*b i)/d))

lemma single_read (f:Fin n→ℝ) (i:Fin n) (d:ℝ) : ⟪tab f,EuclideanSpace.single i d⟫=f i*d:=by
  rw [real_inner_comm,EuclideanSpace.inner_single_left];simp [tab,mul_comm]

lemma bias_fine {d:ℝ} (dp:0<d) (C : Fin m→Fin n→ℝ) (b : Fin n→ℝ) (p : Fin m→ℝ) (i:Fin n) :
    ⟪bias d C b p,finePrivate d i⟫=b i:=by
  rw [bias,finePrivate,dot,single_read,inner_zero_right,add_zero,div_mul_cancel₀ _ dp.ne']

lemma bias_outer {d:ℝ} (dp:0<d) (C : Fin m→Fin n→ℝ) (b : Fin n→ℝ) (p : Fin m→ℝ) (j:Fin m) :
    ⟪bias d C b p,outerPrivate d C j⟫=p j:=by
  rw [bias,outerPrivate,dot,tab_dot,single_read,div_mul_cancel₀ _ dp.ne']
  have elem i : b i/d*(d*C j i)=C j i*b i:=by field_simp
  simp_rw [elem];ring

lemma bias_bound {d F P : ℝ} (_dp:0<d) (C : Fin m→Fin n→ℝ)
    (b : Fin n→ℝ) (p : Fin m→ℝ) (fineBound:∀i,|b i|≤F) (outerBound:∀j,|p j|≤P)
    (F0:0≤F) (sumBound:∀j,∑i,|C j i|≤1) :
    ‖bias d C b p‖^2≤(n*F^2+m*(P+F)^2)/d^2:=by
  have int (j:Fin m) : |∑i,C j i*b i|≤F:=by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    simp_rw [abs_mul]
    apply (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (fineBound i) (abs_nonneg (C j i)))).trans
    rw [←Finset.sum_mul];simpa using mul_le_mul_of_nonneg_right (sumBound j) F0
  have qs j : |p j-∑i,C j i*b i|≤P+F:=(abs_sub _ _).trans (add_le_add (outerBound j) (int j))
  have sqb {x y:ℝ} (hy:|x|≤y): (x/d)*(x/d)≤y^2/d^2:=by
    rw [←pow_two,div_pow];apply div_le_div_of_nonneg_right _ (sq_nonneg d)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hy 2
  rw [←real_inner_self_eq_norm_sq (bias d C b p),bias,dot,tab_dot,tab_dot]
  have le1:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>sqb (fineBound i))
  have le2:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>sqb (qs j))
  apply (add_le_add le1 le2).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
end
end LogisticRenewal.Motif

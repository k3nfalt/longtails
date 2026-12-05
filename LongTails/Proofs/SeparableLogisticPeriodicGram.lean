import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticPeriodicGram

open scoped RealInnerProductSpace MatrixOrder

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def energy (G:Matrix ι ι ℝ) (x:ι→ℝ) : ℝ := ∑i,∑j,x i*G i j*x j

omit [DecidableEq ι] in
lemma perturb (G H:Matrix ι ι ℝ) {δ e:ℝ} (hp:0≤e)
    (size:∀i j,|H i j-G i j|≤e) (gap:e*Fintype.card ι≤δ)
    (coercive:∀x,δ*(∑i,(x i)^2)≤energy G x) (sym:∀i j,H i j=H j i) :
    H.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j;exact sym j i
  · intro x
    have cell i j : x i*G i j*x j-e*((x i)^2+(x j)^2)/2≤x i*H i j*x j := by
      have v:=mul_le_mul_of_nonneg_left (size i j) (abs_nonneg (x i))
      have u:=mul_le_mul_of_nonneg_right v (abs_nonneg (x j))
      have z:=le_abs_self (-(x i*(H i j-G i j)*x j))
      rw [abs_neg,abs_mul,abs_mul] at z
      nlinarith only [z,u,mul_nonneg hp (sq_nonneg (|x i|-|x j|)),sq_abs (x i),sq_abs (x j),
        congrArg (fun a:ℝ=>e*a) (sq_abs (x i)),congrArg (fun a:ℝ=>e*a) (sq_abs (x j))]
    have total:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>cell i j))
    have pen:(∑i:ι,∑j:ι,e*((x i)^2+(x j)^2)/2)=(e*Fintype.card ι)*(∑i,(x i)^2) := by
      simp_rw [show ∀i j,e*((x i)^2+(x j)^2)/2=e/2*(x i)^2+e/2*(x j)^2 by intros;ring,Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,mul_assoc]
      ring
    simp only [Finset.sum_sub_distrib,pen] at total
    have hn:=mul_le_mul_of_nonneg_right gap (Finset.sum_nonneg (s:=Finset.univ) (fun i _=>sq_nonneg (x i)))
    have out:0≤energy H x:=by unfold energy at *;linarith only [total,coercive x,hn]
    simpa [energy,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc] using out

section Certificate

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq ι] in
lemma gram_energy (v:ι→E) (x:ι→ℝ) :
    energy (fun i j=>⟪v i,v j⟫) x=‖∑i,x i • v i‖^2 := by
  rw [←real_inner_self_eq_norm_sq, sum_inner]
  simp [energy,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_comm,mul_left_comm]

lemma dual_floor (v w:ι→E) {D δ:ℝ} (bn:∀i,‖w i‖≤D)
    (dual:∀i j,⟪w i,v j⟫=if i=j then 1 else 0) (dn:0≤δ)
    (budget:δ*(Fintype.card ι*D^2)≤1) (x:ι→ℝ) :
    δ*(∑i,(x i)^2)≤energy (fun i j=>⟪v i,v j⟫) x := by
  let z:=∑j,x j • v j
  have exact_i (i:ι):⟪w i,z⟫=x i := by simp [z,inner_sum,real_inner_smul_right,dual]
  have co (i:ι):(x i)^2≤D^2*‖z‖^2 := by
    have b:=abs_real_inner_le_norm (w i) z
    rw [exact_i] at b
    have h:=b.trans (mul_le_mul_of_nonneg_right (bn i) (norm_nonneg z))
    have sqb:=mul_self_le_mul_self (abs_nonneg (x i)) h
    nlinarith only [sqb,sq_abs (x i)]
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>co i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  rw [gram_energy]
  change _≤‖z‖^2
  nlinarith only [mul_le_mul_of_nonneg_left sum dn,mul_le_mul_of_nonneg_right budget (sq_nonneg ‖z‖)]

end Certificate

lemma realize (H:Matrix ι ι ℝ) (ps:H.PosSemidef) :
    ∃v:ι→EuclideanSpace ℝ ι,∀i j,⟪v i,v j⟫=H i j := by
  obtain ⟨B,hB⟩:=CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ps.nonneg
  refine ⟨fun i=>WithLp.toLp 2 (fun k=>B k i),fun i j=>?_⟩
  rw [hB,EuclideanSpace.inner_eq_star_dotProduct,Matrix.mul_apply]
  simp [dotProduct,mul_comm]

noncomputable def lift (g:ℝ) (v:EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Option ι) :=
  WithLp.toLp 2 (fun j=>j.elim g (fun i=>v i))

omit [DecidableEq ι] in
lemma lift_dot (g:ℝ) (v w:EuclideanSpace ℝ ι) :
    ⟪lift g v,lift g w⟫=g^2+⟪v,w⟫ := by
  simp [lift,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_option,sq]

lemma physical (H:Matrix ι ι ℝ) (g:ℝ) (ps:H.PosSemidef) :
    ∃(v:ι→EuclideanSpace ℝ (Option ι)) (u:EuclideanSpace ℝ (Option ι)),
      ‖u‖=1 ∧ (∀i,⟪u,v i⟫=g) ∧ ∀i j,⟪v i,v j⟫=H i j+g^2 := by
  obtain ⟨z,hz⟩:=realize H ps
  refine ⟨fun i=>lift g (z i),EuclideanSpace.single none 1,by simp,fun i=>?_,fun i j=>?_⟩
  · simp [lift,EuclideanSpace.inner_single_left]
  · rw [lift_dot,hz,add_comm]

end LongTails.Proofs.SeparableLogisticPeriodicGram

import LongTails.Proofs.SeparableLogisticFirstFaceProfile

namespace LongTails.Proofs.SeparableLogisticFirstFaceLedger

open SeparableLogisticTrajectory SeparableLogisticFirstFaceTail
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma batch {n : ℕ} (x : Fin n → E) (q : Fin n → ℝ) {i j : Fin n} (ij : i≠j)
    (hx : ∀ k,‖x k‖≤1) (qn : ∀ k,0≤q k) {θ b : ℝ} (tp : 0≤θ) (bp : 0≤b)
    (cold : ∀ k,i≠k → j≠k → q k≤θ)
    (self : 1/4≤‖x i‖^2) (cross : -b≤⟪x j,x i⟫) :
    (∑ k,q k)≤q i+q j+n*θ ∧
    q i/4-b*(∑ k,q k)-n*θ≤⟪∑ k,q k • x k,x i⟫ := by
  let A:=(Finset.univ.erase i).erase j
  obtain ⟨_,card,split⟩:=separate ij
  change A.card+2=n at card
  have cc : (A.card:ℝ)≤n := by exact_mod_cast (show A.card≤n by omega)
  have bound k (hk : k∈A) := cold k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm (Finset.mem_erase.mp hk).1.symm
  have cap := Finset.sum_le_sum (s:=A) bound
  simp only [Finset.sum_const,nsmul_eq_mul] at cap
  constructor
  · rw [split q];linarith only [cap,mul_le_mul_of_nonneg_right cc tp]
  have fee k (hk : k∈A) : -θ≤q k*⟪x k,x i⟫ := by
    have norm := mul_le_mul (hx k) (hx i) (norm_nonneg _) zero_le_one
    have low := (abs_le.mp (abs_real_inner_le_norm (x k) (x i))).1
    nlinarith only [mul_le_mul_of_nonneg_left (show -1≤⟪x k,x i⟫ by linarith only [norm,low]) (qn k),bound k hk]
  have bill := Finset.sum_le_sum (s:=A) fee
  simp only [Finset.sum_const,nsmul_eq_mul] at bill
  have sub := Finset.single_le_sum (s:=Finset.univ) (f:=q) (fun k _=>qn k) (Finset.mem_univ j)
  rw [sum_inner]
  simp only [real_inner_smul_left]
  rw [split (fun k=>q k*⟪x k,x i⟫),real_inner_self_eq_norm_sq]
  nlinarith only [mul_le_mul_of_nonneg_left self (qn i),mul_le_mul_of_nonneg_left cross (qn j),
    mul_le_mul_of_nonneg_left sub bp,bill,mul_le_mul_of_nonneg_right cc tp]

lemma price {A M G J h b e m α β a z wi wj ui uj : ℝ}
    (mp : 0<m) (mass : m≤M)
    (small : b≤1/64) (ratio : b≤e) (ep : 0<e) (eu : e≤1/64)
    (err : G≤e*m) (heat : h≤e*m) (ghost : J≤e*m)
    (past : A≤α+β+G) (current : M≤a+z+J)
    (i0 : α/4-b*A-G≤wi) (j0 : β/4-b*A-G≤wj)
    (feas : 0≤wi ∧ 0≤wj) (istep : wi+a/4-b*M-J≤ui) (jstep : wj+z/4-b*M-J≤uj)
    (ap : 0≤a) (zp : 0≤z)
    (touch : (M/4≤a → wi≤h) ∧ (M/4≤z → wj≤h))
    (later : ui≤h ∨ uj≤h) : A≤64*e*M := by
  have qM : 0<M := mp.trans_le mass
  have fee : e*m≤e*M := mul_le_mul_of_nonneg_left mass ep.le
  have bound : e*M≤M/64 := by nlinarith only [mul_le_mul_of_nonneg_right eu qM.le]
  have bad : b*M≤e*M := mul_le_mul_of_nonneg_right ratio qM.le
  have hit : M/4≤a ∨ M/4≤z := by by_contra! neither;linarith only [neither.1,neither.2,current,ghost,fee,bound,qM]
  have either : wi+wj≤2*h+b*M+J := by
    rcases hit with aheat|zheat <;> rcases later with ui'|uj'
    · exfalso
      linarith only [aheat,istep,ui',feas.1,bad,heat,ghost,fee,bound,qM]
    · linarith only [touch.1 aheat,jstep,uj',zp]
    · linarith only [touch.2 zheat,istep,ui',ap]
    · exfalso
      linarith only [zheat,jstep,uj',feas.2,bad,heat,ghost,fee,bound,qM]
  by_contra! no
  have pos : 0≤A := by nlinarith only [no,mul_nonneg ep.le qM.le]
  have eq1 : A≤8*(b*A)+9*G+8*h+4*(b*M)+4*J := by linarith only [past,i0,j0,either]
  have eq2 : b*A≤A/64 := by linarith only [mul_le_mul_of_nonneg_right small pos]
  linarith only [eq1,eq2,err,heat,ghost,fee,bad,no,mul_pos ep qM]

end LongTails.Proofs.SeparableLogisticFirstFaceLedger

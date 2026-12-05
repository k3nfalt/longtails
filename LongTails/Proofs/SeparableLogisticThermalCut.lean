import LongTails.Proofs.SeparableLogisticThermalWindow
import LongTails.Proofs.SeparableLogisticThermalStretch

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalCut

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B m b : ℝ}

noncomputable def cutoff (B m b l : ℝ) := Real.log (16*l/(b*m))/(B*l)

lemma low (z : Rows x g) (i : ι) (t : ℕ) (bp : 0<B) (mp : 0<m) (lp : 0<z.l i) (sp : 0<b)
    (warm : b*m/16≤z.l i*weight x B t i) : z.score B t i≤cutoff B m b (z.l i) := by
  have qp : 0<16*z.l i/(b*m) := by positivity
  have exp : Real.exp (B*z.l i*z.score B t i)≤16*z.l i/(b*m) := by
    simp only [weight,z.decomp i,real_inner_smul_right,Real.sigmoid_def,neg_neg,←div_eq_mul_inv] at warm
    rw [le_div_iff₀ (by positivity)] at warm
    rw [le_div_iff₀ (by positivity),mul_assoc]
    change _≤_ at warm
    dsimp only [Rows.score]
    nlinarith only [warm,mul_pos sp mp]
  rw [cutoff,le_div_iff₀ (mul_pos bp lp)]
  have l := Real.log_le_log (Real.exp_pos _) exp
  rw [Real.log_exp] at l
  linarith only [l]

def flip (e : Fin 3≃ι) : Fin 3≃ι := (Equiv.swap 0 1).trans e

omit [Fintype ι] in
@[simp] lemma flip_zero (e : Fin 3≃ι) : flip e 0=e 1 := by simp [flip]
omit [Fintype ι] in
@[simp] lemma flip_one (e : Fin 3≃ι) : flip e 1=e 0 := by simp [flip]
omit [Fintype ι] in
@[simp] lemma flip_two (e : Fin 3≃ι) : flip e 2=e 2 := by simp [flip,Equiv.swap_apply_of_ne_of_ne (by decide : (2:Fin 3)≠0) (by decide : (2:Fin 3)≠1)]

lemma both (z : Rows x g) (e : Fin 3≃ι) (bp : 0<B) (gp : 0≤g) (mp : 0<m) (lo : 0<b)
    (short : b≤z.l (e 0) ∧ b≤z.l (e 1)) (s k : ℕ)
    (clean : ∀ j<k,∀ i,0≤z.score B (s+j) i) (active : ∀ j<k,m≤∑ i,weight x B (s+j) i)
    (cold : ∀ j<k,weight x B (s+j) (e 2)≤b*m/16)
    (long : 1+8/(m*B*b^2)<(k:ℝ)) (i : Fin 3) (hi : i≠2) :
    ∃ j,s≤j ∧ j<s+k ∧ z.score B j (e i)≤cutoff B m b (z.l (e i)) := by
  have find (p : Fin 3≃ι) (first : b≤z.l (p 0)) (second : b≤z.l (p 1)) (fixed : p 2=e 2) :
      ∃ j,s≤j ∧ j<s+k ∧ z.score B j (p 1)≤cutoff B m b (z.l (p 1)) := by
    obtain ⟨j,hj,hit⟩ := SeparableLogisticThermalWindow.contact z p bp gp mp lo ⟨first,second⟩ s k
      (fun j hj => clean j hj _) active (fun j hj => fixed ▸ cold j hj) long
    exact ⟨s+j,by omega,by omega,low z _ _ bp mp (lo.trans_le second) lo hit⟩
  by_cases zero : i=0
  · subst i
    simpa only [flip_one] using find (flip e) (by simpa using short.2) (by simpa using short.1) (flip_two e)
  · have one : i=1 := by omega
    subst i
    exact find e short.1 short.2 rfl

end LongTails.Proofs.SeparableLogisticThermalCut

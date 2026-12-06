import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.ObtuseExecution

namespace LongTails.Proofs.SeparableLogisticPairedClock.Geometry
open LongTails.Proofs.SeparableLogisticObtuse
noncomputable section
variable {r : ℕ}

def points (mate : Fin r → Fin r) (c : ℝ) (i j : Fin r) : ℝ :=
  (if i=j then 1+1/c else 0) + (if mate i=j then (3*(r:ℝ)-1)/c-1 else 0) - 1/c

lemma system (mate : Fin r → Fin r) (twice : Function.Involutive mate) (apart : ∀i,mate i≠i)
    {c : ℝ} (rank : 2≤(r:ℝ)) (space : 3*(r:ℝ)-1≤c) :
    Network (points mate c) (1/c) (2*(r:ℝ)/c) := by
  classical
  have cp : 0<c := by linarith only [rank,space]
  have coef : (3*(r:ℝ)-1)/c-1≤0 := by
    apply sub_nonpos.mpr
    exact (div_le_one cp).2 space
  have symm (i j:Fin r) : mate i=j ↔ mate j=i := by
    constructor <;> intro e <;> simpa [←e] using twice _
  have self (i:Fin r) : points mate c i i=1 := by simp [points,apart]
  refine ⟨?_,self,?_,?_,?_,by positivity,by positivity⟩
  · intro i j
    by_cases eq:i=j
    · subst j;rfl
    · by_cases m:mate i=j
      · simp [points,eq,Ne.symm eq,m,(symm i j).mp m]
      · simp [points,eq,Ne.symm eq,m,mt (symm i j).mpr m]
  · intro i
    simp only [points,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp;ring
  · intro i j ne
    simp only [points,ite_eq_right ne.symm,zero_add]
    split <;> linarith only [coef]
  · intro i j
    by_cases eq:i=j
    · subst j;rw [self];norm_num
    · simp only [points,ite_eq_right eq,zero_add,abs_le]
      split
      · constructor <;> field_simp <;> linarith only [space,rank]
      · constructor <;> field_simp <;> linarith only [space,rank]

lemma points_mate (mate:Fin r→Fin r) (apart:∀i,mate i≠i) (c:ℝ) (i:Fin r) :
    points mate c i (mate i) = -(1-(3*(r:ℝ)-2)/c) := by
  simp only [points,ite_eq_right (Ne.symm (apart i)),ite_true,zero_add]
  ring

lemma geometry {r N c g δ:ℝ} (rank : 2≤r) (np:1≤N)
    (price:c*g^2=1) (space:3*r-1≤c) (helpers:1+(1+2*r/N)^2≤c) (dust:δ≤1) :
    2*r/c≤1 ∧ 0<2*r/c-r*g^2 ∧
    g^2+r*(g^2+(2*r/c)/N)^2/(2*r/c-r*g^2)≤1 ∧
    1/(64*c)≤(2*r/c)/8 ∧ 1/(64*c)≤1/64 ∧ 0<1/(64*c) ∧
    (1/c)*δ/4+6*(1/(64*c))≤N*g^2/2 := by
  have rp:0<r:=by linarith
  have cp:0<c:=by linarith only [space,rank]
  have npos:0<N:=by linarith
  have fee:g^2=1/c:=by rw [eq_div_iff cp.ne'];linarith only [price,mul_comm c (g^2)]
  rw [fee]
  have gap:2*r/c-r*(1/c)=r/c:=by ring
  rw [gap]
  have fit:g^2+r*(1/c+2*r/c/N)^2/(r/c)=(1+(1+2*r/N)^2)/c:=by rw [fee];field_simp
  rw [fee] at fit
  rw [fit]
  refine ⟨(div_le_one cp).2 (by linarith only [space,rank]),by positivity,
    (div_le_one cp).2 helpers,?_,?_,by positivity,?_⟩
  · field_simp;linarith only [rank]
  · field_simp;linarith only [space,rank]
  · field_simp;linarith only [np,dust]

end
end LongTails.Proofs.SeparableLogisticPairedClock.Geometry

import LongTails.Proofs.SeparableLogisticMixedEpoch
import LongTails.Proofs.SeparableLogisticInstances

namespace LongTails.Proofs.SeparableLogisticMixedRows

open SeparableLogisticMixedEpoch
open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def vec (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]

lemma dot (x y z a b c : ℝ) :
    ⟪vec x y z,vec a b c⟫ = x*a+y*b+z*c := by
  simp [vec,PiLp.inner_apply,Fin.sum_univ_three,mul_comm]

noncomputable def row (f : Frame) : Fin 3 → Space :=
  fun i => vec (![1,-f.a,-f.b] i) (![0,Real.sqrt f.m,-f.k*Real.sqrt f.m] i) (![0,0,Real.sqrt f.s] i)

def gram (f : Frame) : Fin 3 → Fin 3 → ℝ :=
  ![![1,-f.a,-f.b],![-f.a,1,f.d],![-f.b,f.d,f.z]]

lemma row_gram (f : Frame) (hm : 0≤f.m) (hs : 0≤f.s) (i j : Fin 3) :
    ⟪row f i,row f j⟫ = gram f i j := by
  have M := Real.sq_sqrt hm
  have S := Real.sq_sqrt hs
  have A : f.m=1-f.a^2 := rfl
  dsimp only [row]
  rw [dot]
  fin_cases i <;> fin_cases j <;> simp [gram,Frame.d,Frame.z]
    <;> nlinarith only [M,S,A,congrArg (fun t : ℝ => f.k*t) M,
      congrArg (fun t : ℝ => f.k^2*t) M]

noncomputable def coords (f : Frame) (u : Space) : State :=
  ⟨u 0,Real.sqrt f.m*u 1,Real.sqrt f.s*u 2⟩

lemma row_scores (f : Frame) (u : Space) :
    ⟪u,row f 0⟫=(coords f u).x ∧ ⟪u,row f 1⟫=f.score₂ (coords f u) ∧
    ⟪u,row f 2⟫=f.score₃ (coords f u) := by
  simp [row,vec,coords,Frame.score₂,Frame.score₃,PiLp.inner_apply,Fin.sum_univ_three]
  constructor <;> ring

lemma shift (f : Frame) (hm : 0≤f.m) (hs : 0≤f.s) (p : Space) (x y z : ℝ) :
    coords f (p + (x • row f 0 + y • row f 1 + z • row f 2)) =
      f.advance (coords f p) x y z := by
  have M := Real.sq_sqrt hm
  have S := Real.sq_sqrt hs
  ext <;> simp [coords,row,vec,Frame.advance,PiLp.add_apply,PiLp.smul_apply]
    <;> nlinarith only [congrArg (fun t : ℝ => y*t) M,
      congrArg (fun t : ℝ => z*f.k*t) M,congrArg (fun t : ℝ => z*t) S]

noncomputable def bary (f : Frame) : Fin 3 → ℝ :=
  let t := (1+f.b+f.k*(1+f.a))/f.s
  let u := 1/(1-f.a)+f.k*t
  ![1+f.a*u+f.b*t,u,t]

lemma bary_scores (f : Frame) (ha : f.a<1) (hs : 0<f.s) :
    (∀ i, ∑ j, bary f j*gram f j i = 1) ∧
      ∑ j, bary f j = 2/(1-f.a)+(1+f.b+f.k*(1+f.a))^2/f.s := by
  have e : 1-f.a≠0 := (sub_pos.mpr ha).ne'
  constructor
  · intro i
    fin_cases i <;> simp [bary,gram,Frame.d,Frame.z,Frame.m,Fin.sum_univ_three]
      <;> field_simp [e,hs.ne'] <;> ring
  · simp [bary,Fin.sum_univ_three]
    field_simp [e,hs.ne']; ring

lemma bary_pos (f : Frame) (ha : f.a∈Set.Ico (0:ℝ) 1) (hb : 0≤f.b) (hk : 0≤f.k)
    (hs : 0<f.s) (i : Fin 3) : 0≤bary f i := by
  have e := sub_pos.mpr ha.2
  let t := (1+f.b+f.k*(1+f.a))/f.s
  let u := 1/(1-f.a)+f.k*t
  have ht : 0≤t := by dsimp only [t];positivity [ha.1]
  have hu : 0≤u := by dsimp only [u];positivity
  fin_cases i
  · change 0 ≤ 1+f.a*u+f.b*t
    positivity [ha.1]
  · exact hu
  · exact ht

end LongTails.Proofs.SeparableLogisticMixedRows

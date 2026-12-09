import LongTails.Proofs.SeparableLogisticRelay.CollisionSigns
import Mathlib.Analysis.SpecialFunctions.Sigmoid
namespace LogisticUniformCollision
namespace Replay
noncomputable def weights (B : ℝ) (f:Frame) (w:State) : Fin 3→ℝ :=
  ![Real.sigmoid (-(B*w.first)),Real.sigmoid (-(B*w.second f)),Real.sigmoid (-(B*w.third f))]
noncomputable def realStep (B:ℝ) (f:Frame) (w:State) : State :=
  let z:=weights B f w
  w.add f (z 0) (z 1) (z 2)
noncomputable def orbit (B:ℝ) (f:Frame) (w:State) (j:ℕ) := (realStep B f)^[j] w
lemma cold {B u:ℝ} (b:0≤B) (s:1/1000≤u) : Real.sigmoid (-(B*u))≤Real.exp (-B/1000) := by
  rw [Real.sigmoid_def]
  have e:=Real.exp_pos (B*u)
  have j: 0<1+Real.exp (B*u) := by positivity
  have m : 1/(1+Real.exp (B*u))≤1/Real.exp (B*u) :=
    one_div_le_one_div_of_le e (by linarith)
  have z := Real.exp_le_exp.mpr (show -(B*u)≤ -B/1000 by nlinarith only [mul_le_mul_of_nonneg_left s b])
  rw [Real.exp_neg] at z
  simpa only [neg_neg,one_div] using m.trans (by simpa only [one_div] using z)
lemma hot {B u:ℝ} (b:0≤B) (s:u≤ -1/1000) : 1-Real.exp (-B/1000)≤Real.sigmoid (-(B*u)) := by
  have d:=cold (u:=-u) b (by linarith)
  rw [mul_neg,neg_neg] at d
  rw [Real.sigmoid_neg];linarith only [d]
lemma approximate {B x d:ℝ} {f:Frame} {w:State} {k:Kind}
    (b:0≤B) (s:signs f k w)
    (xp:k=.second→weights B f w 1=x) (dp:k=.third→weights B f w 2=1-d) (i:Fin 3) :
    |weights B f w i-prescribed k x d i|≤Real.exp (-B/1000) := by
  have trueW (i:Fin 3) : (weights B f w i)∈Set.Icc (0:ℝ) 1 := by
    fin_cases i <;> simp [weights,(Real.sigmoid_pos _).le,(Real.sigmoid_lt_one _).le]
  have hz {w:ℝ} (wt:0≤w) (weak:w≤Real.exp (-B/1000)) : |w-0|≤Real.exp (-B/1000) := by simpa [abs_of_nonneg wt]
  have ho {w:ℝ} (wt:w≤1) (full:1-Real.exp (-B/1000)≤w) : |w-1|≤Real.exp (-B/1000) := by rw [abs_of_nonpos (by linarith)];linarith
  cases k with
  | second =>
    obtain ⟨x1,z1⟩:=s
    fin_cases i
    · exact ho (trueW 0).2 (hot b x1)
    · simpa [prescribed,xp rfl] using (Real.exp_pos (-B/1000)).le
    · exact hz (trueW 2).1 (cold b z1)
  | third =>
    obtain ⟨x1,y1⟩:=s
    fin_cases i
    · exact hz (trueW 0).1 (cold b x1)
    · exact ho (trueW 1).2 (hot b y1)
    · simpa [prescribed,dp rfl] using (Real.exp_pos (-B/1000)).le
  | full =>
    obtain ⟨x1,y1,z1⟩:=s
    fin_cases i
    · exact hz (trueW 0).1 (cold b x1)
    · exact ho (trueW 1).2 (hot b y1)
    · exact ho (trueW 2).2 (hot b z1)
  | first =>
    obtain ⟨x1,y1,z1⟩:=s
    fin_cases i
    · exact ho (trueW 0).2 (hot b x1)
    · exact hz (trueW 1).1 (cold b y1)
    · exact hz (trueW 2).1 (cold b z1)
end Replay
end LogisticUniformCollision

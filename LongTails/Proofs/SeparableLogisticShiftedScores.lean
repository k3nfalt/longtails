import LongTails.Proofs.SeparableLogisticShiftedBurn
import LongTails.Proofs.SeparableLogisticMixedBurnScores

namespace LongTails.Proofs.SeparableLogisticShiftedScores

open SeparableLogisticMixedBurn SeparableLogisticMixedBurnScores
open SeparableLogisticMixedEpoch (Frame)
open SeparableLogisticShiftedBurn (index)

lemma identities (f : Frame) (x : State) :
    let q := pos f x
    2*q.x=(x.t:ℝ)+(1-f.a)*x.u+(1-f.b)*x.v ∧
    2*f.score₂ q= -f.a*x.t+(1-f.a)*x.u+(f.d-f.a)*x.v ∧
    2*f.score₃ q= -f.b*x.t+(f.d-f.b)*x.u+(f.z-f.b)*x.v := by
  intro q
  have P := f.observed (⟨0,0,0⟩) ((x.t+x.u+x.v:ℝ)/2) ((x.u:ℝ)/2) ((x.v:ℝ)/2)
  refine ⟨by dsimp only [q,pos,SeparableLogisticMixedEpoch.Frame.advance];ring,?_,?_⟩
  · dsimp only [q,pos];rw [P.2.1];dsimp only [SeparableLogisticMixedEpoch.Frame.score₂];ring
  · dsimp only [q,pos];rw [P.2.2];dsimp only [SeparableLogisticMixedEpoch.Frame.score₃];ring

structure Cert (f : Frame) (N : ℤ) (δ ρ : ℝ) : Prop where
  large : 100000≤N
  positive : 0<δ
  small : δ≤1/10^7
  pitch : δ*(107*N+1)=1
  angle : f.a=1-δ
  tailPos : 0<ρ
  tailSmall : ρ≤1/2^22
  first : |2*(pos f ⟨-1,7*N,N⟩).x|≤δ*ρ
  secondLo : δ*ρ≤2*f.score₂ (pos f ⟨-1,7*N,N⟩)
  secondHi : 2*f.score₂ (pos f ⟨-1,7*N,N⟩)≤δ*(32*ρ)
  base : 99/100≤f.b
  tangent : f.d-f.b∈Set.Icc (-16*δ) 0
  gap : f.z-f.b∈Set.Icc (98*δ) (101*δ)

lemma signs {f : Frame} {N : ℤ} {δ ρ : ℝ} (C : Cert f N δ ρ) {x : State}
    (h : Good N x) (live : ¬terminal N x) :
    let q := pos f x
    let d := δ*ρ/12
    (if x.t=1 then d≤q.x else q.x≤ -d) ∧
    (if x.t=1 ∨ x.t= -1 ∧ index N x<0 then f.score₂ q≤ -d else d≤f.score₂ q) ∧
    (if x.t=1 then f.score₃ q≤ -d else d≤f.score₃ q) := by
  intro q d
  let Q := pos f ⟨-1,7*N,N⟩
  let X := 2*Q.x/δ
  let A := 2*f.score₂ Q/δ
  let z := (x.v:ℝ)/(N:ℝ)
  have rn : (100000:ℝ)≤N := by exact_mod_cast C.large
  have np : (0:ℝ)<N := by linarith only [rn]
  have ni : (N:ℝ)≠0 := np.ne'
  have v0 : (0:ℝ)≤x.v := by exact_mod_cast (show 0≤x.v by have := h.2.1;omega)
  have vN : (x.v:ℝ)≤N := by exact_mod_cast h.2.2.1
  have u0 : (0:ℝ)≤x.u := by exact_mod_cast (show 0≤x.u by have := h.2.2.2.1;have := h.2.1;omega)
  have uN : (x.u:ℝ)-x.v≤6*N := by exact_mod_cast h.2.2.2.2.1
  have zn : z*(N:ℝ)=x.v := div_mul_cancel₀ _ ni
  have zl : 0≤z := div_nonneg v0 np.le
  have zu : z≤1 := (div_le_one np).mpr vN
  have ⟨X₁,X₂,X₃⟩ := identities f x
  have ⟨Y₁,Y₂,_⟩ := identities f ⟨-1,7*N,N⟩
  change 2*Q.x=_ at Y₁
  change 2*f.score₂ Q=_ at Y₂
  push_cast at Y₁ Y₂
  rw [C.angle] at X₁ X₂ Y₁ Y₂
  have xval : X*δ=2*Q.x := div_mul_cancel₀ _ C.positive.ne'
  have aval : A*δ=2*f.score₂ Q := div_mul_cancel₀ _ C.positive.ne'
  have xu : |X|≤ρ := by rw [abs_div,abs_of_pos C.positive,div_le_iff₀ C.positive];linarith only [C.first]
  have al : ρ≤A := (le_div_iff₀ C.positive).mpr (by linarith only [C.secondLo])
  have au : A≤32*ρ := (div_le_iff₀ C.positive).mpr (by linarith only [C.secondHi])
  have xz := mul_le_mul_of_nonneg_right (abs_le.mp xu).1 zl
  have xz' := mul_le_mul (abs_le.mp xu).2 zu zl C.tailPos.le
  have az := mul_nonneg (C.tailPos.trans_le al).le zl
  have az' := mul_le_mul au zu zl (by positivity [C.tailPos] : 0≤32*ρ)
  have hN : δ*N≤1/107 := by linarith only [C.pitch,C.positive]
  have sd : d≤δ/12 := by dsimp only [d];nlinarith only [mul_le_mul_of_nonneg_left C.tailSmall C.positive.le,C.positive]
  have absd : d≤1/1024 := by linarith only [sd,C.small]
  have q1 : 2*q.x=(x.t:ℝ)+δ*(x.u:ℝ)+(1-7*δ*N+δ*X)*z := by
    rw [X₁]
    nlinarith only [congrArg (fun s : ℝ => s*z) Y₁,congrArg (fun s : ℝ => s*z) xval,
      congrArg (fun s : ℝ => s*(1-f.b)) zn]
  have q2 : 2*f.score₂ q= -(1-δ)*x.t+δ*x.u+δ*(-114*(N:ℝ)+A)*z := by
    rw [X₂]
    nlinarith only [congrArg (fun s : ℝ => s*z) Y₂,congrArg (fun s : ℝ => s*z) aval,
      congrArg (fun s : ℝ => s*(f.d-(1-δ))) zn,congrArg (fun s : ℝ => s*z) C.pitch]
  have thirdHot (ht : x.t=1) : f.score₃ q≤ -d := by
    rw [ht] at X₃
    norm_num only [Int.cast_one,mul_one] at X₃
    nlinarith only [X₃,C.base,mul_le_mul_of_nonneg_right C.tangent.2 u0,
      mul_le_mul_of_nonneg_right C.gap.2 v0,mul_le_mul_of_nonneg_left vN C.positive.le,hN,absd]
  have thirdCold (ht : x.t≤ -1) : d≤f.score₃ q := by
    have tr : (x.t:ℝ)≤ -1 := by exact_mod_cast ht
    have b0 : 0≤f.b := by linarith only [C.base]
    nlinarith only [X₃,mul_le_mul_of_nonneg_left tr b0,C.base,
      mul_le_mul_of_nonneg_right C.tangent.1 u0,mul_le_mul_of_nonneg_right C.gap.1 v0,
      mul_le_mul_of_nonneg_left uN C.positive.le,mul_nonneg C.positive.le v0,hN,absd]
  have dz := mul_le_mul_of_nonneg_left zu C.positive.le
  have low : -ρ≤X*z := by nlinarith only [xz,mul_le_mul_of_nonneg_left zu C.tailPos.le]
  have zz : z≤1 := zu
  have ez := congrArg (fun s : ℝ => δ*s) zn
  have plus := congrArg (fun s : ℝ => s*z) C.pitch
  rcases h.1 with k|k|k
  · simp only [k,show (-3:ℤ)≠1 by decide,show (-3:ℤ)≠ -1 by decide,false_and,or_self,ite_false]
    rw [k] at q1 q2
    norm_num only [Int.cast_neg,Int.cast_ofNat] at q1 q2
    refine ⟨?_,?_,thirdCold (by omega)⟩
    · nlinarith only [q1,ez,mul_le_mul_of_nonneg_left uN C.positive.le,hN,zu,
        mul_le_mul_of_nonneg_left xz' C.positive.le,C.small,sd,mul_nonneg C.positive.le v0,
        mul_le_mul_of_nonneg_left C.tailSmall C.positive.le]
    · nlinarith only [q2,ez,mul_nonneg C.positive.le az,mul_nonneg C.positive.le u0,
        mul_le_mul_of_nonneg_left vN C.positive.le,hN,sd,C.small]
  · simp only [k,show (-1:ℤ)≠1 by decide,ite_false,true_and,false_or]
    have H := SeparableLogisticShiftedBurn.center (by linarith only [C.large]) h k live C.tailPos C.tailSmall al au xu
    rw [k] at q1 q2
    norm_num only [Int.cast_neg,Int.cast_one] at q1 q2
    push_cast at H
    rw [←show z=(x.v:ℝ)/(N:ℝ) from rfl] at H
    have f1 : 2*q.x=δ*((-(107*(N:ℝ))+x.u+100*x.v)-(1-z)+X*z) := by
      nlinarith only [q1,C.pitch,ez,plus]
    have f2 : 2*f.score₂ q=δ*((index N x:ℝ)+A*z) := by
      dsimp only [index];push_cast;nlinarith only [q2,C.pitch,ez]
    refine ⟨?_,?_,thirdCold (by omega)⟩
    · nlinarith only [f1,mul_le_mul_of_nonneg_left H.1 C.positive.le,sd,C.positive]
    · by_cases ix : index N x<0
      · simp only [ix,ite_true] at H ⊢
        nlinarith only [f2,mul_le_mul_of_nonneg_left H.2 C.positive.le,sd,C.positive]
      · simp only [ix,ite_false] at H ⊢
        dsimp only [d];nlinarith only [f2,mul_le_mul_of_nonneg_left H.2 C.positive.le,mul_pos C.positive C.tailPos]
  · simp only [k,ite_true,true_or]
    rw [k] at q1 q2
    norm_num only [Int.cast_one,mul_one] at q1 q2
    refine ⟨?_,?_,thirdHot k⟩
    · nlinarith only [q1,ez,sd,mul_nonneg C.positive.le u0,zl,
        mul_le_mul_of_nonneg_left vN C.positive.le,hN,mul_le_mul_of_nonneg_left low C.positive.le,
        mul_le_mul_of_nonneg_left C.tailSmall C.positive.le,C.small]
    · nlinarith only [q2,ez,sd,mul_le_mul_of_nonneg_left uN C.positive.le,
        mul_nonneg C.positive.le v0,hN,mul_le_mul_of_nonneg_left az' C.positive.le,
        mul_le_mul_of_nonneg_left C.tailSmall C.positive.le,C.small]

end LongTails.Proofs.SeparableLogisticShiftedScores

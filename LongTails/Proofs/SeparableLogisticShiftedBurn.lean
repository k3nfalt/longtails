import LongTails.Proofs.SeparableLogisticMixedBurn

namespace LongTails.Proofs.SeparableLogisticShiftedBurn

open SeparableLogisticMixedBurn

def index (N : ℤ) (x : State) := 107*N+x.u-114*x.v

def advance (N : ℤ) (x : State) : State :=
  if x.t=1 then ⟨-3,x.u+2,x.v+2⟩ else
  if x.t= -3 then ⟨-1,x.u,x.v⟩ else
  if index N x<0 then ⟨-1,x.u+2,x.v⟩ else ⟨1,x.u,x.v⟩

lemma move {N : ℤ} (_hn : 2≤N) {x : State} (h : Good N x) (live : ¬terminal N x) :
    Good N (advance N x) ∧ rank x<rank (advance N x) := by
  obtain ⟨ht,hv,hN,hu,hcap,⟨k,hk⟩,⟨j,hj⟩,hpos⟩ := h
  rcases ht with ht|ht|ht
  · simp only [advance,ht,show (-3:ℤ)≠1 by decide,ite_false,ite_true,Good,rank]
    exact ⟨⟨by decide,hv,hN,hu,hcap,⟨k,hk⟩,⟨j,hj⟩,by intro e; contradiction⟩,by omega⟩
  · by_cases neg : index N x<0
    · have hh : x.u-x.v<6*N := by dsimp only [index] at neg;omega
      simp only [advance,ht,show (-1:ℤ)≠1 by decide,show (-1:ℤ)≠ -3 by decide,ite_false,neg,ite_true,Good,rank]
      exact ⟨⟨by decide,hv,hN,by omega,by omega,⟨k,hk⟩,⟨j+1,by omega⟩,by intro e; contradiction⟩,by omega⟩
    · have vlt : x.v<N := by
        dsimp only [index] at neg
        dsimp only [terminal] at live
        omega
      simp only [advance,ht,show (-1:ℤ)≠1 by decide,show (-1:ℤ)≠ -3 by decide,ite_false,neg,Good,rank]
      exact ⟨⟨by decide,hv,hN,hu,hcap,⟨k,hk⟩,⟨j,hj⟩,fun _ => vlt⟩,by omega⟩
  · have hlt := hpos ht
    simp only [advance,ht,ite_true,Good,rank]
    exact ⟨⟨by decide,by omega,by omega,by omega,by omega,⟨k-1,by omega⟩,⟨j,by omega⟩,by omega⟩,by omega⟩

lemma center {N : ℤ} (hn : 2≤N) {x : State} (h : Good N x) (ht : x.t= -1)
    (live : ¬terminal N x) {A X ρ : ℝ} (rp : 0<ρ) (small : ρ≤1/2^22)
    (yv : ρ≤A) (yu : A≤32*ρ) (xu : |X|≤ρ) :
    let z := (x.v:ℝ)/(N:ℝ)
    (-(107*N:ℤ)+x.u+100*x.v:ℝ) - (1-z)+X*z≤ -1/2 ∧
      (if index N x<0 then (index N x:ℝ)+A*z≤ -1/2 else ρ/2≤(index N x:ℝ)+A*z) := by
  intro z
  have np : (0:ℝ)<N := by exact_mod_cast (show (0:ℤ)<N by omega)
  have zl : 0≤z := div_nonneg (by exact_mod_cast (show 0≤x.v by have := h.2.1;omega)) np.le
  have zu : z≤1 := (div_le_one np).mpr (by exact_mod_cast h.2.2.1)
  have neg : -(107*N)+x.u+100*x.v≤ -1 := by
    have hv := h.2.2.1
    have hu := h.2.2.2.2.1
    dsimp only [terminal] at live
    omega
  have neg' : -(107*(N:ℝ))+(x.u:ℝ)+100*x.v≤ -1 := by exact_mod_cast neg
  have xsmall := mul_le_mul (abs_le.mp xu).2 zu zl rp.le
  have yp := rp.trans_le yv
  constructor
  · push_cast
    linarith only [neg',zu,xsmall,small]
  split
  next ni =>
    have n₁ : (index N x:ℝ)≤ -1 := by exact_mod_cast (show index N x≤ -1 by omega)
    linarith only [n₁,mul_le_mul yu zu zl (by positivity : 0≤32*ρ),small]
  next ni =>
    by_cases zero : index N x=0
    · have lower : 107*N≤114*x.v := by dsimp only [index] at zero;have := h.2.2.2.1;have := h.2.1;omega
      have r : (107:ℝ)*N≤114*x.v := by exact_mod_cast lower
      have half : 1/2≤z := (le_div_iff₀ np).mpr (by linarith only [r,np])
      rw [zero,Int.cast_zero,zero_add]
      nlinarith only [mul_le_mul_of_nonneg_left half rp.le,mul_le_mul_of_nonneg_right yv zl]
    · have n₁ : (1:ℝ)≤ index N x := by exact_mod_cast (show 1≤ index N x by omega)
      linarith only [n₁,mul_nonneg yp.le zl,small]

end LongTails.Proofs.SeparableLogisticShiftedBurn

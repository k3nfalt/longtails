import LongTails.Proofs.SeparableLogisticThermalLate
import LongTails.Proofs.SeparableLogisticThermalCharge

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalGlobal

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticThermalModel
open SeparableLogisticThermalParameters

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g y B m θ τ : ℝ} {z : Rows x g}

lemma duration (F : Model z y B m θ τ) (base : Fin 3≃ι) (T : ℕ) (cap : total x B T≤512*y^64)
    (active : ∀ j<T,m≤∑ i,weight x B j i) :
    (T:ℝ)≤2^54*(y^64)^2*(1+Real.log (1+B/y^64)) := by
  classical
  let c:=y^64
  have y1 : 1≤y := by linarith only [F.large]
  have cp : 0<c := pow_pos (zero_lt_one.trans_le y1) 64
  have c1 : 1≤c^2 := one_le_pow₀ (one_le_pow₀ (n:=64) y1)
  have S := signs F
  have non := Real.log_nonneg (by linarith only [div_nonneg S.2.2.1.le cp.le] : 1≤1+B/c)
  have zero : total x B 0=0 := by simp [total,coeff]
  have prefixCost (n : ℕ) (nT : n≤T) (low : total x B n≤origin B y) : (n:ℝ)≤16*c^2 := by
    have act (j : ℕ) (hj : j<n) : (1/16:ℝ)/B≤∑ i,weight x B (0+j) i := by
      rw [Nat.zero_add]
      simpa only [F.activation,div_div,show 16*B=B*16 by ring] using active j (by omega)
    have inv : total x B (0+n)-total x B 0≤c^2/B := by
      rw [zero,Nat.zero_add,sub_zero]
      convert low using 1; dsimp only [c,origin]; ring
    have cnt := SeparableLogisticThermalCharge.initial_cost (x:=x) 0 n S.2.2.1 (by norm_num : 0<(1/16:ℝ)) act inv
    linarith only [cnt]
  by_cases hit : ∃ n,n≤T ∧ origin B y≤total x B n
  · let s:=Nat.find hit
    obtain ⟨st,gain⟩ := Nat.find_spec hit
    change s≤T at st
    change origin B y≤total x B s at gain
    have early : (s:ℝ)≤16*c^2+1 := by
      cases eq : s with
      | zero => simp only [Nat.cast_zero];positivity
      | succ n =>
        have low : total x B n≤origin B y := by
          by_contra! high;exact (Nat.find_min hit (show n<s by omega)) ⟨by omega,high.le⟩
        rw [Nat.cast_succ];linarith only [prefixCost n (by omega) low]
    have e : s+(T-s)=T := Nat.add_sub_of_le st
    have after : Slice x y B m s (T-s) := ⟨gain,by simpa only [e] using cap,fun j hj => active _ (by omega)⟩
    have dur := SeparableLogisticThermalLate.duration F base after
    rw [Nat.cast_sub st] at dur
    change (T:ℝ)-s≤2^52*c^2*(1+Real.log (1+B/c)) at dur
    change (T:ℝ)≤2^54*c^2*(1+Real.log (1+B/c))
    nlinarith only [early,dur,c1,mul_nonneg (sq_nonneg c) non]
  · have low : total x B T≤origin B y := by by_contra! yes;exact hit ⟨T,le_rfl,yes.le⟩
    have cost := prefixCost T le_rfl low
    change _≤2^54*c^2*(1+Real.log (1+B/c))
    nlinarith only [cost,sq_nonneg c,mul_nonneg (sq_nonneg c) non]

end LongTails.Proofs.SeparableLogisticThermalGlobal

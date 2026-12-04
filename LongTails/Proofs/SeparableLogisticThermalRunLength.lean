import LongTails.Proofs.SeparableLogisticThermalBalance
import LongTails.Proofs.SeparableLogisticThermalInteriorCount

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalRunLength

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTrajectory
open SeparableLogisticThermalRegion

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B m : ℝ} {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

lemma blocks (S : Segment z e B m s T) (J k : ℕ) (room : J*(k+1)≤T)
    (long : 1+8/(m*B*(z.l (e 1))^2)<(J:ℝ)) :
    let b := z.l (e 1)
    let μ := (J:ℝ)*(b*m/2)
    let U := 3*b*(total x B (s+T)-total x B s)
    angle z e*k≤16*Real.exp 1+4+8*Real.log (1+2*angle z e*U/μ) := by
  intro b μ U
  let A (i : ℕ) := pairScore z e B (s+J*i)
  let V (i : ℕ) := z.used B (s+J*i)
  let δ := angle z e
  let D := shift z e B m
  have bp : 0<b := S.positive.trans_le (z.len (e 1)).1
  have den : 0<m*B*b^2 := by positivity [S.floor,S.temperature]
  change 1+8/(m*B*b^2)<(J:ℝ) at long
  have reserve : 8≤m*B*b^2*(J:ℝ) := by
    have lo : 8/(m*B*b^2)<(J:ℝ) := by linarith only [long]
    linarith only [(div_lt_iff₀ den).mp lo]
  have jp : (0:ℝ)<J := (by positivity : 0<1+8/(m*B*b^2)).trans long
  have up : 0<μ := mul_pos jp (div_pos (mul_pos bp S.floor) (by norm_num))
  have dp := S.angle
  have du : δ≤2 := by dsimp only [δ,angle];linarith only [(abs_le.mp (corr z (e 0) (e 1))).2]
  have mono : Monotone V := fun i j le => z.used_mono S.positive.le B (Nat.add_le_add_left (Nat.mul_le_mul_left J le) s)
  have early (i : ℕ) (ik : i≤k) (low : A i≤D) : δ*i≤16*Real.exp 1 := by
    have cut : 0+J*i≤T := by simpa only [Nat.zero_add] using (Nat.mul_le_mul_left J (show i≤k+1 by omega)).trans room
    have seg := restrict S cut
    rw [Nat.add_zero] at seg
    have heat := SeparableLogisticThermalRegion.early seg low
    rw [Nat.cast_mul] at heat
    change B*m*b^2*δ*((J:ℝ)*(i:ℝ))≤_ at heat
    nlinarith only [heat,mul_le_mul_of_nonneg_right reserve (mul_nonneg dp.le (Nat.cast_nonneg i))]
  have sp : J*k+J≤T := by simpa only [Nat.mul_add,Nat.mul_one] using room
  have cap (r : ℕ) (rk : r<k) (hot : D≤A r) : V k-V (r+1)≤U := by
    have kr : J*r≤J*k := Nat.mul_le_mul_left J rk.le
    have rt : J*r≤T := by omega
    have seg := restrict S (j:=J*r) (k:=T-J*r) (by omega)
    have eq : J*r + J*(k-r)=J*k := by rw [←Nat.mul_add,Nat.add_sub_of_le rk.le]
    have portion := SeparableLogisticThermalBalance.interior seg (j:=J*(k-r)) (K:=J)
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left J (show 1≤k-r by omega))
      (by omega) long hot
    have start : (s+J*r)+J=s+J*(r+1) := by rw [Nat.mul_succ,Nat.add_assoc]
    have finish : s+J*r+J*(k-r)=s+J*k := by omega
    have endTime : s+J*r+(T-J*r)=s+T := by omega
    rw [start,finish,endTime] at portion
    have lower := total_mono x B (Nat.le_add_right s (J*r))
    change _≤3*b*(total x B (s+T)-total x B s)
    exact portion.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left lower _) (by positivity))
  have monotoneA (j : ℕ) (jk : j<k) : A j≤A (j+1) := by
    have base := Nat.mul_le_mul_left J (show j+1≤k+1 by omega)
    have seg := restrict S (j:=J*j) (k:=J) (by rw [←Nat.mul_succ];exact base.trans room)
    simpa only [A,Nat.mul_succ,←Nat.add_assoc] using SeparableLogisticThermalBalance.advance seg (j:=J) le_rfl
  have grow (j : ℕ) (jk : j<k) :
      (1+δ/4)*(A j-D+μ)≤A (j+1)-D+μ ∧ A (j+1)-A j≤2*δ*(V (j+1)-V j) := by
    have h:= Nat.mul_le_mul_left J (show j+1≤k+1 by omega)
    have seg := restrict S (show J*j+J≤T by rw [←Nat.mul_succ];exact h.trans room)
    simpa only [A,D,μ,V,δ,Nat.mul_succ,←Nat.add_assoc,b] using SeparableLogisticThermalRegion.block seg long
  have non : 0≤U := mul_nonneg (by positivity : 0≤3*b) (sub_nonneg.mpr (total_mono x B (Nat.le_add_right s T)))
  exact SeparableLogisticThermalInteriorCount.count dp du up non (by positivity) k A V monotoneA mono early cap grow

end LongTails.Proofs.SeparableLogisticThermalRunLength

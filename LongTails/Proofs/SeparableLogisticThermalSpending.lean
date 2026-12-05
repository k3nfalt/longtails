import LongTails.Proofs.SeparableLogisticThermalRegion
import LongTails.Proofs.SeparableLogisticPairMass

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalSpending

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair
open SeparableLogisticThermalRegion

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B m : ℝ} {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

lemma quiet (S : Segment z e B m s T) {j : ℕ} (hj : j≤T) :
    mass z B s (s+j) (e 2)≤z.l (e 1)*(total x B (s+j)-total x B s)/16 := by
  have bp := S.positive.trans_le (z.len (e 1)).1
  have du : angle z e≤2 := by dsimp only [angle];linarith only [(abs_le.mp (corr z (e 0) (e 1))).2]
  induction j with
  | zero => simp [mass]
  | succ j ih =>
    have co := S.cold j (by omega)
    have pay := mul_le_mul_of_nonneg_left (S.active j (by omega)) bp.le
    let f := weight x B (s+j) (e 2)
    have fn : 0≤f := Real.sigmoid_nonneg _
    change 256*f≤_ at co
    have upper := mul_le_of_le_one_left fn (z.len (e 2)).2
    have eq : mass z B s (s+(j+1)) (e 2)=mass z B s (s+j) (e 2)+z.l (e 2)*f := by
      simp only [mass,Nat.add_succ,coeff,Finset.sum_range_succ,f];ring
    rw [eq,Nat.add_succ,total_succ]
    nlinarith only [ih (by omega),co,pay,upper,mul_le_mul_of_nonneg_right du (mul_pos bp S.floor).le,
      mul_pos bp S.floor]

lemma last (S : Segment z e B m s T) {j K : ℕ} (hk : j+K≤T)
    (long : 1+8/(m*B*(z.l (e 1))^2)<(K:ℝ)) :
    z.used B (s+j)-z.used B s≤SeparableLogisticThermalCut.cutoff B m (z.l (e 1)) (z.l (e 0))+
      3*z.l (e 1)*(total x B (s+T)-total x B s) := by
  obtain ⟨h,bh,uh,hit⟩ := contacts (restrict S hk) long 0 (by decide)
  have hT : h≤s+T := by omega
  have Td : 0<T := by omega
  have init := S.clean 0 Td (e 0)
  rw [Nat.add_zero] at init
  have gain := SeparableLogisticPairMass.last_contact z (Nat.le_add_right _ _) bh e S.positive.le init hit
  have q : total x B h-total x B s≤total x B (s+T)-total x B s := sub_le_sub_right (total_mono x B hT) _
  have sh : s≤h := by omega
  have short := SeparableLogisticPairMass.mass_total (B:=B) z S.positive.le sh e
  have cold := quiet S (j:=h-s) (by omega)
  rw [Nat.add_sub_of_le sh] at cold
  have bp := S.positive.trans_le (z.len (e 1)).1
  nlinarith only [gain,q,short,cold,mul_le_mul_of_nonneg_left q bp.le,
    mul_nonneg bp.le (sub_nonneg.mpr (total_mono x B (Nat.le_add_right s T)))]

end LongTails.Proofs.SeparableLogisticThermalSpending

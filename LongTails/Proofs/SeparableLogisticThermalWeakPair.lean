import LongTails.Proofs.SeparableLogisticThermalQuickCount
import LongTails.Proofs.SeparableLogisticThermalTerminal

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalWeakPair

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair
open SeparableLogisticThermalRegion SeparableLogisticThermalPure

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B m α : ℝ} {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

lemma time (S : Segment z e B m s T) (cal : m*B=1/16) (m1 : m≤1) (ap : 0<α) (au : α≤1/64)
    (pitch : -α≤⟪z.e (e 0),z.e (e 1)⟫)
    (quiet : ∀ j<T,weight x B (s+j) (e 2)≤α*(z.l (e 1)*m/2)) (H : ℕ)
    (cap : 1+2*total x B (s+T)/(α*((width (z.l (e 1)):ℝ)*(z.l (e 1)*m/2)))<(1+1/(32*α))^H) :
    angle z e*(z.l (e 1))^2*T≤16384*((H:ℝ)+1) := by
  let b := z.l (e 1)
  let J := width b
  let k := T/J
  let μ := (J:ℝ)*(b*m/2)
  let D := shift z e B m
  let δ := angle z e
  let A (i : ℕ) := pairScore z e B (s+J*i)
  have bp : 0<b := S.positive.trans_le (z.len (e 1)).1
  obtain ⟨jp,long,upper,lower⟩ := resources bp (z.len _).2 S.temperature cal
  change 0<J at jp
  change (J:ℝ)*b^2≤132 at upper
  change 128≤(J:ℝ)*b^2 at lower
  have jp' : (0:ℝ)<J := by exact_mod_cast jp
  have up : 0<μ := mul_pos jp' (div_pos (mul_pos bp S.floor) (by norm_num))
  have room : J*k≤T := Nat.mul_div_le T J
  have du : δ≤2 := by dsimp only [δ,angle];linarith only [(abs_le.mp (corr z (e 0) (e 1))).2]
  have earn : 8≤m*B*b^2*(J:ℝ) := by rw [cal];linarith only [lower]
  have early (i : ℕ) (ik : i≤k) (low : A i≤D) : δ*i≤16*Real.exp 1 := by
    have cut : 0+J*i≤T := by simpa only [Nat.zero_add] using (Nat.mul_le_mul_left J ik).trans room
    have seg := restrict S cut
    rw [Nat.add_zero] at seg
    have heat := SeparableLogisticThermalRegion.early seg low
    rw [Nat.cast_mul] at heat
    change B*m*b^2*δ*((J:ℝ)*(i:ℝ))≤_ at heat
    nlinarith only [heat,mul_le_mul_of_nonneg_right earn (mul_nonneg S.angle.le (Nat.cast_nonneg i))]
  have grow (j : ℕ) (jk : j<k) : (1+1/(32*α))*(A j-D+α*μ)≤A (j+1)-D+α*μ := by
    have lim : J*j+J≤T := by rw [←Nat.mul_succ];exact (Nat.mul_le_mul_left J jk).trans room
    have seg := restrict S lim
    let t := s+J*j
    have coef := SeparableLogisticTrajectory.coeff_interval_le x B (α*(b*m/2)) t (t+J) (by omega) (e 2) (by
      intro h lo hi
      have q := quiet (h-s) (by dsimp only [t] at lo hi;omega)
      rwa [Nat.add_sub_of_le (show s≤h by dsimp only [t] at lo;omega)] at q)
    rw [Nat.add_sub_cancel_left] at coef
    have raw := mul_le_of_le_one_right (sub_nonneg.mpr (coeff_mono x B (e 2) (Nat.le_add_right t J))) (z.len (e 2)).2
    change mass z B t (t+J) (e 2)≤_ at raw
    have leak : mass z B t (t+J) (e 2)≤α*μ := by dsimp only [μ];linarith only [raw,coef]
    simpa only [A,D,δ,μ,b,Nat.mul_succ,←Nat.add_assoc] using SeparableLogisticThermalQuick.block seg long ap au pitch leak
  have finish := (SeparableLogisticThermalQuickCount.score_bound z S.positive.le e B (s+J*k)).trans
    (mul_le_mul_of_nonneg_left (total_mono x B (Nat.add_le_add_left room s)) (by norm_num : (0:ℝ)≤2))
  have cut : A k-D≤2*total x B (s+T) := by linarith only [finish,SeparableLogisticThermalQuickCount.nonnegative S m1]
  have cost := SeparableLogisticThermalQuickCount.count S.angle du (by positivity) (by
    linarith only [show 0≤1/(32*α) by positivity] : 1≤1+1/(32*α)) (mul_pos ap up)
    A k H early grow cut cap
  have eq := Nat.mod_add_div T J
  have rest := Nat.mod_lt T jp
  have stop : T≤J*(k+1) := by dsimp only [k];rw [Nat.mul_succ];omega
  have budget : (T:ℝ)≤(J:ℝ)*((k:ℝ)+1) := by exact_mod_cast stop
  change δ*b^2*T≤_
  nlinarith only [mul_le_mul_of_nonneg_left budget (mul_nonneg S.angle.le (sq_nonneg b)),cost,du,
    mul_le_mul_of_nonneg_right upper (by positivity [S.angle] : 0≤δ*((k:ℝ)+1)),Real.exp_one_lt_three,Nat.cast_nonneg H (α:=ℝ)]

end LongTails.Proofs.SeparableLogisticThermalWeakPair

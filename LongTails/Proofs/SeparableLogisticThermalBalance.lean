import LongTails.Proofs.SeparableLogisticThermalSpending

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalBalance

open SeparableLogisticTriplePair SeparableLogisticTripleScores SeparableLogisticTrajectory
open SeparableLogisticThermalRegion

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B m : ℝ} {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

lemma comparison (z : Rows x g) (e : Fin 3≃ι) {t h : ℕ} (hg : 0≤g) (th : t≤h)
    (cut : z.score B h (e 0)≤z.score B t (e 0)) :
    z.used B h-z.used B t≤2*mass z B t h (e 1)+2*mass z B t h (e 2) := by
  have n (i : Fin 3) : 0≤mass z B t h (e i) :=
    mul_nonneg (sub_nonneg.mpr (coeff_mono x B _ th)) (hg.trans (z.len _).1)
  have move := score_change z B t h (e 0)
  rw [sum_three e,real_inner_self_eq_norm_sq,z.unit,one_pow,mul_one] at move
  have full := total_mass z B t h
  rw [sum_three e] at full
  linarith only [move,full,cut,mul_le_mul_of_nonneg_left (abs_le.mp (corr z (e 1) (e 0))).1 (n 1),
    mul_le_mul_of_nonneg_left (abs_le.mp (corr z (e 2) (e 0))).1 (n 2)]

lemma advance (S : Segment z e B m s T) {j : ℕ} (hj : j≤T) :
    pairScore z e B s≤pairScore z e B (s+j) := by
  have bp := S.positive.trans_le (z.len (e 1)).1
  induction j with
  | zero => simp
  | succ j ih =>
    have inc := (SeparableLogisticThermalMotion.single z e (s+j) S.positive.le S.floor bp
      ⟨S.order,le_rfl⟩ (S.active j (by omega)) (S.cold j (by omega)) S.angle.le).2.2.1
    have n (i : Fin 3) : 0≤z.l (e i)*weight x B (s+j) (e i) :=
      mul_nonneg (S.positive.le.trans (z.len _).1) (Real.sigmoid_nonneg _)
    have pos := mul_nonneg S.angle.le (add_nonneg (n 0) (n 1))
    rw [Nat.add_succ]
    linarith only [inc,pos,ih (by omega)]

lemma interior (S : Segment z e B m s T) {j K : ℕ} (before : K≤j) (stop : j+K≤T)
    (long : 1+8/(m*B*(z.l (e 1))^2)<(K:ℝ)) (hot : shift z e B m≤pairScore z e B s) :
    z.used B (s+j)-z.used B (s+K)≤3*z.l (e 1)*(total x B (s+T)-total x B s) := by
  have sk := restrict S (j:=0) (k:=K) (by omega)
  rw [Nat.add_zero] at sk
  obtain ⟨t,st,tK,small⟩ := contacts sk long 1 (by decide)
  obtain ⟨h,jh,hT,last⟩ := contacts (restrict S stop) long 0 (by decide)
  have ht : h≤s+T := by omega
  have th : t≤h := by omega
  have keep := advance S (j:=t-s) (by omega)
  rw [Nat.add_sub_of_le st] at keep
  have cap : z.score B h (e 0)≤z.score B t (e 0) := by
    dsimp only [shift,pairScore] at hot keep
    linarith only [hot,keep,last,small]
  have spent := comparison z e S.positive.le th cap
  have sh := SeparableLogisticPairMass.mass_total (B:=B) z S.positive.le th e
  have bp := S.positive.trans_le (z.len (e 1)).1
  have cold := SeparableLogisticThermalSpending.quiet (restrict S (j:=t-s) (k:=h-t) (by omega))
    (j:=h-t) le_rfl
  rw [Nat.add_sub_of_le st,Nat.add_sub_of_le th] at cold
  have lo := total_mono x B st
  have hi := total_mono x B ht
  have diff := mul_le_mul_of_nonneg_left (sub_le_sub hi lo) bp.le
  have non := mul_nonneg bp.le (sub_nonneg.mpr (total_mono x B (Nat.le_add_right s T)))
  linarith only [spent,sh,cold,diff,non,z.used_mono S.positive.le B jh,z.used_mono S.positive.le B tK.le]

end LongTails.Proofs.SeparableLogisticThermalBalance

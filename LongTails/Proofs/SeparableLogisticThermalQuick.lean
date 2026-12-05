import LongTails.Proofs.SeparableLogisticThermalCoverage
import LongTails.Proofs.SeparableLogisticThermalRegion

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalQuick

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair
open SeparableLogisticThermalRegion

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B m α : ℝ} {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

lemma block (S : Segment z e B m s T) (long : 1+8/(m*B*(z.l (e 1))^2)<(T:ℝ))
    (ap : 0<α) (au : α≤1/64) (corrPair : -α≤⟪z.e (e 0),z.e (e 1)⟫)
    (leak : mass z B s (s+T) (e 2)≤α*((T:ℝ)*(z.l (e 1)*m/2))) :
    let μ := (T:ℝ)*(z.l (e 1)*m/2)
    let D := shift z e B m
    (1+1/(32*α))*(pairScore z e B s-D+α*μ)≤pairScore z e B (s+T)-D+α*μ := by
  intro μ D
  have δp : 1/2≤angle z e := by dsimp only [angle];linarith only [corrPair,au]
  have du : angle z e≤2 := by dsimp only [angle];linarith only [(abs_le.mp (corr z (e 0) (e 1))).2]
  have bp := S.positive.trans_le (z.len (e 1)).1
  have pos : 0≤μ := mul_nonneg (Nat.cast_nonneg T) (by positivity [S.floor])
  have payment := (SeparableLogisticThermalMotion.sums z e s T S.positive.le S.floor bp
    ⟨S.order,le_rfl⟩ S.active S.cold S.angle.le).1
  obtain ⟨t,st,tu,ht⟩ := contacts S long 0 (by decide)
  obtain ⟨v,sv,vu,hv⟩ := contacts S long 1 (by decide)
  have cover := SeparableLogisticThermalCoverage.pair z e S.positive.le ap.le corrPair
    ⟨t,st,tu.le,ht⟩ ⟨v,sv,vu.le,hv⟩
  have fn : 0≤mass z B s (s+T) (e 2) := mul_nonneg
    (sub_nonneg.mpr (coeff_mono x B _ (Nat.le_add_right s T))) (S.positive.le.trans (z.len _).1)
  have rn := add_le_add (abs_le.mp (corr z (e 2) (e 0))).1 (abs_le.mp (corr z (e 2) (e 1))).1
  exact SeparableLogisticThermalCoverage.geometric δp du pos ap au fn leak (by linarith only [rn])
    payment cover (pair_motion z e B s (s+T))

lemma growth {r μ U : ℝ} (rp : 1≤r) (mp : 0<μ) (A : ℕ→ℝ) (k : ℕ) (initial : 0≤A 0)
    (cap : A k≤U) (step : ∀ j<k,r*(A j+μ)≤A (j+1)+μ) :
    r^k≤1+U/μ := by
  have lower (j : ℕ) (jk : j≤k) : r^j*μ≤A j+μ := by
    induction j with
    | zero => simpa only [pow_zero,one_mul,le_add_iff_nonneg_left] using initial
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (zero_le_one.trans rp)).trans (step j (by omega))
  apply (mul_le_mul_iff_left₀ mp).mp
  rw [add_mul,one_mul,div_mul_cancel₀ _ mp.ne']
  linarith only [lower k le_rfl,cap]

end LongTails.Proofs.SeparableLogisticThermalQuick

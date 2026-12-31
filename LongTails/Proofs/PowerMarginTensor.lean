import LongTails.Proofs.PowerMarginSignal

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginSignal

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin PowerMarginSpin.Auxiliary PowerMarginRail PowerMarginBlocks
  PowerMarginWeave PowerMarginLamp PowerMarginAxle PowerMarginImpulse

variable {h : ℝ} {D : Fin n → Tape n → V →ₗ[ℝ] V}

open PowerMarginTally


open PowerMarginTriangle PowerMarginQuartic

variable {l : ℕ} {K G Q W B : ℝ}

open PowerMarginBand PowerMarginDual PowerMarginSpin.Auxiliary
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  (T : Shelf F U) {d : Fin n → Tape n → U}

lemma rates {k : ℕ} (hk : k ≤ n) {y : Tape n → ℝ} (hy : Past k y) :
    (∑ t, weight F n t * y t) = ∑ t, weight F k t * y t := by
  have he := early F hk (q:=fun t _ => y t) (fun _ => integrable_const _)
    (fun t u h => by dsimp only; rw [hy t u h])
  simpa only [weight,integral_mul_const] using he

omit [FiniteDimensional ℝ U] in
lemma later (ha : 0 < F.m.a) (hd : Visible d) (k i j : Fin n) (hij : i ≤ j) :
    (∑ t, record F (curvature F) k t * reach T d k i t * reach T d k j t) =
    ∑ t, (∫ x, F.likelihood (j.val+1) t x * curvature F k t x ∂stdGaussian E) *
      reach T d k i t * reach T d k j t := by
  by_cases hki : k ≤ i
  · let q (t : Tape n) (x : E) := curvature F k t x * reach T d k i t * reach T d k j t
    have hh : Past (j.val+1) q := by
      intro t u he
      funext x
      unfold q
      rw [curved_past F k t u (he.mono (by omega)),reach_past T hd k i t u (he.mono
        (by omega)),reach_past T hd k j t u he]
    have hq (t : Tape n) : Integrable (q t) (stdGaussian E) :=
      ((curved ha k t).int.mul_const _).mul_const _
    have he := early F j.isLt hq hh
    simpa only [q,← mul_assoc,integral_mul_const,record] using he
  simp [reach,hki]

lemma paired (ha : 0 < F.m.a) (hd : Visible d) (i j : Fin n) (hij : i ≤ j) :
    ⟪pack F (testVal T d i),pack F (testVal T d j)⟫ =
      (∑ t, weight F n t * ⟪d i t,d j t⟫) - form (record F (curvature F)) (reach T d) i j := by
  have hp : Past (j.val+1) (fun t => ⟪d i t,d j t⟫) := by
    intro t u he
    dsimp only
    rw [hd i _ _ (he.mono (by omega)),hd j _ _ he]
  rw [inner_at F j.isLt (test_nice T d i) (test_nice T d j)
    ((test_past T hd i).mono (by omega)) (test_past T hd j),form,rates j.isLt hp]
  simp_rw [local_cross T ha d i j hij,later T ha hd _ i j hij]
  rw [sum_sub_distrib,sum_comm (s:=univ) (t:=univ) (f:=fun t : Tape n => fun k =>
    (∫ x, F.likelihood (j.val+1) t x * curvature F k t x ∂stdGaussian E) *
      reach T d k i t * reach T d k j t)]

lemma pair_all (ha : 0 < F.m.a) (hd : Visible d) (i j : Fin n) :
    ⟪pack F (testVal T d i),pack F (testVal T d j)⟫ =
      (∑ t, weight F n t * ⟪d i t,d j t⟫) - form (record F (curvature F)) (reach T d) i j := by
  rcases le_total i j with h|h
  · exact paired T ha hd i j h
  rw [real_inner_comm,paired T ha hd j i h]
  congr 1
  · exact sum_congr rfl fun _ _ => congrArg (_ * ·) (real_inner_comm _ _)
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

lemma total (ha : 0 < F.m.a) (hd : Visible d) (u : ℕ → ℝ) :
    ‖combine u (fun i => pack F (testVal T d i))‖^2 =
      (∑ t, weight F n t * ‖combine u (fun i => d i t)‖^2) -
        tally (record F (curvature F)) (reach T d) u := by
  rw [PowerMarginImpulse.gram,PowerMarginTally.expand]
  simp_rw [pair_all T ha hd,mul_sub,mul_sum,PowerMarginImpulse.gram]
  rw [sum_sub_distrib]
  congr 1
  rw [sum_comm]
  simp_rw [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end LongTails.Proofs.PowerMarginSignal

import LongTails.Proofs.PowerMarginSnap
import LongTails.Proofs.PowerMarginTally

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin PowerMarginSpin.Auxiliary PowerMarginRail PowerMarginBlocks
  PowerMarginWeave PowerMarginLamp PowerMarginAxle PowerMarginImpulse

variable {h : ℝ} {D : Fin n → Tape n → V →ₗ[ℝ] V}

open PowerMarginTally


noncomputable def tap (S : Shelf F V) (h : ℝ) (D : Fin n → Tape n → V →ₗ[ℝ] V)
    (k i : Fin n) (t : Tape n) :=
  if k ≤ i then ⟪S.cool k t,D i t (Strip.arm (h:=h) (S:=S) k t)⟫ else 0

noncomputable def bill (w r : ℝ) (k : Fin n) (t : Tape n) :=
  ∫ x, F.likelihood n t x * arc Z w r k t x ∂stdGaussian E

namespace Strip

variable (H : Strip S h r w)

omit [BorelSpace E] in
lemma tap_past (hd : Ready S D) (k i : Fin n) : Past (i.val+1) (tap S h D k i) := by
  intro t u he
  unfold tap
  split
  · rename_i hki
    have hh := he.mono (show k.val ≤ i.val+1 by omega)
    have hv : arm (S:=S) (h:=h) k t = arm (S:=S) (h:=h) k u := by
      unfold arm proj
      have hm : S.space t k = S.space u k := S.online _ _ _ hh
      rw [S.seen _ _ _ hh]
      exact congrArg (fun U : Submodule ℝ V => (price F.m h)⁻¹ • U.starProjection (S.w k u)) hm
    rw [hv,S.cool_known _ _ _ hh,hd.past i t u he]
  rfl

lemma single (hd : Ready S D) {k i j : Fin n} (hki : k ≤ i) (hij : i ≤ j) :
    ⟪pack F (H.snap Z D k i),pack F (err S D j)⟫ =
      lever w r * ∑ t, bill Z w r k t * tap S h D k i t * tap S h D k j t := by
  let q (t : Tape n) (x : E) := arc Z w r k t x * tap S h D k i t * tap S h D k j t
  have hq : Past (j.val+1) q := by
    intro t u he
    funext x
    unfold q
    rw [arc_past Z w r _ _ _ (he.mono (by omega)),tap_past (h:=h) hd k i t u
      (he.mono (by omega)),tap_past (h:=h) hd k j t u he]
  have ht (t : Tape n) : Integrable (q t) (stdGaussian E) :=
    (((arc_mild Z w r k t).int.mul_const _).mul_const _)
  have hb (t : Tape n) : bill Z w r k t * tap S h D k i t * tap S h D k j t =
      ∫ x, F.likelihood n t x * q t x ∂stdGaussian E := by
    unfold bill q
    simp_rw [← mul_assoc,integral_mul_const]
  simp_rw [hb]
  rw [inner_at F j.isLt (H.snap_good Z hd k i) (err_good S D j)
    ((H.snap_past Z hd hki).mono (by omega)) ((hd.plain Z 0).known j),
    early F j.isLt ht hq,mul_sum]
  apply sum_congr rfl
  intro t _
  simp_rw [H.flash Z hd,q,tap,ite_eq_left hki,ite_eq_left (hki.trans hij)]
  exact dial Z H.hw H.hr k t j.isLt _ _ (caught hd (hki.trans hij) _ _)

lemma connect (hd : Ready S D) (i j : Fin n) (hij : i ≤ j) :
    ⟪pack F (out Z (stack (H.dialer Z) D) i),pack F (err S D j)⟫ =
      lever w r * form (bill Z w r) (tap S h D) i j := by
  rw [H.together Z hd,row,sum_inner,form,mul_sum]
  apply sum_congr rfl
  intro k _
  split
  · rename_i hki
    exact H.single Z hd hki hij
  rename_i hki
  simp [tap,hki]

end Strip

end LongTails.Proofs.PowerMarginBand

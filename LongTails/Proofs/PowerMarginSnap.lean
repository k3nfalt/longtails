import LongTails.Proofs.PowerMarginDial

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

namespace Strip

variable (H : Strip S h r w)

omit [BorelSpace E] in
lemma safe (i : Fin n) (t : Tape n) : Stable (H.dialer Z i t) := by
  unfold dialer
  split
  · exact (H.lamp Z).wave_stable i t
  exact (H.lamp Z).center_stable F i t

omit [BorelSpace E] in
lemma sight (i : Fin n) : Past (i.val+1) (H.dialer Z i) := by
  intro t u he
  have hh := he.mono (Nat.le_succ i.val)
  have hv : arm (S:=S) (h:=h) i t = arm (S:=S) (h:=h) i u :=
    (H.lamp Z).hv i _ _ hh
  funext x
  rw [H.detail Z,H.detail Z,hv]
  unfold phase Forest.gap
  rw [he i (by omega),F.hv _ _ _ hh,F.hb _ _ _ hh,known Z w r i _ _ hh]

noncomputable def snap (Z : Auxiliary S) (H : Strip S h r w)
    (D : Fin n → Tape n → V →ₗ[ℝ] V) (k i : Fin n) :=
  operate (H.dialer Z k) (out Z (mat D) i)

lemma snap_good (hd : Ready S D) (k i : Fin n) : Nice (H.snap Z D k i) :=
  fun t => (H.safe Z k t).map ((hd.plain Z 0).good i t)

omit [BorelSpace E] in
lemma snap_past (hd : Ready S D) {k i : Fin n} (hki : k ≤ i) :
    Past (i.val+1) (H.snap Z D k i) := by
  intro t u he
  funext x
  unfold snap operate
  rw [H.sight Z k t u (he.mono (by omega)),(hd.plain Z 0).present i t u he]

omit [BorelSpace E] in
lemma flash (hd : Ready S D) (k i j : Fin n) (t : Tape n) (x : E) :
    let a := arm (S:=S) (h:=h) k t
    ⟪H.snap Z D k i t x,err S D j t x⟫ =
      ⟪D j t a,Auxiliary.residual S (j.val+1) t x⟫ *
        (⟪D i t a,Z.noise x⟫ * phase Z w r k t x) := by
  intro a
  rw [snap,operate,H.detail]
  change ⟪phase Z w r k t x • (⟪a,D i t (Z.noise x)⟫ • a),
    D j t (Auxiliary.residual S (j.val+1) t x)⟫ = _
  rw [real_inner_smul_left,real_inner_smul_left,hd.sym j t,hd.sym i t]
  ring

lemma together (hd : Ready S D) (i : Fin n) :
    pack F (out Z (stack (H.dialer Z) D) i) =
      row (fun k => pack F (H.snap Z D k i)) i := by
  rw [← pack_row F (fun k => H.snap_good Z hd k i)]
  unfold snap
  rw [at_row]
  rfl

end Strip

lemma caught (hd : Ready S D) {k j : Fin n} (hkj : k ≤ j) (t : Tape n) (u : V) :
    D j t u ∈ S.space t k := by
  apply S.nested t (show k.val ≤ j.val from hkj)
  apply Submodule.starProjection_eq_self_iff.mp
  change proj (S.space t) j (D j t u) = D j t u
  apply ext_inner_right ℝ
  intro y
  rw [PowerMarginDrops.symm,hd.sym j t,hd.sym j t,hd.cold]

end LongTails.Proofs.PowerMarginBand

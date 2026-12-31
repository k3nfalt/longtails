import LongTails.Proofs.PowerMarginRay

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginLamp

variable {h : ℝ}

noncomputable def price (m : Model) (h : ℝ) := 32*m.δ*h

structure Strip (S : Shelf F V) (h r w : ℝ) : Prop where
  hh : 0 < h
  hh' : h ≤ 1
  hr : 0 < r
  hr' : r ≤ 2*h^2
  hw : 0 < w
  hγ : F.m.γ ≤ 2
  hδ : price F.m h ≤ 1
  cost : ∀ i t, ‖S.w i t‖ ≤ price F.m h

namespace Strip

variable (H : Strip S h r w)
include H

omit [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ V] in
lemma range : r ≤ 2 := H.hr'.trans (by nlinarith [H.hh,H.hh'])

omit [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ V] in
lemma pos : 0 < price F.m h := by
  have := F.m.hδ
  have := H.hh
  unfold price
  positivity

omit [BorelSpace E] in
lemma limited (i : Fin n) (t : Tape n) (x : E) : |pulse Z w r i t x| ≤ price F.m h := by
  apply le_of_sq_le_sq _ H.pos.le
  rw [sq_abs,price]
  exact (peak Z H.hw H.hr H.range i t x).trans
    ((mul_le_mul_of_nonneg_left H.hr' (by positivity)).trans
      (by nlinarith [sq_nonneg (F.m.δ*h)]))

noncomputable def arm (i : Fin n) (t : Tape n) :=
  (price F.m h)⁻¹ • proj (S.space t) i (S.w i t)

noncomputable def lamp (Z : Auxiliary S) (H : Strip S h r w) : Lamp n E V where
  v := arm (h:=h) (S:=S)
  b := pulse Z w r
  hv i t u he := by
    unfold arm proj
    have hh : S.space t i = S.space u i := S.online _ _ _ he
    rw [S.seen _ _ _ he]
    exact congrArg (fun U : Submodule ℝ V => (price F.m h)⁻¹ • U.starProjection (S.w i u)) hh
  hb := known Z w r
  hv' i t := by
    rw [arm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr H.pos),inv_mul_le_iff₀ H.pos,mul_one]
    exact (PowerMarginDrops.small _ _ _).trans (H.cost i t)
  hb' i t x := (H.limited Z i t x).trans H.hδ
  hc i t := (still Z w r i t ((S.space t i).zero_mem)).cont

variable {l : ℕ}

lemma tight (hl : n ≤ 2^l) : (H.lamp Z).Tight (price F.m h) ((l+1:ℝ)^2) := by
  intro t x
  refine le_trans (le_of_eq ?_) (PowerMarginFrame.global (S.nested t)
    (S.safe t (fun i => (H.cost i _).trans H.hδ)) hl x)
  apply sum_congr rfl
  intro i _
  change price F.m h ^ 2 * ⟪arm (S:=S) (h:=h) i t,x⟫^2 = _
  rw [arm,real_inner_smul_left,←mul_pow,←mul_assoc,mul_inv_cancel₀ H.pos.ne',one_mul]

lemma frame (hl : n ≤ 2^l) : (H.lamp Z).Frame ((l+1:ℝ)^2) :=
  (H.lamp Z).framed (H.tight Z hl) (H.limited Z)

omit [BorelSpace E] in
lemma current : PowerMarginRail.Current Z (zoom w r) (H.lamp Z).wave :=
  Lamp.current (fun i t _ hv => still Z w r i t hv)

omit [BorelSpace E] in
lemma gentle_bound (hf : w ≤ r) : (H.lamp Z).Gentle Z (3072*F.m.δ^4*w^2) := by
  refine ⟨by positivity,fun i t => ?_⟩
  have hr := H.hr
  have hw := H.hw
  by_cases ha : active F.m.γ r ‖S.cool i t‖
  · refine ⟨r⁻¹ • S.cool i t,?_,fun x => ?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
      exact ha.1
    change ((bit F.m 1 (F.gap i t x) - 1/2) * pulse Z w r i t x)^2 ≤ _
    rw [pulse,ite_eq_left ha,min_eq_left ((one_le_div hw).mpr hf),one_mul]
    have he : value Z w r i t x =
        F.gap i t x + w/2*⟪r⁻¹ • S.cool i t,Z.noise x⟫ := by
      rw [value,ray,inner_add_left,real_inner_smul_left,real_inner_smul_left,Z.coord,
        zoom,Forest.gap]
      field_simp
      ring
    rw [he]
    exact gentle _ (shape hw hr (norm_nonneg _) ha.1) (hf.trans H.range)
      (by rw [abs_of_pos (by positivity)]; linarith) _ _
  refine ⟨0,by simp,fun x => ?_⟩
  change (_ * pulse Z w r i t x)^2 ≤ _
  rw [pulse,ite_eq_right ha,mul_zero,zero_pow (by decide : 2 ≠ 0)]
  positivity

end Strip

end LongTails.Proofs.PowerMarginBand

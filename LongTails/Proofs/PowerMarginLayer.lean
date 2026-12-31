import LongTails.Proofs.PowerMarginPool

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


open PowerMarginTriangle PowerMarginQuartic

variable {l : ℕ} {K G Q W B : ℝ}

structure Layer (S : Shelf F V) (h : ℝ) : Prop where
  hh : 0 < h
  hh' : h ≤ 1
  hγ : F.m.γ ≤ 2
  hδ : price F.m h ≤ 1
  cost : ∀ i t, ‖S.w i t‖ ≤ price F.m h
  span : ∀ i t, ‖S.a i t‖ ≤ 2*h^2

structure Control (Z : Auxiliary S) (D : Fin n → Tape n → V →ₗ[ℝ] V)
    (l : ℕ) (h K B Q : ℝ) : Prop where
  hl : n ≤ 2^l
  hd : Ready S D
  hb : 0 ≤ B
  hf : ∀ t, Family (fun i => D i t) B
  hn : n*(price F.m h)^2 ≤ Q^2
  hq : Checked (fun i => pack F (err S D i)) Q
  hp : Checked (fun i => pack F (out Z (mat D) i)) Q
  hi : ∃ W G, Cover n Q K W G ∧ ∀ u, Test u → Light F (mix u (err S D)) G
  hj : ∃ W G, Cover n Q K W G ∧ ∀ u, Test u → Light F (mix u (out Z (mat D))) G

variable {Z}

lemma Control.tally_bound (hc : Control Z D l h K B Q) (H : Strip S h r w)
    {u : ℕ → ℝ} (hu : Test u) :
    |tally (bill Z w r) (tap S h D) u| ≤ (2*l+1)*factor l K B * Q^2 := by
  have he : Checked (fun i => pack F (out Z (stack (H.dialer Z) D) i))
      (lever w r * (factor l K B * Q)) := by
    rcases le_or_gt w r with hw|hw
    · obtain ⟨W,G,hc',hi⟩ := hc.hi
      exact H.output_fine Z hc.hl hw hc.hd hc.hb hc.hf hc.hn hc' hi hc.hq
    obtain ⟨W,G,hc',hj⟩ := hc.hj
    exact H.output_coarse Z hc.hl hw hc.hd hc.hb hc' hj hc.hp
  have hz : 0 < lever w r := by
    have := H.hr; have := H.hw; unfold lever zoom; positivity
  have ht := PowerMarginTally.charge hc.hl he hc.hq (H.connect Z hc.hd) hu
  rw [abs_mul,abs_of_pos hz] at ht
  apply le_of_mul_le_mul_left _ hz
  exact ht.trans_eq (by ring)

omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
lemma Layer.strip (H : Layer S h) (hr : 0 < r) (hr' : r ≤ 2*h^2) (hw : 0 < w) :
    Strip S h r w := ⟨H.hh,H.hh',hr,hr',hw,H.hγ,H.hδ,H.cost⟩

omit [BorelSpace E] in
lemma Layer.length (H : Layer S h) (i : Fin n) (t : Tape n) : ‖S.cool i t‖ ≤ 2*h^2 :=
  (PowerMarginDrops.small _ _ _).trans (H.span i t)

omit [BorelSpace E] in
lemma Layer.reach (H : Layer S h) (hb : 0 ≤ B) (hf : ∀ t, Family (fun i => D i t) B)
    {u : ℕ → ℝ} (hu : Test u) (k : Fin n) (t : Tape n) :
    |combine u (fun i => tap S h D k i t)| ≤ B * ‖S.cool k t‖ := by
  let a := Strip.arm (h:=h) (S:=S) k t
  let v (i : ℕ) := u i * (if k.val ≤ i then 1 else 0)
  have hv : Test v := join hu (either (fun i => k.val ≤ i))
  have he : combine u (fun i => tap S h D k i t) =
      ⟪S.cool k t,combine v (fun i => D i t a)⟫ := by
    simp only [combine,v,tap,inner_sum,real_inner_smul_right,smul_eq_mul]
    apply sum_congr rfl
    intro i _
    simp only [← Fin.le_def]
    split <;> simp [a]
  have ha : ‖a‖ ≤ 1 := by
    have hp : 0 < price F.m h := by have := H.hh; have := F.m.hδ; unfold price; positivity
    unfold a
    rw [Strip.arm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_le_iff₀ hp,mul_one]
    exact (PowerMarginDrops.small _ _ _).trans (H.cost k t)
  rw [he,mul_comm B]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((hf t a v hv).trans (mul_le_of_le_one_right hb ha)) (norm_nonneg _))

end LongTails.Proofs.PowerMarginBand

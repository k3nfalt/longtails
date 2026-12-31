import LongTails.Proofs.PowerMarginSpin

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginWeave

open PowerMarginSpin PowerMarginFlow PowerMarginDual PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)

abbrev Loom (n : ℕ) (E V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  Fin n → Tape n → E → V →L[ℝ] V

structure Woven (s : ℝ) (A : Loom n E V) : Prop where
  bounded : ∀ i t, Stable (A i t)
  latest : ∀ i : Fin n, Past (i.val+1) (A i)
  inside : ∀ i t x v, A i t x (proj (S.space t) i v) = A i t x v
  still : ∀ (i : Fin n) t v, v ∈ S.space t i → Flow (Z.shift s v) (A i t) (fun _ => 0)

noncomputable def gauge (A : Loom n E V) (i : Fin n) (t : Tape n) (x : E) :=
  columns (A i t x)

noncomputable def out (A : Loom n E V) (i : Fin n) (t : Tape n) (x : E) :=
  A i t x (Z.noise x)

noncomputable def back (S : Shelf F V) (A : Loom n E V) (i : Fin n) (t : Tape n) (x : E) :=
  A i t x (Auxiliary.residual S (i.val+1) t x)

variable {Z} {s : ℝ} {A B : Loom n E V}

lemma Woven.norm (h : Woven Z s A) (i : Fin n) : Nice (gauge A i) :=
  fun t => (h.bounded i t).cols

lemma Woven.good (h : Woven Z s A) (i : Fin n) : Nice (out Z A i) :=
  fun t => (h.bounded i t).map Z.finite

lemma Woven.reg (h : Woven Z s A) (i : Fin n) : Nice (back S A i) :=
  fun t => (h.bounded i t).map (Auxiliary.regular _ _ _)

omit [BorelSpace E] in
lemma Woven.present (h : Woven Z s A) (i : Fin n) : Past (i.val+1) (out Z A i) := by
  intro t u he
  funext x
  unfold out
  rw [h.latest i _ _ he]

omit [BorelSpace E] in
lemma Woven.depth (h : Woven Z s A) (i : Fin n) : Past (i.val+1) (gauge A i) := by
  intro t u he
  funext x
  unfold gauge
  rw [h.latest i _ _ he]

omit [BorelSpace E] in
lemma Woven.known (h : Woven Z s A) (i : Fin n) : Past (i.val+1) (back S A i) := by
  intro t u he
  funext x
  unfold back Auxiliary.residual
  rw [h.latest i _ _ he,S.seen_row _ _ _ he]

lemma formula (ha : Woven Z s A) (hb : Woven Z s B) (i j : Fin n) (hij : i ≤ j) :
    ⟪pack F (out Z A i),pack F (out Z B j)⟫ =
    ⟪pack F (gauge A i),pack F (gauge B j)⟫ +
    s*⟪pack F (out Z A i),pack F (back S B j)⟫ := by
  have h := Nat.succ_le_succ hij
  rw [inner_at F j.isLt (ha.good i) (hb.good j) ((ha.present _).mono h) (hb.present _),
    inner_at F j.isLt (ha.norm i) (hb.norm j) ((ha.depth _).mono h) (hb.depth _),
    inner_at F j.isLt (ha.good i) (hb.reg j) ((ha.present _).mono h) (hb.known _),
    mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  exact transfer Z s j.isLt t (U:=S.space t j) (ha.bounded i t) (hb.bounded j t)
    (hb.inside j t) (fun v hv => ha.still i t v (S.nested t hij hv)) (hb.still j t)

lemma handle {l : ℕ} (hl : n ≤ 2^l) (ha : Woven Z s A) (hs : 0 ≤ s) {P Q : ℝ}
    (hp : Checked (fun i => pack F (gauge A i)) P)
    (hq : Checked (fun i => pack F (back S A i)) Q) :
    Checked (fun i => pack F (out Z A i)) (P + (2*l+1)*(s*Q)) := by
  have he : Checked (fun i => s • pack F (back S A i)) (s*Q) := by
    intro u h
    simp only [combine,smul_comm _ s,← Finset.smul_sum,norm_smul,Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hq u h) hs
  refine impulse hl he hp (fun i j hij => ?_)
  rw [real_inner_smul_right,formula ha ha i j hij]

end LongTails.Proofs.PowerMarginWeave

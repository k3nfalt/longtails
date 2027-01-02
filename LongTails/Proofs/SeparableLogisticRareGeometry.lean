import LongTails.Proofs.SeparableLogisticInstances
import LongTails.Proofs.TunedSeparatorGeometry
import LongTails.Proofs.SeparableLogisticExecution

open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticInstances
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticRareGeometry

private def squareParams (p : Params) : LongTails.Setups.TunedSeparatorGD.Params :=
  ⟨p.n, p.n, p.γ, p.R⟩

noncomputable def embed {p : Params} (e : Fin 3 ↪ Fin p.n) (x y z : ℝ) : Point p :=
  EuclideanSpace.single (e 0) x + EuclideanSpace.single (e 1) y + EuclideanSpace.single (e 2) z

lemma embed_inner {p : Params} (e : Fin 3 ↪ Fin p.n) (x y z u v w : ℝ) :
    ⟪embed e x y z, embed e u v w⟫ = x*u+y*v+z*w :=
  TunedSeparatorGeometry.embed_inner (p := squareParams p) e x y z u v w

lemma embed_smul {p : Params} (e : Fin 3 ↪ Fin p.n) (t x y z : ℝ) :
    t • embed e x y z = embed e (t*x) (t*y) (t*z) :=
  TunedSeparatorGeometry.embed_smul (p := squareParams p) e t x y z

lemma embed_add {p : Params} (e : Fin 3 ↪ Fin p.n) (x y z u v w : ℝ) :
    embed e x y z + embed e u v w = embed e (x+u) (y+v) (z+w) :=
  TunedSeparatorGeometry.embed_add (p := squareParams p) e x y z u v w

abbrev Groups (m r : ℕ) := Fin m ⊕ (Fin m ⊕ Fin r)

def row {p : Params} {m r : ℕ} (x y z : Point p) : Groups m r → Point p :=
  Sum.elim (fun _ => x) (Sum.elim (fun _ => y) (fun _ => z))

noncomputable def data {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (x y z : Point p) : Data p :=
  ⟨fun i => row x y z (index.symm i), fun _ => true⟩

lemma signed_at {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (x y z : Point p) (i : Groups m r) :
    signed (data index x y z) (index i) = row x y z i := by simp [signed, data]

lemma spare_data {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (x y z : Point p) (hn : 3 < (p.n : ℕ)) : Spare (data index x y z) := by
  refine SeparableLogisticExecution.spare_of_factor _ (fun j => (index.symm j).elim (fun _ => (0 : Fin 3))
    (Sum.elim (fun _ => 1) (fun _ => 2))) ![x, y, z] (by simpa using hn) (fun j => ?_)
  simp only [signed, data, ite_true]
  rcases index.symm j with _ | _ | _ <;> rfl

lemma sum_rows {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (x y z : Point p) {M : Type*} [AddCommMonoid M] (f : Point p → M) :
    ∑ i, f (signed (data index x y z) i) = m • f x + m • f y + r • f z :=
  TunedSeparatorGeometry.sum_rows (p := squareParams p) index x y z f

noncomputable def slope (g : ℝ) : ℝ := Real.sqrt (1 - 4*g^2)/2

noncomputable def first {p : Params} (e : Fin 3 ↪ Fin p.n) (R g : ℝ) : Point p :=
  embed e (2*R*g) (2*R*slope g) 0

noncomputable def second {p : Params} (e : Fin 3 ↪ Fin p.n) (R g : ℝ) : Point p :=
  embed e (2*R*g) (-R*slope g) 0

noncomputable def rare {p : Params} (e : Fin 3 ↪ Fin p.n) (R g : ℝ) : Point p :=
  embed e (-(R*g)) 0 (Real.sqrt 3*R*g)

lemma slope_sq {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1/8) : 4 * slope g ^ 2 = 1 - 4*g^2 :=
  TunedSeparatorGeometry.slope_sq hg hg'

lemma rare_radius {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (hm : 0 < m) (e : Fin 3 ↪ Fin p.n) {R g : ℝ} (hR : 0 < R) (hg : 0 ≤ g) (hg' : g ≤ 1/8) :
    radius (data index (first e R g) (second e R g) (rare e R g)) = R :=
  TunedSeparatorGeometry.rare_radius (p := squareParams p) index hm e hR hg hg'

lemma rare_margin {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (hm : 0 < m) (hr : 0 < r) (e : Fin 3 ↪ Fin p.n) {R g : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g) :
    margin (data index (first e R g) (second e R g) (rare e R g)) = R*g :=
  TunedSeparatorGeometry.rare_margin (p := squareParams p) index hm hr e hR hg

end LongTails.Proofs.SeparableLogisticRareGeometry

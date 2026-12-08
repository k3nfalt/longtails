import LongTails.Proofs.TunedSeparatorGeometry
import LongTails.Proofs.TunedSeparatorDynamics

open LongTails.Setups.TunedSeparatorGD
open LongTails.Proofs.TunedSeparatorGeometry
open LongTails.Proofs.TunedSeparatorDynamics
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TunedSeparatorEmbedding

noncomputable def step {p : Params} (D : Data p) (η : ℝ) (w : Point p) := w - η • gradient D w

noncomputable def weights {p : Params} (e : Fin 3 ↪ Fin p.d) (R g m η : ℝ) (s : State) : Point p :=
  embed e (η*R*g*s.x) (η*R*m*slope g*s.y) (η*R*Real.sqrt 3*g*s.z)

lemma scores {p : Params} (e : Fin 3 ↪ Fin p.d) (R g m η : ℝ) (s : State)
    (hc : m*slope g^2 ≠ 0) :
    let c := m*slope g^2
    let h := η*R^2
    let w := weights e R g m η s
    ⟪w, first e R g⟫ = firstScore g c h s ∧
      ⟪w, second e R g⟫ = secondScore g c h s ∧ ⟪w, rare e R g⟫ = rareScore g h s := by
  dsimp only
  simp only [weights, first, second, rare, embed_inner, firstScore, secondScore, rareScore, axial]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hm : m ≠ 0 := fun hz => hc (by simp [hz])
  have ha : slope g ≠ 0 := fun hz => hc (by simp [hz])
  constructor
  · field_simp [hm, ha]; ring
  constructor
  · field_simp [hm, ha]; ring
  · linear_combination η*R^2*g^2*s.z*hs

lemma step_weights {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n)
    (e : Fin 3 ↪ Fin p.d) (R g η : ℝ) (s : State)
    (hc : ((k : ℝ)/p.n)*slope g^2 ≠ 0) :
    let m := (k : ℝ) / p.n
    let α := (r : ℝ) / p.n
    let D := data index (first e R g) (second e R g) (rare e R g)
    step D η (weights e R g m η s) = weights e R g m η (advance g (m*slope g^2) m α (η*R^2) s) := by
  dsimp only
  obtain ⟨h₁,h₂,h₃⟩ := scores e R g ((k : ℝ)/p.n) η s hc
  unfold step gradient
  rw [sum_rows index _ _ _ (fun x => Real.sigmoid (-⟪_, x⟫) • x)]
  simp only [h₁, h₂, h₃]
  simp only [smul_neg, sub_neg_eq_add, ← Nat.cast_smul_eq_nsmul ℝ,
    first, second, rare, embed_smul, embed_add, weights, advance, firstScore, secondScore]
  congr 1 <;> ring

lemma path_eq {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n)
    (e : Fin 3 ↪ Fin p.d) (R g η : ℝ) (t : ℕ) (hc : ((k : ℝ)/p.n)*slope g^2 ≠ 0) :
    let m := (k : ℝ)/p.n
    let α := (r : ℝ)/p.n
    let D := data index (first e R g) (second e R g) (rare e R g)
    (step D η)^[t] 0 = weights e R g m η (path g (m*slope g^2) m α (η*R^2) t) := by
  dsimp only
  induction t with
  | zero => ext i; simp [path, weights, embed, PiLp.single_apply]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, path_succ]
    exact step_weights index e R g η _ hc

end LongTails.Proofs.TunedSeparatorEmbedding

import LongTails.Proofs.PowerMarginPanelCoin

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ} {α : Type}

open PowerMarginOrbit DuelingBinaryTesting

namespace Session

variable [NeZero k] [Fintype α] [Nonempty α] (S : Session k d α)
    {P : Memory k d} {x : Point d} {X : Set (Fin k → α)}
    {m : ℕ} {B : ℝ} {f : (Fin k → α) → ℝ}
    {g : Memory k d → (Fin k → α) → ℝ}

noncomputable def fee := 8*S.δ^2+8*k*exp (-S.L)

omit [NeZero k] [Fintype α] [Nonempty α] in
lemma fee_pos : 0 ≤ S.fee := by unfold fee; positivity

lemma pair {ι : Type} [Fintype ι] (R : S.Sensor) {y : Point d}
    (a : (Fin k → α) → ι → ℝ) (ha : ∀ z i, 0 ≤ a z i) (ht : ∀ z, ∑ i, a z i = 1)
    (xs : ι → List (Point d)) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hk : S.knows X P m) (hm : ((m+6:ℕ):ℝ)*exp (-10*S.L) ≤ S.w.q)
    {r : ℝ} (hr : 1 ≤ r)
    (F : Memory k d → Bool → (Fin k → α) → ℝ) (hn : ∀ Q o z, F Q o z ≤ 0)
    (hc : ∀ Y ⊆ X, ∀ Q, S.knows Y Q (m+6) → ∀ o, Fund B Y (F Q o))
    (he : ∀ Q z, f z - r*S.bill Q (a z) xs z ≤
      (1+4*R.η)*mix (S.chance R x y z) (F Q true z) (F Q false z)) :
    Fund B X (fun z => f z - r*S.bill P (a z) (fun i => x::y::xs i) z - S.fee) := by
  have hl := S.withdraw (B:=B) (f:=fun z => f z - 8*S.δ^2 - 4*k*exp (-S.L)) a ha ht
    (fun i => y::xs i) hx hk (le_trans (by gcongr; omega) hm) hr
  refine (hl ?_).mono ?_
  · intro Y hY Q I hq hi
    have hu := S.withdraw (B:=B) (f:=fun z => f z - 8*S.δ^2 - mark S.δ I.card)
      a ha ht xs hy hq hm hr
    refine (hu ?_).mono ?_
    · intro Z hZ U J hU hj
      refine (S.coin R (S.ready_mono hi hZ) hj (F U) (hn U) (hc Z (hZ.trans hY) U hU)).mono ?_
      intro z _
      linarith only [he U z]
    intro z _
    linarith
  intro z _
  unfold fee
  linarith

end Session

end LongTails.Proofs.PowerMarginPanel

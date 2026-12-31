import LongTails.Proofs.PowerMarginPanelBill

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

variable {ι : Type} [Fintype ι]

lemma withdraw (a : (Fin k → α) → ι → ℝ) (ha : ∀ z i, 0 ≤ a z i) (ht : ∀ z, ∑ i, a z i = 1)
    (xs : ι → List (Point d)) (hx : ‖x‖ ≤ 1)
    (hk : S.knows X P m) (hm : ((m+3:ℕ):ℝ)*exp (-10*S.L) ≤ S.w.q)
    {r : ℝ} (hr : 1 ≤ r)
    (hc : ∀ Y ⊆ X, ∀ Q J, S.knows Y Q (m+3) → S.Ready Y x J →
      Fund B Y (fun z => f z - r*S.bill Q (a z) xs z - mark S.δ J.card)) :
    Fund B X (fun z => f z - r*S.bill P (a z) (fun i => x::xs i) z - 4*k*exp (-S.L)) := by
  apply S.endpoint hx hk hm (g:=fun Q z => f z - r*S.bill Q (a z) xs z) hc
  intro F e J z _ hf hp he hj q Q
  have hl := S.Lpos
  have hq : q ∈ Set.Icc (0:ℝ) 1 := mark_mem _ _
  have hd : 0 ≤ q*(36*S.L*J.card)+(1-q)*q+38*S.L*(F.card+(e.J.card:ℝ)) := by
    have := hq.1
    have := sub_nonneg.mpr hq.2
    positivity
  have hv :
      mix q (S.bill (store Q x J) (a z) xs z + 36*S.L*J.card)
        (S.bill Q (a z) xs z + q) + 38*S.L*(F.card+(e.J.card:ℝ)) ≤
        S.bill P (a z) (fun i => x::xs i) z :=
    S.bill_step (a z) (ha z) (ht z) xs z hf hp he hj
  unfold mix at hv ⊢
  linarith only [mul_le_mul_of_nonneg_left hv (zero_le_one.trans hr),
    mul_le_mul_of_nonneg_right hr hd]

end Session

end LongTails.Proofs.PowerMarginPanel

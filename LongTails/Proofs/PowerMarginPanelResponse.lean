import LongTails.Proofs.PowerMarginPanelSelect
import LongTails.Proofs.PowerMarginPanelShare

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

omit [NeZero k] [Fintype α] [Nonempty α] in
lemma relax {j : ℕ} (h : S.knows X P m) (hj : m ≤ j) : S.knows X P j := by
  intro a ha b hb i y hy
  exact le_trans (h a ha b hb i y hy) (by gcongr)

lemma respond (p : S.Proposal P x X)
    (h : S.knows X P m) (hm : ((m+2:ℕ):ℝ)*exp (-10*S.L) ≤ S.w.q)
    (hc : ∀ Y ⊆ X, ∀ Q J, S.knows Y Q (m+2) → S.Ready Y x J →
      Fund B Y (fun z => g Q z - mark S.δ J.card)) :
    let q := mark S.δ p.small.card
    let Q := store P x p.big
    Fund B X (fun z => mix q (g (store Q x p.small) z - 36*S.L*p.small.card)
      (g Q z - q) - 36*S.L*p.big.card) := by
  intro q Q
  apply S.disclose h p.first
  intro Y hy hk
  have ht : Fund B Y (fun z => g (store Q x p.small) z - 36*S.L*p.small.card) := by
    apply S.disclose hk p.second
    intro Z hz hh
    have hu := hc Z (hz.trans hy) _ _ hh (p.pay Z (hz.trans hy) _ hm hh)
    simpa only [card_empty,mark,ite_true,sub_zero] using hu
  have hq : q ∈ Set.Icc (0:ℝ) 1 := mark_mem _ _
  rcases hq.2.eq_or_lt with he|he
  · simpa only [he,mix,one_mul,sub_self,zero_mul,add_zero] using ht
  have hr := S.relax hk (Nat.le_succ (m+1))
  exact Fund.random hq ht (hc Y hy _ _ hr (p.pass he Y hy _ hm hr))

end Session

end LongTails.Proofs.PowerMarginPanel

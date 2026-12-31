import LongTails.Proofs.PowerMarginPanelResponse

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

lemma endpoint (hx : ‖x‖ ≤ 1)
    (hk : S.knows X P m) (hm : ((m+3:ℕ):ℝ)*exp (-10*S.L) ≤ S.w.q)
    (hc : ∀ Y ⊆ X, ∀ Q J, S.knows Y Q (m+3) → S.Ready Y x J →
      Fund B Y (fun z => g Q z - mark S.δ J.card))
    (he : ∀ F (e : Entry k d) J z, z ∈ X → F = S.failures P x z → e.P = store P x F →
      e.fits S.L S.wallet.α x (S.raw z) →
      (S.B,S.raw z) ∈ permit S.wallet.D (e.nextMem x) x J S.wallet.r →
      let q := mark S.δ J.card
      let Q := e.nextMem x
      f z ≤ mix q (g (store Q x J) z - 36*S.L*J.card) (g Q z - q) -
        38*S.L*(F.card+(e.J.card:ℝ)) - 4*k*exp (-S.L)) : Fund B X f := by
  refine Fund.alert (S.alarm P x) (by linarith [S.hL] : 1 ≤ S.L)
    (f:=fun z => f z + 2*S.L*(S.failures P x z).card + 4*k*exp (-S.L)) ?_ ?_
  case refine_2 =>
    intro z _
    rw [Fintype.card_fin]
    unfold failures
    linarith
  intro Y hy hh
  obtain ⟨F,hf,hj⟩ : ∃ F, (∀ z ∈ Y, F = S.failures P x z) ∧
      (∀ i ∈ F, 0 < ‖rem P x i‖) := by
    by_cases hu : Y.Nonempty
    · obtain ⟨z,hz⟩ := hu
      refine ⟨S.failures P x z,?_,fun i hi => S.fail_fresh _ _ _ _ hi⟩
      intro a ha
      unfold failures
      exact filter_congr (fun i _ => by rw [hh z hz a ha i])
    exact ⟨∅,fun _ ha => (hu ⟨_,ha⟩).elim,by simp⟩
  have he' : Fund B Y (fun z => f z + 38*S.L*F.card + 4*k*exp (-S.L) -
      36*S.L*F.card) := by
    apply S.disclose (S.knows_mono hk hy) hj
    intro Z hz h
    obtain ⟨p⟩ := S.select hx (fun z hz' => hf z (hz hz')) h (le_trans (by gcongr; omega) hm)
    refine (S.respond (g:=g) p h hm (fun U hu => hc U (hu.trans (hz.trans hy)))).mono ?_
    intro z hz'
    have ht := he F ⟨_,p.big,p.b⟩ p.small z (hy (hz hz')) (hf z (hz hz')) rfl
      (p.valid z hz') (p.can z hz')
    change f z ≤ mix (mark S.δ p.small.card)
      (g (store (store (store P x F) x p.big) x p.small) z - 36*S.L*p.small.card)
      (g (store (store P x F) x p.big) z - mark S.δ p.small.card) -
      38*S.L*(F.card+(p.big.card:ℝ)) - 4*k*exp (-S.L) at ht
    have := S.Lpos
    linarith only [ht,show 0 ≤ S.L*p.big.card by positivity]
  refine he'.mono ?_
  intro z hz
  rw [←hf z hz]
  linarith

end Session

end LongTails.Proofs.PowerMarginPanel

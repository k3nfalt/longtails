import LongTails.Proofs.PowerMarginPanelProposal

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ} {α : Type}

open PowerMarginOrbit DuelingBinaryTesting

namespace Session

variable [NeZero k] (S : Session k d α)
    {P : Memory k d} {x : Point d} {X : Set (Fin k → α)}
    {F : Finset (Fin k)} {m : ℕ}

lemma select (hx : ‖x‖ ≤ 1)
    (hf : ∀ z ∈ X, F = S.failures P x z)
    (hk : S.knows X (store P x F) m)
    (hm : m*exp (-10*S.L) ≤ S.w.q) :
    Nonempty (S.Proposal (store P x F) x X) := by
  let Q := store P x F
  have he : ∃ H, ∀ z ∈ X, S.w.Alike Q x (S.raw z) H := by
    by_cases h : X.Nonempty
    · obtain ⟨z,hz⟩ := h
      exact ⟨S.raw z,fun a ha => (hk a ha z hz).alike (by positivity) hm hx⟩
    exact ⟨0,fun z hz => (h ⟨z,hz⟩).elim⟩
  obtain ⟨H,hh⟩ := he
  let u := S.w.view Q x S.A H (S.σ*S.L^2) 2
  let v := S.w.view Q x S.B H (S.s*S.L^2) 7
  by_cases hv : S.L^8 ≤ v.ties.card
  · apply S.large_bid hx hv _ (fun _ h => h)
    intro z hz
    exact Width.accurate (S.clear P x z (hf z hz)).2 (hh z hz) (S.hu z) (by norm_num)
  apply S.small_bid (v:=u) hx _ (fun _ h => h)
  · intro z hz
    obtain ⟨ha,hb⟩ := S.clear P x z (hf z hz)
    obtain ⟨h₁,h₂⟩ := Width.nested
      (mul_le_mul_of_nonneg_right S.hs (sq_nonneg S.L)) hb ha (hh z hz)
    have h₂' : ((S.w.view Q x S.B (S.raw z) (S.s*S.L^2) 5).ties.card:ℝ) ≤ S.L^8 :=
      le_trans (by exact_mod_cast card_le_card (View.subset h₂)) (le_of_not_ge hv)
    change u.ties ⊆ S.w.allowed Q x S.B (S.raw z) (S.s*S.L^2) 5 S.L
    simp only [Width.allowed,ite_eq_left h₂']
    exact View.subset h₁
  intro z hz
  exact Width.accurate (S.clear P x z (hf z hz)).1 (hh z hz) (S.hu z) (by norm_num)

end Session

end LongTails.Proofs.PowerMarginPanel

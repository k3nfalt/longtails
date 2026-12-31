import LongTails.Proofs.PowerMarginPanelSession

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ} {α : Type}

open PowerMarginOrbit DuelingBinaryTesting

namespace Session

variable [NeZero k] (S : Session k d α) {P : Memory k d} {X Y : Set (Fin k → α)}
  {m : ℕ} {x : Point d} {J : Finset (Fin k)} {a : ℝ} {v : View k}

def Ready (X : Set (Fin k → α)) (x : Point d) (J : Finset (Fin k)) :=
  mark S.δ J.card < 1 ∧
  ∃ (b : ℝ) (g : (Fin k → α) → ℝ),
    (∀ z, |g z - b| ≤ 14*(S.σ*S.L^2)) ∧
    (∀ z z', (∀ i ∈ J, z i = z' i) → g z = g z') ∧
    ∀ z ∈ X, |g z - peak x (S.raw z)| ≤ 5*S.w.u

lemma ready_mono (h : S.Ready X x J) (he : Y ⊆ X) : S.Ready Y x J := by
  obtain ⟨hm,b,g,hb,hg,ht⟩ := h
  exact ⟨hm,b,g,hb,hg,fun z hz => ht z (he hz)⟩

lemma is_ready (hx : ‖x‖ ≤ 1)
    (h : ∀ z ∈ X, Accurate P x (S.raw z) S.w.u (S.σ*S.L^2) v)
    (hm : mark S.δ v.ties.card < 1) :
    S.Ready X x v.ties := by
  let r := 14*(S.σ*S.L^2)
  let g (z : Fin k → α) := read v.ties v.floorVal x (S.raw z)
  have hr : 0 ≤ r := by unfold r; have := S.hσ; positivity
  refine ⟨hm,v.floorVal,fun z => cap v.floorVal r (g z),fun _ => cap_close hr,?_,?_⟩
  · intro z z' he
    suffices g z = g z' from congrArg (cap v.floorVal r) this
    unfold g read
    apply congrArg (univ.sup' univ_nonempty)
    funext i
    by_cases hi : i ∈ v.ties
    · simp only [hi,ite_true,embed_inner,raw_row,he i hi]
    rw [ite_eq_right hi,ite_eq_right hi]
  intro z hz
  dsimp only [g,r]
  rw [cap_eq ((h z hz).near_base hx (by have := S.hσ; positivity))]
  exact ((h z hz).read_error S.upos.le).trans (by linarith [S.upos])

lemma is_fixed (hx : ‖x‖ ≤ 1)
    (h : ∀ z ∈ X, Accurate P x (S.raw z) S.w.u a v)
    {Q : Memory k d} (hp : store P x v.ties ≤ Q) (hh : S.knows X Q m)
    (hm : m*exp (-10*S.L) ≤ S.w.q) :
    S.Ready X x ∅ := by
  suffices ∃ b : ℝ, ∀ z ∈ X, |b-peak x (S.raw z)| ≤ 5*S.w.u by
    obtain ⟨b,hb⟩ := this
    exact ⟨by simp [mark],b,fun _ => b,fun _ => by
      have := S.hσ
      rw [sub_self,abs_zero]
      positivity,fun _ _ _ => rfl,hb⟩
  by_cases he : X.Nonempty
  case neg => exact ⟨0,fun z hz => (he ⟨z,hz⟩).elim⟩
  obtain ⟨z,hz⟩ := he
  refine ⟨read v.ties v.floorVal x (S.raw z), fun y hy => ?_⟩
  have ht (i) (hi : i ∈ v.ties) :
      |⟪embed i x,S.raw z⟫-⟪embed i x,S.raw y⟫| ≤ S.w.q := by
    rw [embed_inner,embed_inner,←inner_sub_right]
    exact (hh z hz y hy i x (hp i (revealed _ _ _ hi))).trans
      ((mul_le_of_le_one_right (by positivity) hx).trans hm)
  have hb := (abs_sub_le _ _ _).trans (add_le_add
    (roof_lip (b:=v.floorVal) S.w.pos.le ht) ((h y hy).read_error S.upos.le))
  exact hb.trans (by linarith [S.w.slack,S.w.pos])

end Session

end LongTails.Proofs.PowerMarginPanel

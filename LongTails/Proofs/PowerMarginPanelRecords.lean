import LongTails.Proofs.PowerMarginPanelEntry

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginErosion

variable {T : Type} [Fintype T] [LinearOrder T] {L α : ℝ}
    {e : T → Entry k d} {x : T → Point d} {G : Grid k d}

lemma record_event (hL : 1 ≤ L) (ha : exp (-(2*L)) ≤ α)
    (hx : ∀ t, ‖x t‖ ≤ 1)
    (hf : ∀ t, (e t).fits L α (x t) G)
    (hp : ∀ t u, t < u → (e t).nextMem (x t) ≤ (e u).P) :
    G ∈ admitted α x (fun t => (e t).slot L) := by
  let y (t : T) := line ((e t).slot L) (x t)
  have h (t) (i) (hi : i ∈ (e t).J) : y t = x t := (e t).same L i hi
  have ho : Ordered (fun t => (e t).P) y (fun t => (e t).J) := by
    constructor
    · intro t i hi
      rw [h t i hi]
      have ht := ((e t).high hL ha (hf t) i hi).1
      by_contra! hh
      linarith [mul_nonpos_of_nonpos_of_nonneg hh (exp_pos (8*L)).le]
    intro t u htu i hi
    rw [h t i hi]
    exact hp t u htu i (revealed _ _ _ hi)
  have hy (t) : ‖y t‖ ≤ 1 := by
    unfold y
    cases (e t).slot L <;> simp [line,hx t]
  refine ho.event hy ?_ (fun t => (e t).low hL (hf t)) ?_ (le_trans (exp_pos _).le ha)
  · simp [totalRows,Entry.cardinal]
  intro t i hi
  rw [h t i hi]
  exact (e t).high hL ha (hf t) i hi

lemma record_bound (hL : 2^10 ≤ L) (ha : exp (-(2*L)) ≤ α)
    (hx : ∀ t, ‖x t‖ ≤ 1)
    (hf : ∀ t, (e t).fits L α (x t) G)
    (hp : ∀ t u, t < u → (e t).nextMem (x t) ≤ (e u).P) :
    (∑ t, ((e t).J.card:ℝ)) ≤ 2^21*(8*L)^2*log (bank L α x G) := by
  have he := cover_all x (record_event (by linarith) ha hx hf hp)
  have ht := sum_le_sum (s:=univ) fun t _ => (e t).cheap hL (hf t)
  simp only [totalRows,toll,Entry.cardinal] at he
  rw [←sum_mul] at ht
  have hl : 0 < L := by linarith
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)] at he
  linarith

end LongTails.Proofs.PowerMarginPanel

import LongTails.Proofs.PowerMarginPanelContacts
import LongTails.Proofs.PowerMarginErosionEvent

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginErosion

variable {T : Type} [Fintype T] [LinearOrder T]
  {P : T → Memory k d} {x : T → Point d} {J : T → Finset (Fin k)}
  {L α m : ℝ} {b : T → ℝ} {G : Grid k d}

lemma Ordered.event (h : Ordered P x J)
    (hx : ∀ t, ‖x t‖ ≤ 1) (hm : m ≤ ∑ t, ((J t).card : ℝ))
    (ht : ∀ t i, i ∉ J t → ⟪x t,G i⟫ ≤ b t)
    (hs : ∀ t i, i ∈ J t → 32 ≤ ‖rem (P t) (x t) i‖*exp L ∧
      |⟪x t,G i⟫-b t| ≤ α*‖rem (P t) (x t) i‖) (ha : 0 ≤ α) :
    Event L (17*α) m (normal x) (fun p => b p.1) G := by
  refine ⟨picks J,mult P x,by simpa [picks_card] using hm,h.pivots,?_,?_⟩
  · rintro ⟨t,i⟩ hi
    simp only [normal,embed_inner]
    exact ht t i (fun hj => hi (mem_filter.mpr ⟨mem_univ _,hj⟩))
  rintro ⟨t,i⟩ hi
  have hj : i ∈ J t := (mem_filter.mp hi).2
  obtain ⟨h₁,h₂⟩ := hs t i hj
  obtain ⟨h₃,h₄,_,h₅⟩ := mult_size (h.fresh t i hj) ((rem_norm _ _ _).trans (hx t)) h₁
  refine ⟨h₃,h₄,?_⟩
  simp only [normal,embed_inner,mult]
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₅ ha]

omit [LinearOrder T] in
lemma crowded (hL : 1 ≤ L) (hn : (Fintype.card T:ℝ)*k ≤ exp L)
    (hα : 2*(17*α) ∈ Set.Icc (exp (-L)) ((2:ℝ)^(-24:ℤ)))
    (hx : ∀ t, ‖x t‖ ≤ 1) (b : T → ℝ) (y : Grid k d) {v : ℝ} (hv : 1/2 ≤ v) :
    (stdGaussian (Grid k d)).real
      {Z | Event L (17*α) m (normal x) (fun p => b p.1) (y+v • Z)} ≤
      exp (2^36*((k:ℝ)*d+1)*L*α-m/(2^20*L^2)) := by
  have he : (Fintype.card (T × Fin k):ℝ) ≤ exp L := by simpa using hn
  have ha : ∀ p : T × Fin k, ‖normal x p‖ ≤ 1 := fun p => by rw [normal,embed_norm]; exact hx p.1
  refine (event_bound hL he hα ha (fun p => b p.1) y hv).trans ?_
  rw [size,Nat.cast_mul,exp_le_exp]
  have hl : 0 < L := by linarith
  have hp : 0 < α := by linarith only [hα.1,exp_pos (-L)]
  linarith only [show 0 ≤ ((k:ℝ)*d+1)*L*α by positivity]

end LongTails.Proofs.PowerMarginPanel

import LongTails.Proofs.PowerMarginPanelAccurate
import LongTails.Proofs.PowerMarginPanelRead
import LongTails.Proofs.PowerMarginPanelEntry

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

namespace Accurate

variable [NeZero k] {P : Memory k d} {x : Point d} {G H : Grid k d} {u a L : ℝ} {v : View k}
    (h : Accurate P x G u a v)
include h

lemma base_le (hu : 0 ≤ u) : v.floorVal ≤ peak x G + 4*u := by
  refine sup'_le _ _ fun i _ => ?_
  have he : ⟪embed i x,G⟫ ≤ peak x G := le_sup' (fun j => ⟪embed j x,G⟫) (mem_univ i)
  by_cases hi : v.ready i
  · exact (h.live i hi).2.1.trans (he.trans (le_add_of_nonneg_right (by positivity)))
  exact (h.stale i hi).2.trans (add_le_add he le_rfl)

lemma read_error (hu : 0 ≤ u) : |read v.ties v.floorVal x G-peak x G| ≤ 4*u := by
  have hm : peak x G ≤ read v.ties v.floorVal x G := by
    refine sup'_le _ _ fun i _ => ?_
    by_cases hi : i ∈ v.ties
    · exact roof_live _ hi
    exact (h.others i hi).trans (roof_base _ _ _ _)
  rw [abs_of_nonneg (sub_nonneg.mpr hm),sub_le_iff_le_add,add_comm]
  apply roof_le (h.base_le hu)
  intro i _
  exact le_add_of_le_of_nonneg (le_sup' (fun j => ⟪embed j x,G⟫) (mem_univ i)) (by positivity)

lemma near_base (hx : ‖x‖ ≤ 1) (ha : 0 ≤ a) :
    |read v.ties v.floorVal x G-v.floorVal| ≤ 14*a := by
  rw [abs_of_nonneg (sub_nonneg.mpr (roof_base _ _ _ _)),sub_le_iff_le_add]
  apply roof_le (le_add_of_nonneg_left (by positivity))
  intro i hi
  refine sub_le_iff_le_add.mp ?_
  exact (le_abs_self _).trans ((h.close i hi).trans
    (mul_le_of_le_one_right (by positivity) ((rem_norm _ _ _).trans hx)))

lemma certify (hx : ‖x‖ ≤ 1) (hu : 0 ≤ u) (ha : 0 ≤ a)
    (hg : ‖G‖ + 4*u + 14*a ≤ exp (2*L))
    (hf : ∀ i, v.ready i → 32 ≤ ‖rem P x i‖*exp (8*L))
    (hv : L^8 ≤ v.ties.card) :
    (Entry.mk P v.ties v.floorVal).fits L (28*a) x G := by
  refine Or.inr ⟨hv,?_,?_,?_⟩
  · have hl := abs_le.mp (peak_lim hx G)
    have hh := abs_le.mp (h.read_error hu)
    have he := abs_le.mp (h.near_base hx ha)
    dsimp only
    rw [abs_le]
    constructor <;> linarith
  · intro i hi
    simpa only [embed_inner] using h.others i hi
  intro i hi
  refine ⟨hf i (((v.mem i).mp hi).1),?_⟩
  rw [show 28*a/2=14*a by ring]
  simpa only [embed_inner] using h.close i hi

end Accurate

end LongTails.Proofs.PowerMarginPanel

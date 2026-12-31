import LongTails.Proofs.PowerMarginPanelSight

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

noncomputable def cap (b r y : ℝ) := min (b+r) (max (b-r) y)

lemma cap_close {b r y : ℝ} (h : 0 ≤ r) : |cap b r y - b| ≤ r := by
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,cap]
  exact ⟨le_min (by linarith) (le_max_of_le_left (by linarith)),
    min_le_of_left_le (by linarith)⟩

lemma cap_eq {b r y : ℝ} (h : |y-b| ≤ r) : cap b r y = y := by
  rw [abs_le] at h
  rw [cap,max_eq_right (by linarith),min_eq_right (by linarith)]

variable [NeZero k]

noncomputable def peak (x : Point d) (G : Grid k d) :=
  univ.sup' univ_nonempty fun i => ⟪embed i x,G⟫

noncomputable def read (J : Finset (Fin k)) (b : ℝ) (x : Point d) (G : Grid k d) :=
  univ.sup' univ_nonempty fun i => if i ∈ J then max b ⟪embed i x,G⟫ else b

variable {x : Point d} {G H : Grid k d} {b r : ℝ} {J : Finset (Fin k)}

lemma roof_base (J : Finset (Fin k)) (b : ℝ) (x : Point d) (G : Grid k d) :
    b ≤ read J b x G := by
  refine le_trans ?_ (le_sup' _ (mem_univ (0:Fin k)))
  split
  · exact le_max_left _ _
  exact le_rfl

lemma roof_live (i) (hi : i ∈ J) : ⟪embed i x,G⟫ ≤ read J b x G := by
  unfold read
  refine le_trans ?_ (le_sup' _ (mem_univ i))
  rw [ite_eq_left hi]
  exact le_max_right _ _

lemma roof_le {u : ℝ} (hb : b ≤ u) (h : ∀ i ∈ J, ⟪embed i x,G⟫ ≤ u) :
    read J b x G ≤ u := by
  refine sup'_le _ _ (fun i _ => ?_)
  split
  · next hi => exact max_le hb (h i hi)
  exact hb

lemma roof_lip (hr : 0 ≤ r) (h : ∀ i ∈ J, |⟪embed i x,G⟫-⟪embed i x,H⟫| ≤ r) :
    |read J b x G-read J b x H| ≤ r := by
  have f {U V : Grid k d} (he : ∀ i ∈ J, ⟪embed i x,U⟫ - ⟪embed i x,V⟫ ≤ r) :
      read J b x U ≤ read J b x V + r := by
    apply roof_le ((roof_base _ _ _ _).trans (le_add_of_nonneg_right hr))
    intro i hi
    linarith [he i hi,roof_live (x:=x) (G:=V) (b:=b) i hi]
  have h₁ := f (U:=G) (V:=H) (fun i hi => (abs_le.mp (h i hi)).2)
  have h₂ := f (U:=H) (V:=G) (fun i hi => by linarith [(abs_le.mp (h i hi)).1])
  rw [abs_le]
  constructor <;> linarith

lemma peak_lim (hx : ‖x‖ ≤ 1) (G : Grid k d) : |peak x G| ≤ ‖G‖ := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' (show (univ : Finset (Fin k)).Nonempty from univ_nonempty)
    (fun i => ⟪embed i x,G⟫)
  rw [peak,hi]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [embed_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

end LongTails.Proofs.PowerMarginPanel

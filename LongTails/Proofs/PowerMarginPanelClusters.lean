import LongTails.Proofs.PowerMarginPanelPast

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginWindows PowerMarginErosion

variable (D : Decoder k d) (P : Memory k d) (x : Point d) (J : Finset (Fin k))
    (B y : Grid k d) {v r : ℝ}

def visit (s : Set (Grid k d × Grid k d)) (v : ℝ) :=
  {Z : Grid k d | (B,y+v • Z) ∈ s}

lemma visit_meas {s : Set (Grid k d × Grid k d)} (hs : MeasurableSet s) :
    MeasurableSet (visit B y s v) := hs.preimage (show
      Measurable (fun Z : Grid k d => (B,y+v • Z)) from by fun_prop)

lemma visited {f : Grid k d → ℝ} (hf : Past P f) :
    Past (store P x J) ((visit B y (permit D P x J r) v).indicator f) := by
  classical
  intro G H h
  have h' := permit_known D P x J r B _ _ (agree_shift _ h y v)
  have he := hf G H (fun i w hw => h i w (retained P x J i hw))
  simp only [Set.indicator,visit,Set.mem_ofPred_eq,he]
  exact if_congr h' rfl rfl

lemma price_visit {f : Grid k d → ℝ} (hf : Light f) (hp : Past P f)
    (hr : 0 < r) (hv : 0 < v) :
    (∫ Z in visit B y (permit D P x J r) v, f Z ∂stdGaussian (Grid k d)) ≤
      (2*(2*r/v))^(J.card-1) *
      (∫ Z in visit B y (pool D P x J) v, f Z ∂stdGaussian (Grid k d)) := by
  let A := visit B y (pool D P x J) v
  let C := visit B y (permit D P x J r) v
  have ha : MeasurableSet A := visit_meas _ _ (pool_meas _ _ _ _)
  have hs : C ⊆ A := fun _ h => h.1
  by_cases hJ : J.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hJ]
    simp [visit,pool,permit,cluster]
  obtain ⟨j,hj,hm⟩ := exists_min_image J (fun i => ‖rem P x i‖) hJ
  by_cases hA : A.Nonempty
  case neg =>
    have he : C = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun Z h => hA ⟨Z,hs h⟩)
    change (∫ Z in C, f Z ∂_) ≤ _ * (∫ Z in A, f Z ∂_)
    rw [he,Set.not_nonempty_iff_eq_empty.mp hA]
    simp
  obtain ⟨Z,hZ⟩ := hA
  have hfresh (i) (hi : i ∈ J.erase j) : 0 < ‖rem P x i‖ :=
    D.fresh _ _ B (y+v • Z) i (hZ (mem_of_mem_erase hi))
  have he (i : Fin k) (_ : i ∈ J.erase j) (Z W : Grid k d) :
      A.indicator f (redraw (test P x i) (Z,W)) = A.indicator f Z := by
    have h := agree_move P x i Z W
    have ht := D.known _ x B _ _ (agree_shift _ h y v)
    simp only [A,visit,pool,Set.indicator,Set.mem_ofPred_eq,ht,hp _ _ h]
  have hb := grouped_cost y (mask hf ha) (by positivity : 0 < 2*r) hv
    (notMem_erase j J) hfresh he
  rw [setIntegral_indicator ha,integral_indicator ha,card_erase_of_mem hj] at hb
  refine le_trans ?_ hb
  refine setIntegral_mono_set (hf.integrable.integrableOn) (ae_of_all _ hf.pos) ?_
  apply Filter.Eventually.of_forall
  intro G hG
  refine ⟨?_,hs hG⟩
  intro i hi
  have hi' := mem_of_mem_erase hi
  have hc : y+v • G ∈ cluster P x J r := hG.2
  exact (hc i hi' j hj).trans (by nlinarith [mul_le_mul_of_nonneg_left (hm i hi') hr.le])

end LongTails.Proofs.PowerMarginPanel

import LongTails.Proofs.PowerMarginPanelTests

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginWindows PowerMarginErosion

noncomputable def score (y : Grid k d) (v : ℝ) (x : Point d) (i : Fin k) (Z : Grid k d) :=
  ⟪embed i x, y+v • Z⟫

variable (y : Grid k d) (v : ℝ) (P : Memory k d) (x : Point d) (i : Fin k)

lemma score_meas : Measurable (score y v x i) := by unfold score; fun_prop

lemma score_same {j : Fin k} (hj : i ≠ j) (Z W : Grid k d) :
    score y v x j (redraw (test P x i) (Z,W)) = score y v x j Z := by
  have he : ⟪embed j x,test P x i⟫ = 0 := by
    rw [real_inner_comm,test,embed_inner,part,ite_eq_right hj,inner_zero_right]
  unfold score
  rw [inner_add_right,real_inner_smul_right,redraw,inner_add_right,real_inner_smul_right,
    he,mul_zero,add_zero,inner_add_right,real_inner_smul_right]

lemma score_move (Z W : Grid k d) :
    score y v x i (redraw (test P x i) (Z,W)) = score y v x i Z +
      (v*‖rem P x i‖)*(⟪test P x i,W⟫-⟪test P x i,Z⟫) := by
  have he : ⟪embed i x,test P x i⟫ = ‖rem P x i‖ := (real_inner_comm _ _).trans (tested _ _ _)
  unfold score
  simp only [inner_add_right,real_inner_smul_right,redraw,he]
  ring

def near (r : ℝ) (j : Fin k) :=
  {Z : Grid k d | |score y v x i Z-score y v x j Z| ≤ r*‖rem P x i‖}

lemma near_meas (r : ℝ) (j : Fin k) : MeasurableSet (near y v P x i r j) :=
  measurableSet_le (by unfold score; fun_prop) measurable_const

variable {v i}

lemma near_chance {r : ℝ} (hr : 0 < r) (hv : 0 < v) {j : Fin k} (hj : i ≠ j)
    (hi : 0 < ‖rem P x i‖) (Z : Grid k d) :
    (stdGaussian (Grid k d)).real
      {W | redraw (test P x i) (Z,W) ∈ near y v P x i r j} ≤ 2*(r/v) := by
  let b := (score y v x i Z-score y v x j Z)/(v*‖rem P x i‖)-⟪test P x i,Z⟫
  refine le_trans (measureReal_mono ?_) (interval (norm_test P x i hi) (div_pos hr hv) b)
  intro W hw
  simp only [Set.mem_ofPred_eq,near,score_move,score_same y v P x _ hj] at hw
  change |b+⟪test P x i,W⟫| ≤ r/v
  apply le_of_mul_le_mul_left _ (mul_pos hv hi)
  rw [←abs_of_pos (mul_pos hv hi),←abs_mul,abs_of_pos (mul_pos hv hi)]
  unfold b
  rw [mul_add,mul_sub,mul_div_cancel₀ _ (mul_pos hv hi).ne',mul_assoc v _ (r/v)]
  rw [show v*(‖rem P x i‖*(r/v))=r*‖rem P x i‖ by field_simp]
  convert hw using 2
  ring

variable (v)

def grouped (r : ℝ) (j : Fin k) (J : Finset (Fin k)) :=
  {Z : Grid k d | ∀ i ∈ J, Z ∈ near y v P x i r j}

variable {v P x} {J : Finset (Fin k)} {j : Fin k} {r : ℝ}

lemma grouped_meas : MeasurableSet (grouped y v P x r j J) := by
  simp only [grouped,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => near_meas _ _ _ _ _ _ _

lemma grouped_cost {f : Grid k d → ℝ} (hf : Light f) (hr : 0 < r) (hv : 0 < v)
    (hj : j ∉ J) (hJ : ∀ i ∈ J, 0 < ‖rem P x i‖)
    (he : ∀ i ∈ J, ∀ Z W, f (redraw (test P x i) (Z,W)) = f Z) :
    (∫ Z in grouped y v P x r j J, f Z ∂stdGaussian (Grid k d)) ≤
      (2*(r/v))^J.card * ∫ Z, f Z ∂stdGaussian (Grid k d) := by
  induction J using Finset.induction_on with
  | empty => simp [grouped]
  | @insert i J hi ih =>
    have hij : i ≠ j := by rintro rfl; exact hj (mem_insert_self _ _)
    have h₁ := hJ i (mem_insert_self _ _)
    let T := grouped y v P x r j J
    have hT : MeasurableSet T := grouped_meas _
    have ht (Z W : Grid k d) : redraw (test P x i) (Z,W) ∈ T ↔ Z ∈ T := by
      exact forall_congr' fun a => forall_congr' fun ha => by
        have hia : i ≠ a := by rintro rfl; contradiction
        simp only [near,Set.mem_ofPred_eq,score_same y v P x _ hia,score_same y v P x _ hij]
    have h' (Z W) :
        T.indicator f (redraw (test P x i) (Z,W)) = T.indicator f Z := by
      by_cases hZ : Z ∈ T
      · rw [Set.indicator_of_mem ((ht Z W).mpr hZ),Set.indicator_of_mem hZ,he i (mem_insert_self _ _)]
      rw [Set.indicator_of_notMem (mt (ht Z W).mp hZ),Set.indicator_of_notMem hZ]
    have h := keep (mask hf hT) (near_meas y v P x i r j) (norm_test _ _ _ h₁)
      h' (near_chance y P x hr hv hij h₁)
    rw [setIntegral_indicator hT,integral_indicator hT] at h
    have he' : grouped y v P x r j (insert i J) = near y v P x i r j ∩ T := by
      ext Z
      simp [T,grouped]
    rw [he',card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (ih (fun h => hj (mem_insert_of_mem h))
      (fun a ha => hJ a (mem_insert_of_mem ha)) (fun a ha => he a (mem_insert_of_mem ha)))
      (by positivity))

end LongTails.Proofs.PowerMarginPanel

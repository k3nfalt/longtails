import LongTails.Proofs.PowerMarginPanelClose

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginWindows PowerMarginErosion

def agree (P : Memory k d) (G H : Grid k d) :=
  ∀ i, ∀ w ∈ P i, ⟪embed i w,G⟫ = ⟪embed i w,H⟫

def Past (P : Memory k d) (f : Grid k d → ℝ) :=
  ∀ G H, agree P G H → f G = f H

structure Decoder (k d : ℕ) where
  find : Memory k d → Point d → Grid k d → Grid k d → Finset (Fin k)
  known : ∀ P x B G H, agree P G H → find P x B G = find P x B H
  obs : ∀ P x i, MeasurableSet {p : Grid k d × Grid k d | i ∈ find P x p.1 p.2}
  fresh : ∀ P x B G i, i ∈ find P x B G → 0 < ‖rem P x i‖

variable (D : Decoder k d) (P : Memory k d) (x : Point d) (J : Finset (Fin k))

lemma agree_move (i : Fin k) (Z W : Grid k d) :
    agree P (redraw (test P x i) (Z,W)) Z := by
  intro j w hw
  have he : ⟪embed j w,test P x i⟫ = 0 := by
    rw [real_inner_comm,test,embed_inner,part]
    split
    · subst j
      exact orth P x i hw
    rw [inner_zero_right]
  rw [redraw,inner_add_right,real_inner_smul_right,he,mul_zero,add_zero]

lemma agree_shift {G H : Grid k d} (h : agree P G H) (y : Grid k d) (v : ℝ) :
    agree P (y+v • G) (y+v • H) := by
  intro i w hw
  rw [inner_add_right,real_inner_smul_right,inner_add_right,real_inner_smul_right,h i w hw]

def pool := {p : Grid k d × Grid k d | J ⊆ D.find P x p.1 p.2}

lemma pool_meas : MeasurableSet (pool D P x J) := by
  have he : pool D P x J = {p : Grid k d × Grid k d | ∀ i ∈ J, i ∈ D.find P x p.1 p.2} := by
    ext
    simp [pool,Finset.subset_iff]
  rw [he]
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => D.obs _ _ _

def cluster (r : ℝ) :=
  {G : Grid k d | ∀ i ∈ J, ∀ j ∈ J,
    |⟪embed i x,G⟫-⟪embed j x,G⟫| ≤ r*(‖rem P x i‖+‖rem P x j‖)}

lemma cluster_meas (r : ℝ) : MeasurableSet (cluster P x J r) := by
  simp only [cluster,Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (by fun_prop) measurable_const

def permit (r : ℝ) := pool D P x J ∩ Prod.snd ⁻¹' cluster P x J r

lemma permit_meas (r : ℝ) : MeasurableSet (permit D P x J r) :=
  (pool_meas _ _ _ _).inter ((cluster_meas _ _ _ _).preimage measurable_snd)

lemma permit_known (r : ℝ) (B G H : Grid k d) (h : agree (store P x J) G H) :
    (B,G) ∈ permit D P x J r ↔ (B,H) ∈ permit D P x J r := by
  have he := D.known P x B G H (fun i w hw => h i w (retained P x J i hw))
  simp only [permit,Set.mem_inter_iff,pool,Set.mem_ofPred_eq,Set.mem_preimage,he,cluster]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun j => forall_congr' fun hj => ?_
  rw [h i x (revealed _ _ _ hi),h j x (revealed _ _ _ hj)]

end LongTails.Proofs.PowerMarginPanel

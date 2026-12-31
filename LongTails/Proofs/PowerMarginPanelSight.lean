import LongTails.Proofs.PowerMarginPanelPast

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

structure View (k : ℕ) where
  ready : Fin k → Prop
  left : Fin k → ℝ
  right : Fin k → ℝ

namespace View

variable (v : View k)

noncomputable def ties : Finset (Fin k) := by
  classical
  exact univ.filter fun i => v.ready i ∧ ∀ j, v.left j ≤ v.right i

lemma mem (i : Fin k) : i ∈ v.ties ↔ v.ready i ∧ ∀ j, v.left j ≤ v.right i := by
  classical
  simp [ties]

def Covers (u : View k) :=
  ∀ i, (u.ready i → v.ready i) ∧ v.left i ≤ u.left i ∧ u.right i ≤ v.right i

lemma subset {v u : View k} (h : v.Covers u) : u.ties ⊆ v.ties := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := (u.mem i).mp hi
  exact (v.mem i).mpr ⟨(h i).1 h₁,fun j =>
    (h j).2.1.trans ((h₂ j).trans (h i).2.2)⟩

variable [NeZero k]

noncomputable def floorVal := univ.sup' univ_nonempty v.left

lemma low (i : Fin k) : v.left i ≤ v.floorVal := le_sup' v.left (mem_univ _)

lemma high {i : Fin k} (hi : i ∈ v.ties) : v.floorVal ≤ v.right i :=
  sup'_le _ _ fun j _ => ((v.mem i).mp hi).2 j

lemma rejected {i : Fin k} (h : v.ready i) (hi : i ∉ v.ties) :
    v.right i ≤ v.floorVal := by
  by_contra! ht
  exact hi ((v.mem i).mpr ⟨h,fun j => (v.low j).trans ht.le⟩)

end View

structure Width where
  τ : ℝ
  q : ℝ
  u : ℝ
  fresh : 0 < τ
  pos : 0 < q
  slack : 10*q ≤ u

namespace Width

variable (w : Width) (P : Memory k d) (x : Point d)
    (B G : Grid k d) (i : Fin k)

def active := w.τ ≤ ‖rem P x i‖

noncomputable def prior := ⟪embed i (x - rem P x i),G⟫

noncomputable def center : ℝ := by
  classical
  exact prior P x G i +
    if w.active P x i then ⟪embed i (rem P x i),B⟫ else 2*w.u

noncomputable def width (a : ℝ) : ℝ := by
  classical
  exact if w.active P x i then a*‖rem P x i‖ else w.q

noncomputable def view (a c : ℝ) : View k where
  ready := w.active P x
  left j := w.center P x B G j - c*w.width P x j a
  right j := w.center P x B G j + c*w.width P x j a

lemma center_meas :
    Measurable (fun p : Grid k d × Grid k d => w.center P x p.1 p.2 i) := by
  by_cases h : w.active P x i <;> simp only [center,prior,h,ite_true,ite_false] <;> fun_prop

lemma view_obs (a c : ℝ) :
    MeasurableSet {p : Grid k d × Grid k d | i ∈ (w.view P x p.1 p.2 a c).ties} := by
  simp only [View.mem,Set.ofPred_and,Set.ofPred_forall]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun j => ?_)
  exact measurableSet_le ((w.center_meas P x j).sub_const _) ((w.center_meas P x i).add_const _)

lemma view_known {G H : Grid k d} (h : agree P G H) (a c : ℝ) :
    w.view P x B G a c = w.view P x B H a c := by
  have he : w.center P x B G = w.center P x B H := by
    funext j
    rw [center,center,prior,prior,h j _ (rem_split P x j)]
  simp only [view,he]

end Width

end LongTails.Proofs.PowerMarginPanel

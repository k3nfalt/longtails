import LongTails.Proofs.PowerMarginPanelMany
import LongTails.Proofs.PowerMarginPanelCodes
import LongTails.Proofs.PowerMarginPanelParts

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginErosion

abbrev Slot (L : ℝ) (k : ℕ) := Option (Fin (digits L) × Fin (k+1))

variable {T : Type} [Fintype T] {L α : ℝ}

noncomputable def line (c : Slot L k) (x : Point d) :=
  match c with
  | none => (0 : Point d)
  | some _ => x

noncomputable def level (c : Slot L k) :=
  match c with
  | none => (0 : ℝ)
  | some i => value L i.1

noncomputable def sizeOfSlot (c : Slot L k) :=
  match c with
  | none => (0 : ℝ)
  | some i => (i.2.val:ℝ)

noncomputable def totalRows (c : T → Slot L k) := ∑ t, sizeOfSlot (c t)

noncomputable def toll (c : T → Slot L k) := ∑ t, fee L (c t)

def admitted (α : ℝ) (x : T → Point d) (c : T → Slot L k) :=
  {G : Grid k d | Event (8*L) (17*α) (totalRows c)
    (normal (fun t => line (c t) (x t))) (fun p => level (c p.1)) G}

noncomputable def credit (α : ℝ) (x : T → Point d) (c : T → Slot L k) :=
  (admitted α x c).indicator (fun _ => exp (totalRows c/(2^20*(8*L)^2)-toll c))

lemma credit_light (x : T → Point d) (c : T → Slot L k) :
    Light (credit α x c) :=
  mask ⟨measurable_const,fun _ => (exp_pos _).le,_,fun _ => le_rfl⟩ (event_meas measurable_id)

lemma credit_integral (hL : 1 ≤ L) (hn : (Fintype.card T:ℝ)*k ≤ exp (8*L))
    (ha : 2*(17*α) ∈ Set.Icc (exp (-(8*L))) ((2:ℝ)^(-24:ℤ)))
    {x : T → Point d} (hx : ∀ t, ‖x t‖ ≤ 1) (y : Grid k d) {v : ℝ} (hv : 1/2 ≤ v)
    (c : T → Slot L k) :
    (∫ Z, credit α x c (y+v • Z) ∂stdGaussian (Grid k d)) ≤
      exp (-toll c) * exp (2^36*((k:ℝ)*d+1)*(8*L)*α) := by
  have hs : MeasurableSet {Z | y+v • Z ∈ admitted α x c} :=
    event_meas (by fun_prop : Measurable (fun Z : Grid k d => y+v • Z))
  have hu (t) : ‖line (c t) (x t)‖ ≤ 1 := by cases c t <;> simp [line,hx t]
  let b := totalRows c/(2^20*(8*L)^2)-toll c
  let A := {Z | y+v • Z ∈ admitted α x c}
  have he (Z) : credit α x c (y+v • Z) = A.indicator (fun _ => exp b) Z := by
    by_cases h : Z ∈ A
    · rw [credit,Set.indicator_of_mem (show y+v • Z ∈ admitted α x c from h),Set.indicator_of_mem h]
    rw [credit,Set.indicator_of_notMem (show y+v • Z ∉ admitted α x c from h),Set.indicator_of_notMem h]
  simp_rw [he]
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul]
  have ht := crowded (by linarith : 1 ≤ 8*L) hn ha hu (fun t => level (c t)) y hv
    (m:=totalRows c)
  refine (mul_le_mul_of_nonneg_right ht (exp_pos b).le).trans ?_
  rw [←exp_add,←exp_add]
  exact le_of_eq (congrArg exp (by unfold b; ring))

end LongTails.Proofs.PowerMarginPanel

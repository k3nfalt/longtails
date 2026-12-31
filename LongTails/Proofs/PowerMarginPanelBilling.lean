import LongTails.Proofs.PowerMarginPanelSignal

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit Mask

namespace Scale

variable (C : Scale)

open PowerMarginPolicy PowerMarginPrefix Session
open scoped BigOperators

variable {n : ℕ} [NeZero k] (D : Tree n d) (T : Experiment (Grid k d) n)
    (H : C.Signal) (x : Tape n → Point d) (A B Z : Grid k d)

noncomputable def tax (B : Grid k d) := (∑ i, ∑ j, spread (B i j))/2

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma charge_raw (hk : (k:ℝ) ≤ exp C.L)
    (hr : ‖A‖+‖B‖ ≤ exp C.L)
    (hx : ∀ t, ‖x t‖ ≤ exp C.L) (ht : C.Runs D T H)
    (hm : 6*n*exp (-10*C.L) ≤ C.width.q) (he : 8*n*H.η ≤ 1) :
    tax B ≤ (𝔼 z, C.invoice D T x (clue A Z C.σ C.s,Mask.view A B C.σ z)) +
      6*(‖A‖^2+‖B‖^2+‖Z‖^2)/C.L + C.rent k n := by
  let S := C.start A B Z hr
  let g (z : Mask k d) (t : Tape n) := -Mask.target C.σ (x t) (S.raw z)
  have hh := S.audit D (fun z => T.law (S.raw z)) g (C.sensor H A B Z hr)
    (fun z => ht (S.raw z)) (fun i j => B i j)
    (fun t => target_fund A B C.σ C.sig.1 (x t))
    (fun z t => neg_nonpos.mpr (by unfold Mask.target; positivity)) hm he
  refine hh.trans (add_le_add ?_ le_rfl)
  rw [←Fintype.expect_const (ι:=Mask k d) (6*(‖A‖^2+‖B‖^2+‖Z‖^2)/C.L),
    ←expect_add_distrib]
  apply expect_le_expect
  intro z _
  have ha : ‖S.raw z‖ ≤ exp C.L :=
    (view_norm z A B C.σ ⟨C.sig.1.le,C.sig.2⟩).trans hr
  let b := 6*(‖A‖^2+‖B‖^2+‖Z‖^2)/C.L
  let p := (clue A Z C.σ C.s,S.raw z)
  have hv (t : Tape n) : S.cost z ⊥ (route D n t) - g z t ≤
      C.cover (route D n t) p + C.cut (x t) p.2 + b := by
    unfold g
    rw [C.cut_eq (hx t) ha hk,sub_neg_eq_add,add_right_comm]
    exact add_le_add (C.start_cost A B Z hr z _ (route_unit D n t)) le_rfl
  have hu := sum_le_sum (s:=univ) (fun t _ =>
    mul_le_mul_of_nonneg_left (hv t) ((T.law (S.raw z)).pos n t))
  simp only [mul_add,sum_add_distrib] at hu
  rw [←sum_mul,(T.law (S.raw z)).total _ le_rfl,one_mul] at hu
  unfold invoice
  simp only [mul_add,sum_add_distrib]
  simp only [b,mul_add] at hu
  exact hu

end Scale

end LongTails.Proofs.PowerMarginPanel

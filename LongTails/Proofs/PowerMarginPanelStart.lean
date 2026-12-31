import LongTails.Proofs.PowerMarginPanelScale
import LongTails.Proofs.PowerMarginPanelResidual

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginOrbit Mask

namespace Scale

variable (C : Scale) (A B Z : Grid k d)

noncomputable def start (hr : ‖A‖+‖B‖ ≤ exp C.L) : Session k d (Bits d) where
  L := C.L
  w := C.width
  σ := C.σ
  s := C.s
  δ := C.δ
  A := normer C.σ • A
  B := clue A Z C.σ C.s
  row i b := (normer C.σ)⁻¹ • A i + (C.σ/normer C.σ) •
    WithLp.toLp 2 (fun j => if b j then B i j else -B i j)
  hL := by linarith [C.high]
  hσ := C.sig.1
  hs := C.hs
  hδ := C.hδ
  hq := C.fine
  hu z := C.guide ((view_norm z A B C.σ ⟨C.sig.1.le,C.sig.2⟩).trans hr)
  ht := C.coarse
  bound z := C.ample ((view_norm z A B C.σ ⟨C.sig.1.le,C.sig.2⟩).trans hr)

lemma start_raw (hr : ‖A‖+‖B‖ ≤ exp C.L) (z : Mask k d) :
    (C.start A B Z hr).raw z = Mask.view A B C.σ z := rfl

lemma start_reserve (hr : ‖A‖+‖B‖ ≤ exp C.L) (z : Mask k d) :
    let S := C.start A B Z hr
    reserve ⊥ (S.aux z S.A S.σ) + reserve ⊥ (S.aux z S.B S.s) ≤
      6*(‖A‖^2+‖B‖^2+‖Z‖^2) := by
  intro S
  exact le_trans (add_le_add (reserve_bounds _ _).2 (reserve_bounds _ _).2)
    (rough_budget z A B C.σ Z C.sig C.hs)

end Scale

end LongTails.Proofs.PowerMarginPanel

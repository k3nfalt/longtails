import LongTails.Proofs.SeparableLogisticGridScaling
import LongTails.Proofs.SeparableLogisticGridCover
import LongTails.Proofs.SeparableLogisticCornerProof
import LongTails.Proofs.SeparableLogisticGridTree

namespace LongTails.Proofs.SeparableLogisticGridSound

open SeparableLogisticCornerProof SeparableLogisticCornerBounds SeparableLogisticCornerBoxes
open SeparableLogisticCornerGrid SeparableLogisticGridCover SeparableLogisticGridTree

lemma checked {v : Values} {mode : Bool} (hf : Facts v mode) {g : Grid} (h : Fits v (box g))
    (hp : Positive (box g)) (n : ℕ) (hc : check mode n g=true) : mode=true ∧ neighborhood v := by
  have leaf (g : Grid) (h : Fits v (box g)) (hp : Positive (box g)) (hc : classify g mode=true) :
      mode=true ∧ neighborhood v := by
    apply resolve hf h hp
    cases he : closed (box g) mode with
    | true => rfl
    | false => rw [SeparableLogisticGridScaling.equivalent g mode he] at hc; contradiction
  induction n generalizing g with
  | zero => exact leaf g h hp hc
  | succ n ih =>
    change (classify g mode || (check mode n (cut g false) && check mode n (cut g true)))=true at hc
    rw [Bool.or_eq_true,Bool.and_eq_true] at hc
    obtain hh|he := hc
    · exact leaf g h hp hh
    · obtain ⟨o,ho,hp'⟩ := split_box h hp
      exact ih ho hp' (by cases o; exact he.1; exact he.2)

lemma certified {v : Values} {mode : Bool} (hf : Facts v mode) {g : Grid} (hc : Covered mode g)
    (h : Fits v (box g)) (hp : Positive (box g)) : mode=true ∧ neighborhood v := by
  induction hc with
  | leaf g n hh => exact checked hf h hp n hh
  | split g _ _ ih jh =>
    obtain ⟨o,ho,hp'⟩ := split_box h hp
    cases o
    · exact ih ho hp'
    · exact jh ho hp'

lemma initial_box : box start=root := by
  unfold box start actual root
  congr 2 <;> norm_num [M]

end LongTails.Proofs.SeparableLogisticGridSound

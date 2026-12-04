import LongTails.Proofs.SeparableLogisticGridSound
import LongTails.Proofs.SeparableLogisticCornerCertificate

namespace LongTails.Proofs.SeparableLogisticCriticalCertificate

open SeparableLogisticCornerBoxes SeparableLogisticCornerBounds SeparableLogisticCornerGrid

lemma localize (v : Values) (mode : Bool) (h : Fits v root) (hf : Facts v mode) :
    mode=true ∧ neighborhood v := by
  rw [←SeparableLogisticGridSound.initial_box] at h
  apply SeparableLogisticGridSound.certified hf _ h
  · rw [SeparableLogisticGridSound.initial_box]
    norm_num [Positive,root]
  · cases mode
    · exact SeparableLogisticCornerCertificate.initial
    · exact SeparableLogisticCornerCertificate.auxiliary

end LongTails.Proofs.SeparableLogisticCriticalCertificate

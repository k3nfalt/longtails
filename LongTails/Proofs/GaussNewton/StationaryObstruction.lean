import LongTails.Proofs.GaussNewton.GaussNewtonStationarity
import LongTails.Proofs.GaussNewton.MethodExecution

open Set LongTails.GaussNewtonOracle
namespace GaussNewton.Lower

lemma stationary_obstruction {n m : ℕ} {r : V m} {J : V n →L[ℝ] V m} {L ε : ℝ}
    (hL : 0 < L) (he : 0 < ε)
    (hard : ∀ a b, IsMinOn (nModel r J L) univ a → IsMinOn (tModel r J L) univ b →
      2*ε ≤ L*‖a‖ ∧ 4/3*ε ≤ L*‖b‖) :
    ¬ ∃ three v, IsMinOn (localModel three r J L) univ v ∧ L*‖v‖ ≤ ε := by
  classical
  have hpos : r ≠ 0 := by
    rintro rfl
    have hn : IsMinOn (nModel (0 : V m) J L) univ 0 := by
      intro v _
      change nModel _ _ _ _ ≤ nModel _ _ _ _
      simp [nModel]
      positivity
    have ht : IsMinOn (tModel (0 : V m) J L) univ 0 := by
      intro v _
      change tModel _ _ _ _ ≤ tModel _ _ _ _
      simp [tModel]
      positivity
    have hh := (hard 0 0 hn ht).1
    simp only [norm_zero, mul_zero] at hh
    linarith
  have hn : localModel false r J L = nModel r J L := by
    funext v
    simp [localModel,nModel]
  have ht : localModel true r J L = tModel r J L := by
    funext v
    simp [localModel,tModel,hpos]
    field_simp [norm_ne_zero_iff.mpr hpos]
  let rep : Reply (V n) (V m) := ⟨r,J,fun _ ↦ 0⟩
  have hN := (Upper.step_properties false L rep hL).1
  have hT := (Upper.step_properties true L rep hL).1
  change IsMinOn (localModel false r J L) _ _ at hN
  change IsMinOn (localModel true r J L) _ _ at hT
  rw [hn] at hN
  rw [ht] at hT
  rintro ⟨three,v,hv,hs⟩
  cases three with
  | false => rw [hn] at hv; linarith [(hard _ _ hv hT).1]
  | true => rw [ht] at hv; linarith [(hard _ _ hN hv).2]

end GaussNewton.Lower

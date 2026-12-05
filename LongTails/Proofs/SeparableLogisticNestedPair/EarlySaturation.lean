import LongTails.Proofs.SeparableLogisticNestedPair.BurnGuards
import LongTails.Proofs.SeparableLogisticNestedPair.MatchedDoses

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting
open ExpandedClock
noncomputable section
variable {K P burn : ℕ} {τ δ r c B : ℝ} {N : ℤ} {x : Controls K P τ c}

lemma Prepared.saturated (D : Prepared x δ r B N burn) (hot : c^16≤B)
    (len : (horizon burn K P (sweepLength c):ℝ)≤c^4) (s : Fin (horizon burn K P (sweepLength c)))
    (i : Fin 5) (h : Bool) (marking : (physical δ r N c x).calendarMark N burn s i=.sat h) :
    let w:=physical δ r N c x
    Model.signedGuard h (1/c^6) (readout δ r N c x (w.coefficients N burn s) i+
        thermalError δ r c B (1/c^6) N burn x s i) := by
  intro w
  by_cases late:burn<s.val
  · exact matched_post D.S hot D.matched len D.run D.pp D.enter s late i h marking
  have guard:=guard_bias D.S x
  change 4/c^2≤w.b at guard
  have cp:1≤c:=by linarith only [D.S.cap]
  have cp':0<c:=by linarith only [cp]
  have pow4:16≤c^4 := by
    exact (by norm_num : (16:ℝ)≤2^4).trans (pow_le_pow_left₀ (by norm_num) (by linarith only [D.S.cap] : (2:ℝ)≤c) 4)
  have room : 2*(1/c^6)≤w.b/32 := by
    have a:64/c^6 ≤ 4/c^2 := by
      rw [div_le_div_iff₀ (pow_pos cp' _) (pow_pos cp' _)]
      nlinarith only [mul_le_mul_of_nonneg_right pow4 (sq_nonneg c)]
    rw [show (64:ℝ)/c^6=64*(1/c^6) by ring] at a
    linarith only [a,guard]
  have error:=abs_le.mp (D.thermal hot len s i)
  obtain ⟨t,st⟩:=Nat.exists_eq_succ_of_ne_zero (show s.val≠0 by
    intro eq;rw [eq,start_mark] at marking;contradiction)
  change w.calendarMark N burn s.val i=_ at marking
  rw [st] at marking
  have ht:t<burn:=by omega
  have weight:=burn_dose w N ht i
  rw [marking] at weight
  have bound:=D.raw_burn ht i
  dsimp only at bound
  change s.val=t+1 at st
  rw [←st] at bound
  cases h
  · change (0:ℝ)=_ at weight
    rw [←weight,ite_eq_right (by norm_num : ¬(0:ℝ)=1)] at bound
    change 1/c^6≤_
    linarith only [bound,room,error.1]
  · change (1:ℝ)=_ at weight
    rw [←weight,ite_eq_left rfl] at bound
    change _≤ -(1/c^6)
    linarith only [bound,room,error.2]
end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting

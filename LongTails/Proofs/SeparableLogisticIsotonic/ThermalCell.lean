import LongTails.Proofs.SeparableLogisticIsotonic.ThermalChronology
namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic

theorem cell {s h k S Q : ℝ} (sl : 8≤s) (hp : 0<h) (count : 0≤k) (mass : S=k*s)
    (budget : Q+2*S*Real.log 2≤S*s) :
    k*contact (warp s/warp h) ≤ 2*S/h-(Q+2*S*Real.log (h/s))/h^2 := by
  have sp : 0<s:=by linarith
  have sn : 0≤S:=by rw [mass];positivity
  have log2:=Real.log_pos (by norm_num : (1:ℝ)<2)
  have base:=monotone_contact sp hp
  have eq : k*contact (s/h)=2*S/h-S*s/h^2:=by rw [mass];unfold contact;ring
  rcases le_total (2*s) h with hs|hs
  · have raw:=mul_le_mul_of_nonneg_left (heat sl hs) count
    rw [mul_add,eq] at raw
    have id : k*(2*s/h^2*Real.log (h/s))=2*S*Real.log (h/s)/h^2:=by rw [mass];ring
    rw [id] at raw
    have q:=div_le_div_of_nonneg_right (show Q≤S*s by nlinarith only [budget,mul_nonneg sn log2.le]) (sq_nonneg h)
    rw [add_div];linarith only [raw,q]
  · have log:=Real.log_le_log (div_pos hp sp) ((div_le_iff₀ sp).mpr hs)
    have q:=div_le_div_of_nonneg_right (show Q+2*S*Real.log (h/s)≤S*s by nlinarith only [budget,mul_le_mul_of_nonneg_left log sn]) (sq_nonneg h)
    have raw:=mul_le_mul_of_nonneg_left base count
    rw [eq] at raw
    linarith
end
end LogisticRenewal.Thermal

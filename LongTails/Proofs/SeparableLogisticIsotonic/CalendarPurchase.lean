import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
noncomputable section
open CalendarPrice

def discounted (z v:ℝ) (k:ℕ):ℝ:=v-(k:ℝ)*(v/(256*(levels z:ℝ)))

lemma prices {z P:ℝ} (large:10000000000≤z) (low:8589934592*z≤P):
    let D:=spare z P
    let k:=passes z P
    0<D ∧ D≤P/2 ∧ 2147483648*z≤P-D ∧ 1≤k ∧ (k:ℝ)≤z/100 ∧ discounted z P k+D≤P:=by
  intro D k
  have zp:0<z:=by linarith only [large]
  have pp:0<P:=by linarith only [low,zp]
  have wp:=zero_lt_one.trans_le (RadixReserve.positive z P)
  have qp:0<pitch P:=Real.rpow_pos_of_pos pp _
  have dp:0<D:=lt_min (by positivity:0<1024*z/RadixReserve.width z P) (lt_min (by positivity:0<4096*(pitch P)^2) (lt_min (by positivity) (by positivity)))
  have upper:D≤1024*z:=(min_le_left ..).trans (div_le_self (by positivity) (RadixReserve.positive z P))
  have zz: 2048*z*D/P≤z/4096:=by
    rw [div_le_iff₀ pp]
    nlinarith only [mul_le_mul_of_nonneg_left upper zp.le,mul_le_mul_of_nonneg_left low zp.le]
  have price:0<2048*z*D/P:=by positivity
  have k1:1≤k:=Nat.ceil_pos.mpr price
  have top:(k:ℝ)≤z/100:=by
    have r:=Nat.ceil_lt_add_one price.le
    change (k:ℝ)<2048*z*D/P+1 at r
    linarith only [r,zz,large]
  have jl:=index (show 1≤z by linarith only [large])
  have jp:0<(levels z:ℝ):=by linarith only [jl.1,zp]
  have pay:2048*z*D≤(k:ℝ)*P:=(div_le_iff₀ pp).mp (Nat.le_ceil _)
  have cash:D≤(k:ℝ)*(P/(256*(levels z:ℝ))):=by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [pay,mul_le_mul_of_nonneg_right jl.2 dp.le,mul_nonneg zp.le dp.le]
  exact ⟨dp,by linarith only [upper,low,zp.le],by linarith only [upper,low,zp.le],k1,top,by dsimp only [discounted];linarith only [cash]⟩

lemma coin {z v:ℝ} (large:10000000000≤z) (low:2147483648*z≤v) {k:ℕ} (one:1≤k) (top:(k:ℝ)≤z/100):
    v/2≤discounted z v k ∧ discounted z v k+32≤v:=by
  have zp:0<z:=by linarith only [large]
  have vp:0<v:=by linarith only [low,zp]
  have jl:=index (show 1≤z by linarith only [large])
  have jp:0<(levels z:ℝ):=by linarith only [jl.1,zp]
  let x:=v/(256*(levels z:ℝ))
  have xp:0<x:=by dsimp only [x];positivity
  have minx:32≤x:=by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [low,jl.2,zp.le]
  have one':1≤(k:ℝ):=by exact_mod_cast one
  have plenty:(k:ℝ)≤128*(levels z:ℝ):=by linarith only [jl.1,top,zp.le]
  have prod:128*(levels z:ℝ)*x=v/2:=by dsimp only [x];field_simp;ring
  change v/2≤v-(k:ℝ)*x ∧ v-(k:ℝ)*x+32≤v
  constructor
  · linarith only [prod,mul_le_mul_of_nonneg_right plenty xp.le]
  · linarith only [minx,mul_le_mul_of_nonneg_right one' xp.le,one_mul x]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch

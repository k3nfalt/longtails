import LongTails.Proofs.SeparableLogisticIsotonic.CutPointwise
import LongTails.Proofs.SeparableLogisticIsotonic.ResourceWindow

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutPhysical

open LongTails.Algorithms.SeparableLogisticContactStep CutPointwise

lemma budgets {n ε t:ℝ} (np:1≤n) (ep:0<ε) (size:1000000≤t) (nz:Real.log n=t^4)
    (lo:11*t^4≤5*(-Real.log ε)) (hi:5*(-Real.log ε)≤19*t^4) :
    let z:=t^4
    let c:=t^6
    let v:=c-100*z/RadixReserve.width z c
    let a:=Real.log t
    let T:=4000*a^2+1000000*t/(1+a/4)
    c≤z^2 ∧ 2147483648*z≤v ∧
    (2:ℝ)^37*c/(scale n c ε*ε)≤(2:ℝ)^182*z^11*Real.exp T*
      (v/(scale n v ε*ε*((2:ℝ)^143*z^11))) := by
  intro z c v a T
  have t1:1≤t:=by linarith only [size]
  have t0:=zero_lt_one.trans_le t1
  have zp:0<z:=pow_pos t0 _
  have cp:0<c:=pow_pos t0 _
  have w1:=RadixReserve.positive z c
  have cap:100*z/RadixReserve.width z c≤100*z:=div_le_self (by positivity) w1
  have growth:4294967296*z≤c:=by
    dsimp only [c,z]
    have t2:(1000000:ℝ)^2≤t^2:=by gcongr
    norm_num at t2
    nlinarith only [mul_le_mul_of_nonneg_right (show (4294967296:ℝ)≤t^2 by linarith only [t2]) (show 0≤t^4 by positivity)]
  have close:c≤2*v:=by dsimp only [v];linarith only [growth,cap,zp]
  have big:2147483648*z≤v:=by dsimp only [v];linarith only [growth,cap,zp]
  have hv:0<scale n v ε:=mul_pos (by positivity) (zero_lt_one.trans_le np)
  have hc:0<scale n c ε:=mul_pos (by positivity) (zero_lt_one.trans_le np)
  have vp:0<v:=by linarith only [zp,big]
  refine ⟨?_,big,?_⟩
  · dsimp only [c,z];rw [←pow_mul];exact pow_le_pow_right₀ t1 (by decide : 6≤4*2)
  obtain ⟨floor,_,large,_,_,_,_,_,_,_,_,_,_⟩:=CutThreeHalves.bounds size
  have z1:1≤z:=one_le_pow₀ t1
  have capC:c≤z^2:=by dsimp only [c,z];rw [←pow_mul];exact pow_le_pow_right₀ t1 (by decide : 6≤4*2)
  have window:=ResourceWindow.interval nz.symm large floor
    (show c≤2*z^2 by linarith only [capC,sq_nonneg z]) le_rfl (pow_le_pow_right₀ z1 (by decide : 2≤4))
    (zero_lt_one.trans_le np) ep lo hi
  have space:scale n c ε*z^2*z≤n^2:=window.1
  have units:(131072:ℝ)≤z^2*z:=by
    have zs:1≤z^2:=one_le_pow₀ z1
    nlinarith only [large,mul_le_mul_of_nonneg_right zs zp.le]
  have room:131072*scale n c ε≤n^2:=by
    nlinarith only [space,mul_le_mul_of_nonneg_right units hc.le]
  have sc:=scales np ep size nz room
  change scale n v ε≤2*Real.exp T*scale n c ε at sc
  have pr:=mul_le_mul close sc hv.le (by positivity :0≤2*v)
  have frac:c/(scale n c ε)≤4*Real.exp T*(v/scale n v ε):=by
    rw [←mul_div_assoc,div_le_div_iff₀ hc hv];nlinarith only [pr]
  have eq:(2:ℝ)^182*z^11*Real.exp T*(v/(scale n v ε*ε*(2^143*z^11)))=
      (2:ℝ)^37/ε*(4*Real.exp T*(v/scale n v ε)):=by field_simp;ring
  rw [eq]
  calc
    _ = (2:ℝ)^37/ε*(c/scale n c ε):=by ring
    _ ≤ _ :=mul_le_mul_of_nonneg_left frac (by positivity)

end LongTails.Proofs.SeparableLogisticIsotonic.CutPhysical

import LongTails.Proofs.SeparableLogisticIsotonic.CutObstruction
import LongTails.Proofs.SeparableLogisticIsotonic.PriceRatio

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutSecant

open LongTails.Algorithms.SeparableLogisticContactStep CutObstruction PriceRatio

lemma witness {n ε z C H h:ℝ} {N:ℕ} (eq:z=Real.log n) (large:100000≤z) (floor:1000*z≤C)
    (n1:1≤n) (ep:0<ε) (nh:n≤H) (cap:H≤n^2) (acc:H^2*ε=1)
    (hp:0<h) (np:0<N) (step:h≤100*z/RadixReserve.width z C)
    (sep:(2:ℝ)^84*C≤C+N*h) (room:Real.log (8192*(C+N*h))≤z*Real.sqrt (z/C)/2^32):
    ∃v,C<v ∧ v≤C+N*h ∧ z*Real.sqrt (z/C)/2^31≤
      (N:ℝ)*(Real.log (scale n (donor z v) ε)-Real.log (scale n v ε)+Real.log 2) := by
  let f (x:ℕ):=Real.log (scale n (C+(x:ℝ)*h) ε)
  have zp:0<z:=by linarith only [large]
  have cp:0<C:=by linarith only [large,floor]
  have endpoints:=separation eq large (by linarith only [floor,zp]) sep n1 ep nh cap acc room
  have sum:f 0-f N≥z*Real.sqrt (z/C)/2^31:=by simpa only [f,Nat.cast_zero,zero_mul,add_zero] using endpoints
  obtain ⟨i,ii,cost⟩:=grid f np
  let v:=C+((i+1:ℕ):ℝ)*h
  let a:=C+(i:ℝ)*h
  have iv:0<((i+1:ℕ):ℝ):=by positivity
  have ca:C≤a:=by dsimp only [a];exact le_add_of_nonneg_right (by positivity)
  have cv:C<v:=by dsimp only [v];exact lt_add_of_pos_right _ (mul_pos iv hp)
  have ap:0<a:=cp.trans_le ca
  have eq':v=a+h:=by dsimp only [v,a];rw [Nat.cast_add_one];ring
  have dose:100*z/RadixReserve.width z v≤100*z:=div_le_self (by positivity) (RadixReserve.positive z v)
  have stable:a≤2*donor z v:=by unfold donor;linarith only [dose,floor,ca,eq',hp,zp]
  have u1:1≤donor z v:=by unfold donor;linarith only [dose,cv,large,floor]
  have sub:donor z v≤a:=by
    have largeDose:=distance zp cp cv.le
    unfold donor;linarith only [eq',step,largeDose]
  have close:=CutTypical.nearby n1 ep u1 sub stable
  have ra:scale n a ε≤2*scale n (donor z v) ε:=by
    dsimp only [scale]
    have le:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) close) (zero_le_one.trans n1)
    rw [pow_succ] at le;nlinarith only [le]
  have loga:=Real.log_le_log (show 0<scale n a ε from mul_pos (by positivity) (zero_lt_one.trans_le n1)) ra
  rw [Real.log_mul (by norm_num) (show (scale n (donor z v) ε)≠0 from (mul_pos (pow_pos (by norm_num) _) (zero_lt_one.trans_le n1)).ne')] at loga
  refine ⟨v,cv,?_,sum.trans (cost.trans ?_)⟩
  · dsimp only [v];gcongr;omega
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change Real.log (scale n a ε)-Real.log (scale n v ε)≤_
    linarith only [loga]

end LongTails.Proofs.SeparableLogisticIsotonic.CutSecant

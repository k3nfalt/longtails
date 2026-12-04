import LongTails.Proofs.SeparableLogisticIsotonic.CapacityScale
import LongTails.Proofs.SeparableLogisticIsotonic.PrecisionInterior

namespace LongTails.Proofs.SeparableLogisticIsotonic.CapacityInterval
open LogisticRenewal.Thermal LongTails.Algorithms.SeparableLogisticContactStep CapacityScale

lemma rows {n ε z v M:ℝ} (eq:z=Real.log n) (size:10000000000≤z) (floor:2147483648*z≤v)
    (price:v≤2*M) (yl:z^2≤M) (yu:M≤z^4) (np:0<n) (ep:0<ε) (right:5*(-Real.log ε)≤19*z) :
    scale n v ε*M*z≤n^2 := by
  let e:=Real.exp (-(19*z/5))
  have nn:1≤n:=(Real.log_nonneg_iff np).mp (by rw [←eq];linarith only [size])
  have cp:1≤v:=by linarith only [size,floor]
  have z1:1≤z:=by linarith only [size]
  have mp:0<M:=zero_lt_one.trans_le ((one_le_pow₀ (n:=2) z1).trans yl)
  have run:=ResourceWindow.interval eq size floor price yl yu np (Real.exp_pos (-(19*z/5)))
    (by rw [Real.log_exp];linarith only [size]) (by rw [Real.log_exp];linarith)
  have epos:0<e:=Real.exp_pos _
  have le:e≤ε:=(Real.le_log_iff_exp_le ep).mp (by linarith only [right])
  have mono:=accuracy_mono nn epos le cp
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mono mp.le) (zero_le_one.trans z1)).trans run.1

lemma interior {n ε z v M H:ℝ} (eq:z=Real.log n) (size:100000≤z) (floor:32*z≤v)
    (np:1≤n) (ep:0<ε) (nh:n≤H) (cap:H≤n^2) (acc:H^2*ε=1) (mp:0≤M)
    (room:H*M*z*(8*v*Real.exp (16*z*Real.sqrt (8*z/v)))≤n^2) :
    scale n v ε*M*z≤n^2 := by
  have h:=PrecisionInterior.upper_scale eq size floor np ep nh cap acc
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h mp) (show 0≤z by linarith only [size])).trans
  linarith only [room]

lemma merge_sample {n c S L F:ℝ} (nc:1≤n*c) (ratio:S≤F*L) (paid:(2:ℝ)^143≤F) :
    (2:ℝ)^35*(1+n*c+S)≤(2:ℝ)^37*F*max (n*c/2^143) L := by
  let M:=max (n*c/2^143) L
  have m1:n*c/2^143≤M:=le_max_left ..
  have m0:0≤M:=(div_nonneg (zero_le_one.trans nc) (by norm_num)).trans m1
  have m2:L≤M:=le_max_right ..
  have pos:0≤F:=by linarith only [paid]
  have enough:=mul_le_mul_of_nonneg_right paid m0
  have second:=mul_le_mul_of_nonneg_left m2 pos
  change _≤(2:ℝ)^37*F*M
  nlinarith only [m1,nc,ratio,enough,second]

lemma saturated {n z M ε v:ℝ} (np:1≤n) (ep:0<ε) (cp:1≤v)
    (beyond:last n z M<scale n v ε) :
    let t:=last n z M
    let W:ℝ:=envelope (131072*t) v
    W/2≤profile n ε t v ∧ profile n ε t v≤W := by
  intro t W
  have nz:=zero_lt_one.trans_le np
  obtain ⟨ge,_,base|⟨_,past⟩⟩:=Balance.crossing np cp ep
  · have low:n≤t:=by
      simpa only [t,last,one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=index n z M) (by norm_num : (1:ℝ)≤2)) nz.le
    rw [base] at beyond
    exact False.elim (beyond.not_ge low)
  · have levels:index n z M<cutoff n v ε:=by
      by_contra! bad
      exact beyond.not_ge (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) bad) nz.le)
    have step:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.succ_le_of_lt levels)) nz.le
    rw [pow_succ] at step
    have half:t≤scale n v ε/2:=by unfold t last scale;linarith only [step]
    have hp:=nz.trans_le ge
    have tp:0<t:=mul_pos (by positivity) nz
    have mo:=CutDyadic.amplitude_mono (show 0<131072*t by positivity) (mul_le_mul_of_nonneg_left half (by norm_num : (0:ℝ)≤131072)) (zero_le_one.trans cp)
    have paid:=(mul_le_mul_of_nonneg_left ((Nat.cast_le (α:=ℝ)).mpr mo) (mul_nonneg (div_nonneg hp.le (by norm_num)) ep.le)).trans past.le
    refine ⟨le_min ((le_div_iff₀ (mul_pos hp ep)).mpr ?_) (by change W/2≤W;linarith only [show 0≤W from Nat.cast_nonneg _]),min_le_right ..⟩
    change scale n v ε/2*ε*W≤v at paid
    linarith only [paid]

end LongTails.Proofs.SeparableLogisticIsotonic.CapacityInterval

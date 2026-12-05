import LongTails.Proofs.SeparableLogisticIsotonic.CutDyadic
import LongTails.Proofs.SeparableLogisticIsotonic.ResourceWindow

namespace LongTails.Proofs.SeparableLogisticIsotonic.CapacityScale
open LogisticRenewal.Thermal
open LongTails.Algorithms.SeparableLogisticContactStep

noncomputable def index (n z M:ℝ) : ℕ := ⌊Real.log (n/(M*z))/Real.log 2⌋₊

noncomputable def last (n z M:ℝ) : ℝ := (2:ℝ)^(index n z M)*n

noncomputable def profile (n ε t v:ℝ) : ℝ := min (v/(scale n v ε*ε)) (envelope (131072*t) v:ℝ)

lemma cutoff_le {n ε v:ℝ} {i:ℕ} (np:1≤n) (ep:0<ε) (cp:1≤v)
    (cross:v≤((2:ℝ)^i*n)*ε*(envelope (131072*((2:ℝ)^i*n)) v:ℝ)) :
    cutoff n v ε ≤ i := by
  have nz:=zero_lt_one.trans_le np
  obtain ⟨_,_,base|⟨_,past⟩⟩:=Balance.crossing np cp ep
  · by_contra! no
    have le:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤cutoff n v ε by omega)) nz.le
    change (2:ℝ)^(cutoff n v ε)*n=n at base
    norm_num only [pow_one] at le
    linarith only [le,base,nz]
  · by_contra! no
    have up:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show i+1≤cutoff n v ε by omega)) nz.le
    rw [pow_succ] at up
    have room:(2:ℝ)^i*n≤scale n v ε/2:=by unfold scale;linarith only [up]
    exact past.not_ge (cross.trans (CutDyadic.weighted_mono (mul_pos (by positivity) nz) room ep (zero_le_one.trans cp)))

lemma accuracy_mono {n ε e v:ℝ} (np:1≤n) (ep:0<e) (le:e≤ε) (cp:1≤v) :
    scale n v ε≤scale n v e := by
  let h:=scale n v e
  have hn:0<h:=(zero_lt_one.trans_le np).trans_le (Balance.crossing np cp ep).1
  have old:=(Balance.crossing np cp ep).2.1
  have credit:=old.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le hn.le) (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (cutoff_le np (ep.trans_le le) cp credit)) (zero_le_one.trans np)

lemma rows {n z v M:ℝ} (eq:z=Real.log n) (np:0<n) (large:10000000000≤z)
    (positive:1≤M) (room:M≤z^4) (price:v≤2*M) :
    n≤last n z M ∧ last n z M*M*z≤n^2 ∧ 4*v≤n := by
  have z1:1≤z:=by linarith only [large]
  have zp:=zero_lt_one.trans_le z1
  have mp:=zero_lt_one.trans_le positive
  have hz:Real.exp z=n:=eq ▸ Real.exp_log np
  have huge:z^2000000≤n:= (CentralUnits.explicit_threshold large).trans (by rw [←hz];exact Real.exp_le_exp.mpr (by linarith only [large]))
  have z4:0<z^4:=pow_pos zp _
  have rough:M*z≤n:=by
    have pow:z^5≤z^2000000:=pow_le_pow_right₀ z1 (by decide)
    exact (mul_le_mul_of_nonneg_right room zp.le).trans ((pow_succ z 4) ▸ pow.trans huge)
  have four:4*v≤n:=by
    have pow:z^5≤z^2000000:=pow_le_pow_right₀ z1 (by decide)
    have factor:=mul_le_mul_of_nonneg_left (show (8:ℝ)≤z by linarith only [large]) z4.le
    rw [←pow_succ] at factor
    apply le_trans _ (pow.trans huge)
    change z^4*8≤z^5 at factor
    linarith only [price,room,factor]
  have den:=mul_pos mp zp
  have one:1≤n/(M*z):=(one_le_div den).mpr rough
  have l2:0<Real.log 2:=Real.log_pos (by norm_num)
  have rad:(2:ℝ)^index n z M≤n/(M*z):=by
    apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans_le one)).mp
    rw [Real.log_pow]
    exact (le_div_iff₀ l2).mp (Nat.floor_le (div_nonneg (Real.log_nonneg one) l2.le))
  have paid:=mul_le_mul_of_nonneg_right ((le_div_iff₀ den).mp rad) np.le
  refine ⟨?_,?_,four⟩
  · simpa only [last,one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=index n z M) (by norm_num : (1:ℝ)≤2)) np.le
  · unfold last; nlinarith only [paid]

lemma covers {n z M:ℝ} {i:ℕ} (np:0<n) (zp:0<z) (mp:0<M)
    (space:(2:ℝ)^i*n*M*z≤n^2) : (2:ℝ)^i*n≤last n z M := by
  have room:(2:ℝ)^i≤n/(M*z):=by
    apply (le_div_iff₀ (mul_pos mp zp)).mpr
    apply le_of_mul_le_mul_right (a:=n) _ np
    linarith only [space,show n^2=n*n by ring]
  have logged:=Real.log_le_log (show 0<(2:ℝ)^i by positivity) room
  rw [Real.log_pow] at logged
  have k:i ≤ index n z M:=Nat.le_floor ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr logged)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) k) np.le

lemma full {n z M ε v:ℝ} (np:1≤n) (zp:0<z) (mp:0<M) (ep:0<ε) (cp:1≤v)
    (space:scale n v ε*M*z≤n^2) : profile n ε (last n z M) v=v/(scale n v ε*ε) := by
  have nz:=zero_lt_one.trans_le np
  have hp:=nz.trans_le (Balance.crossing np cp ep).1
  have le:=covers (i:=cutoff n v ε) nz zp mp space
  have mono:=CutDyadic.amplitude_mono (show 0<131072*scale n v ε by positivity) (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ)≤131072)) (zero_le_one.trans cp)
  apply min_eq_left
  apply (div_le_iff₀ (mul_pos hp ep)).mpr
  have good:=(Balance.crossing np cp ep).2.1
  have step:=mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ).mpr mono) (mul_pos hp ep).le
  linarith only [good,step]

end LongTails.Proofs.SeparableLogisticIsotonic.CapacityScale

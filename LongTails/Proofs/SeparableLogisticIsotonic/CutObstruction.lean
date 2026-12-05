import LongTails.Proofs.SeparableLogisticIsotonic.CutLowerScale

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutObstruction

open LongTails.Algorithms.SeparableLogisticContactStep CutLowerScale

lemma separation {n ε z C E H:ℝ} (eq:z=Real.log n) (large:100000≤z) (floor:32*z≤C)
    (ratio:(2:ℝ)^84*C≤E) (nn:1≤n) (ep:0<ε) (nh:n≤H) (cap:H≤n^2) (acc:H^2*ε=1)
    (room:Real.log (8192*E)≤z*Real.sqrt (z/C)/2^32):
    Real.log (scale n C ε)-Real.log (scale n E ε)≥z*Real.sqrt (z/C)/2^31 := by
  have zp:0<z:=by linarith only [large]
  have cp:0<C:=by linarith only [zp,floor]
  have epos:0<E:=by nlinarith only [ratio,cp]
  have np:=zero_lt_one.trans_le nn
  have Hp:=np.trans_le nh
  have low:=growth (C:=C) nn ep (by linarith only [large,floor]) Hp acc zp.le eq.le (by linarith only [large,floor])
  have upper:=PrecisionInterior.upper_scale eq large (show 32*z≤E by nlinarith only [floor,ratio,cp]) nn ep nh cap acc
  have lC:0<scale n C ε:=mul_pos (by positivity) np
  have lE:0<scale n E ε:=mul_pos (by positivity) np
  have a:0<Real.exp (z*Real.sqrt (z/C)/2^30):=Real.exp_pos _
  have lower:=Real.log_le_log (mul_pos Hp a) low
  rw [Real.log_mul Hp.ne' a.ne',Real.log_mul (by norm_num) lC.ne',Real.log_exp] at lower
  have higher:=Real.log_le_log lE upper
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_mul (by positivity) Hp.ne',Real.log_exp] at higher
  have cost:Real.log (1024:ℝ)+Real.log (8*E)≤z*Real.sqrt (z/C)/2^32:=by
    rw [←Real.log_mul (by norm_num) (by positivity),show 1024*(8*E)=8192*E by ring];exact room
  have sq:Real.sqrt (8*z/E)≤Real.sqrt (z/C)/2^36:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (by positivity)]
    field_simp [epos.ne',cp.ne']
    nlinarith only [ratio,cp]
  nlinarith only [lower,higher,cost,mul_le_mul_of_nonneg_left sq zp.le]

lemma grid (f:ℕ→ℝ) {N:ℕ} (np:0<N) : ∃i<N, f 0-f N≤(N:ℝ)*(f i-f (i+1)) := by
  by_contra! bad
  have all:=Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt np)) (fun i hi=>bad i (Finset.mem_range.mp hi))
  have tel:∑i∈Finset.range N,(f i-f (i+1))=f 0-f N:=Finset.sum_range_sub' f N
  rw [←Finset.mul_sum,tel,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at all
  exact all.false

end LongTails.Proofs.SeparableLogisticIsotonic.CutObstruction

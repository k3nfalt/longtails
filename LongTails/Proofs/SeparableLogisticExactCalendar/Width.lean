import LongTails.Proofs.SeparableLogisticExactCalendar.Budget
import LongTails.Proofs.SeparableLogisticPairedClock.PowerCount
open Real
namespace LongTails.Proofs.SeparableLogisticExactCalendar.Paired

lemma edgeScale {r c:ℝ} (rank:2≤r) (cc:64≤c) (room:8*r≤c):
    let f:=(1-1/c)/c
    let q:=(1-1/c)*(1-(3*r-2)/c)
    let ρ:=-log q
    r/c≤ρ ∧ ρ≤8*r/c ∧ 1/(2*c)≤f ∧ log (1/f)≤2*log c:=by
  intro f q ρ
  have rp:0<r:=by linarith only [rank]
  have cp:0<c:=by linarith only [cc]
  have cp2:0<2*c:=by positivity
  have inv:0<1/c:=by positivity
  have a0:0≤1-1/c:=by rw [sub_nonneg,div_le_one cp];linarith
  have b0:0≤1-(3*r-2)/c:=by rw [sub_nonneg,div_le_one cp];linarith
  have half:(1:ℝ)/2≤1-1/c:=by have h:1/c≤1/2:=one_div_le_one_div_of_le (by norm_num) (by linarith);linarith
  have x:(1+ (3*r-2))/c≤3*r/c:=div_le_div_of_nonneg_right (by linarith) cp.le
  have ql:1-3*r/c≤q:=by
    dsimp only [q]
    rw [add_div] at x
    nlinarith only [x,mul_nonneg inv.le (div_nonneg (by linarith only [rank]) cp.le : 0≤(3*r-2)/c)]
  have qh:q≤1-r/c:=by
    apply (mul_le_of_le_one_left b0 (sub_le_self _ inv.le)).trans
    linarith only [div_le_div_of_nonneg_right (show r≤3*r-2 by linarith) cp.le]
  have qhalf:1/2≤q:=by have x:3*r/c≤1/2:=(div_le_iff₀ cp).mpr (by linarith);linarith
  have qp:0<q:=by linarith only [qhalf]
  have inverse:q⁻¹≤1+8*r/c:=by
    rw [inv_eq_one_div,div_le_iff₀ qp]
    rw [add_mul,one_mul]
    calc
      1 ≤ 1+r/c := le_add_of_nonneg_right (div_nonneg rp.le cp.le)
      _ = (1-3*r/c)+(8*r/c)*(1/2) := by ring
      _ ≤ _ := add_le_add ql (mul_le_mul_of_nonneg_left qhalf (by positivity))
  have fl:1/(2*c)≤f:=by
    rw [show 1/(2*c)=(1/2)/c by ring]
    exact div_le_div_of_nonneg_right half cp.le
  have fp:0<f:=(by positivity : 0<1/(2*c)).trans_le fl
  have lf:1/f≤2*c:=(div_le_iff₀ fp).mpr (by
    have z:=(div_le_iff₀ cp2).mp fl;linarith only [z,mul_comm f (2*c)])
  have lc:log 2≤log c:=log_le_log (by norm_num) (by linarith)
  refine ⟨by dsimp only [ρ];linarith only [Real.log_le_sub_one_of_pos qp,qh],
    by dsimp only [ρ];linarith only [Real.one_sub_inv_le_log_of_pos qp,inverse],fl,?_⟩
  have h:=log_le_log (by positivity) lf
  rw [log_mul (by norm_num) cp.ne'] at h;linarith only [h,lc]

lemma atWidth {n r m A:ℕ} (rank:r=2*m)(mp:0<m)(nn:0<n)(active:0<A) {c ε:ℝ}(cc:64≤c)(room:8*(r:ℝ)≤c)(ep:0<ε):
    let f:=(1-1/c)/c
    let q:=(1-1/c)*(1-(3*(r:ℝ)-2)/c)
    let K:=⌈log (1/f)/(-log q)⌉₊
    let J:=⌈sqrt ((K:ℝ)*A)⌉₊
    let d:=r-1
    let δ:=q^(d*J)*f^d/(128*c)
    ∀ D:ℝ,0<D → D≤δ → min (A^(m-1)) ⌊D/(32768*(n*ε)*log (64*n*c^2/D))⌋₊ ≤ rate n r m c ε:=by
  intro f q K J d δ D Dp reserve
  let b:=d*J
  let ρ:= -log q
  let E:=(n:ℝ)*ε
  let M:=64*(n:ℝ)*c^2
  let T:= min (A^(m-1)) ⌊D/(32768*E*log (M/D))⌋₊
  change T≤_
  by_cases zero:T=0
  · rw [zero];exact Nat.zero_le _
  have rp:(2:ℝ)≤r:=by exact_mod_cast (show 2≤r by omega)
  have cp:0<c:=by linarith only [cc]
  have np:0<(n:ℝ):=by exact_mod_cast nn
  have n1:1≤(n:ℝ):=by exact_mod_cast nn
  have s:3*(r:ℝ)-1≤c:=by linarith only [rp,room]
  obtain ⟨fp,fu,qp,qu,_,kp,_⟩:=setup rank mp s cc
  have jp:0<J:=Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr kp) (Nat.cast_pos.mpr active)))
  have ja:K*A≤J^2:=by
    have y:sqrt ((K:ℝ)*A)≤(J:ℝ):=Nat.le_ceil _
    have v:=mul_self_le_mul_self (Real.sqrt_nonneg _) y
    rw [←sq,Real.sq_sqrt (by positivity)] at v
    exact_mod_cast (show (K:ℝ)*A≤(J:ℝ)^2 by linarith only [v,sq (J:ℝ)])
  have cnt:K^(m-1)*A^(m-1)≤(b+d).choose d:=by
    rw [←mul_pow]
    calc
      _ ≤ (J^2)^(m-1):=Nat.pow_le_pow_left ja _
      _ ≤ J^d:=by rw [←pow_mul];exact Nat.pow_le_pow_right jp (by dsimp only [d];omega)
      _ ≤ _:=by
        have side:J*d≤b:=by dsimp only [b];rw [Nat.mul_comm]
        exact_mod_cast (LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison.box (show 0≤(J:ℝ) by positivity)
          (show (J:ℝ)*(d:ℝ)≤(b:ℝ) by exact_mod_cast side))
  have δp:0<δ:=by dsimp only [δ];positivity
  have E0:0<E:=mul_pos np ep
  have M1:1<M:=by dsimp only [M];nlinarith only [mul_le_mul n1 (show 1≤c^2 from one_le_pow₀ (by linarith)) zero_le_one np.le]
  have δ1:δ≤1:=by
    apply (div_le_one (by positivity)).mpr
    have h:=mul_le_mul (pow_le_one₀ qp.le qu.le (n:=b)) (pow_le_one₀ fp.le fu.le (n:=d)) (pow_nonneg fp.le _) zero_le_one
    change q^b*f^d≤1*1 at h
    linarith only [h,cc]
  have l0:0<log (M/δ):=log_pos ((one_lt_div δp).mpr (δ1.trans_lt M1))
  have ratio:M/δ≤M/D:=div_le_div_of_nonneg_left (by linarith only [M1]) Dp reserve
  have order:=log_le_log (div_pos (by linarith only [M1]) δp) ratio
  have bound:T≤⌊δ/(32768*E*log (M/δ))⌋₊:=by
    apply (min_le_right ..).trans
    apply Nat.floor_mono
    apply (div_le_div_of_nonneg_right reserve (mul_nonneg (by positivity) (l0.le.trans order))).trans
    apply div_le_div_of_nonneg_left δp.le (by positivity)
    exact mul_le_mul_of_nonneg_left order (by positivity)
  have idx:=noTruncation (n:=n) (c:=c) nn cc E0 qp qu fp fu.le ((show 1≤T by omega).trans bound)
  let row:=fun a:ℕ=>let v:=q^a*f^d/(128*c); min (((a+d).choose d)/K^(m-1)) ⌊v/(32768*E*log (M/v))⌋₊
  have mem:b∈Finset.range (⌊log (1/E)/ρ⌋₊+1):=Finset.mem_range.mpr (Nat.lt_succ_of_le idx)
  apply le_trans (b:=row b) _ (Finset.le_sup (f:=row) mem)
  refine le_min ((min_le_left ..).trans ?_) bound
  apply (Nat.le_div_iff_mul_le (pow_pos kp _)).mpr
  simpa only [Nat.mul_comm] using cnt
end LongTails.Proofs.SeparableLogisticExactCalendar.Paired

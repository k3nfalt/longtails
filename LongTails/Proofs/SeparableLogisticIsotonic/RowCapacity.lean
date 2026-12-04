import LongTails.Proofs.SeparableLogisticIsotonic.CentralResult
import LongTails.Proofs.SeparableLogisticPracticalLower

namespace LongTails.Proofs.SeparableLogisticIsotonic.RowCapacity
open LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open CentralFactor

lemma precision {n ε z v y:ℝ} (nz:1≤n) (ep:0<ε) (eq:z=Real.log n)
    (large:10000000000≤z) (cp:1≤v) (yl:1≤y) (space:scale n v ε*y*z≤n^2) :
    -Real.log ε≤5*z := by
  let h:=scale n v ε
  obtain ⟨ge,receipt,_⟩:=Balance.crossing nz cp ep
  change n≤h at ge
  have hp:0<h:=zero_lt_one.trans_le (nz.trans ge)
  have vp:0<v:=zero_lt_one.trans_le cp
  have budget:=Balance.cap (A:=131072*h) (C:=v) (by positivity)
  have enough:=receipt.trans (mul_le_mul_of_nonneg_left budget (mul_pos hp ep).le)
  have reduce:1≤(131072*h^2*ε):=by
    apply (le_of_mul_le_mul_right (a:=v) _ vp);nlinarith only [enough]
  have hn : h≤n^2:=by
    have a: h≤h*y:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left yl hp.le
    have b: h*y≤h*y*z:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1≤z by linarith only [large]) (mul_pos hp (zero_lt_one.trans_le yl)).le
    exact a.trans (b.trans space)
  have logh:=Real.log_le_log hp hn
  rw [Real.log_pow,←eq] at logh
  have logp:=Real.log_le_log zero_lt_one reduce
  rw [Real.log_one,Real.log_mul (by positivity) ep.ne',Real.log_mul (by norm_num) (pow_ne_zero 2 hp.ne'),Real.log_pow,
    show (131072:ℝ)=2^17 by norm_num,Real.log_pow] at logp
  push_cast at logh logp
  linarith only [large,logh,logp,Real.log_two_lt_d9]

lemma persistent {p:Params} (D:Data p) (η:ℝ) {T:ℕ}
    (miss:p.ε<loss D ((stoppedStep D η)^[T] 0)) : ∀j≤T,p.ε<loss D ((stoppedStep D η)^[j] 0) := by
  intro j le
  by_contra! hit
  let v:=(stoppedStep D η)^[j] 0
  have fixed:stoppedStep D η v=v:=by unfold stoppedStep;exact ite_eq_left hit
  have split:T=(T-j)+j:=by omega
  rw [split,Function.iterate_add_apply,Function.iterate_fixed fixed] at miss
  exact miss.not_ge hit

lemma sample {p:Params} (P:Instance p) (ep:0<p.ε) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ)
    {η:ℝ} (step:0<η) {T:ℕ} (n4:4≤(p.n:ℝ)) (cp:4≤(p.R/p.γ)^2) (small:(p.n:ℝ)*p.ε≤1)
    (bound:(T:ℝ)≤(p.R/p.γ)^2*(p.n:ℝ)/2^143) :
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let C:=(p.R/p.γ)^2
  let n:ℝ:=p.n
  change 4≤n at n4
  change n*p.ε≤1 at small
  have tiny:p.ε≤1/4:=by nlinarith only [mul_le_mul_of_nonneg_right n4 ep.le,small]
  have samples:LongTails.Algorithms.SeparableLogisticPracticalScale.samples n C p.ε=n:=by
    apply min_eq_left
    exact (le_div_iff₀ ep).mpr (small.trans (le_max_left ..))
  have nn:2≤(p.n:ℕ):=by exact_mod_cast (show (2:ℝ)≤p.n by linarith only [n4])
  obtain ⟨I,fail⟩:=SeparableLogisticPracticalLower.hard P rp yp ep he nn step T (by
    apply Nat.le_floor
    unfold LongTails.Algorithms.SeparableLogisticPracticalScale.scale
    change (T:ℝ)≤max 0 (C-2)*(Real.log 2-p.ε)*LongTails.Algorithms.SeparableLogisticPracticalScale.samples n C p.ε/2^40
    rw [samples,max_eq_right (show 0≤C-2 by linarith only [cp])]
    have half:C/2≤C-2:=by linarith only [cp]
    have quarter:1/4≤Real.log 2-p.ε:=by linarith only [tiny,Real.log_two_gt_d9]
    have rel:=mul_le_mul_of_nonneg_right (mul_le_mul half quarter (by norm_num) (by linarith only [cp])) (show 0≤n by linarith only [n4])
    change (T:ℝ)≤C*n/2^143 at bound
    nlinarith only [rel,bound,Nat.cast_nonneg (α:=ℝ) T])
  exact ⟨I,persistent _ _ fail⟩

lemma hard {p:Params} (ep:0<p.ε) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ)
    {η v:ℝ} (step:0<η) (non:Nonempty (Instance p)) {T d:ℕ} :
    let z:=Real.log (p.n:ℝ)
    let C:=(p.R/p.γ)^2
    let y:=max (z^2) (C/2)
    let n:ℝ:=p.n
    let h:=scale n v p.ε
    10000000000≤z → 2147483648*z≤v → h*y*z≤n^2 → C≤2*z^4 → v≤C → VariableReserve.Fits z v C d →
    T≤⌊v/(h*p.ε*(2^(3*d+143)*boost z y))⌋₊ →
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  intro z C y n h large floor space price vc fits cnt
  have nz:1≤n:=by dsimp only [n]; exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have np:=zero_lt_one.trans_le nz
  have nl:z≤n-1:=Real.log_le_sub_one_of_pos np
  have z1:1≤z:=by linarith only [large]
  have y1:1≤y:=(one_le_pow₀ (n:=2) z1).trans (le_max_left ..)
  have v1:1≤v:=by linarith only [large,floor]
  have ge:n≤h:=(Balance.crossing nz v1 ep).1
  have hp:=np.trans_le ge
  have bp:0<boost z y:=mul_pos (pow_pos (zero_lt_one.trans_le y1) 5) (zero_lt_one.trans_le z1)
  by_cases fund:h*p.ε*n*boost z y≤1
  · exact CentralResult.hard ep he rp yp step large floor ⟨space,fund,precision nz ep rfl large v1 y1 space⟩ price vc fits cnt
  let D:ℝ:=2^(3*d+143)
  have D0:(2:ℝ)^143≤D:=pow_le_pow_right₀ (by norm_num) (by omega)
  have dp:0<D:=(by norm_num : (0:ℝ)<2^143).trans_le D0
  have den:0<h*p.ε*(D*boost z y):=mul_pos (mul_pos hp ep) (mul_pos dp bp)
  have cost: (T:ℝ)*(h*p.ε*(D*boost z y))≤v:=(le_div_iff₀ den).mp
    (((Nat.cast_le (α:=ℝ)).mpr cnt).trans (Nat.floor_le (div_nonneg (by linarith only [v1]) den.le)))
  obtain ⟨P⟩:=non
  by_cases small:n*p.ε≤1
  · apply sample P ep he rp yp step (by linarith only [nl,large]) (by linarith only [vc,floor,large]) small
    have rel: (T:ℝ)*D≤(T:ℝ)*D*(h*p.ε*n*boost z y):=by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_of_not_ge fund) (mul_nonneg (Nat.cast_nonneg _) dp.le)
    have cap:=mul_le_mul_of_nonneg_right cost np.le
    nlinarith only [rel,cap,mul_le_mul_of_nonneg_left D0 (Nat.cast_nonneg (α:=ℝ) T),mul_le_mul_of_nonneg_right vc np.le]
  · have ht:T=0:=by
      by_contra! no
      have one:1≤(T:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr no
      have enough:1≤h*p.ε:=(le_of_not_ge small).trans (mul_le_mul_of_nonneg_right ge ep.le)
      have strict:C<D*boost z y:=by
        have yy:y≤y^5:=by simpa only [pow_one] using pow_le_pow_right₀ y1 (by decide : 1≤5)
        have yz:y^5≤boost z y:=by simpa only [mul_one,boost] using mul_le_mul_of_nonneg_left z1 (pow_nonneg (zero_le_one.trans y1) 5)
        have b:C/2≤y:=le_max_right ..
        have two:C≤2*boost z y:=by linarith only [b,yy,yz]
        exact two.trans_lt (mul_lt_mul_of_pos_right (show 2<D by linarith only [D0]) bp)
      have rel:=mul_le_mul one enough (by norm_num) (Nat.cast_nonneg (α:=ℝ) T)
      have lower:=mul_le_mul_of_nonneg_right rel (mul_nonneg dp.le bp.le)
      nlinarith only [cost,lower,vc,strict]
    refine ⟨P,fun j hj=>?_⟩
    have eq:j=0:=by omega
    rw [eq,Function.iterate_zero_apply,loss_zero];exact he

end LongTails.Proofs.SeparableLogisticIsotonic.RowCapacity

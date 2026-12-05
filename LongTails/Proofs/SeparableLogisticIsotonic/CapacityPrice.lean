import LongTails.Proofs.SeparableLogisticIsotonic.RowCapacity
import LongTails.Proofs.SeparableLogisticIsotonic.CapacityScale
import LongTails.Proofs.SeparableLogisticThermalAccuracy

namespace LongTails.Proofs.SeparableLogisticIsotonic.CapacityPrice
open LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open LogisticRenewal.Thermal CapacityScale CentralFactor

lemma hard {p:Params} (ep:0<p.ε) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ)
    {η v:ℝ} (step:0<η) (non:Nonempty (Instance p)) {T d:ℕ} :
    let z:=Real.log (p.n:ℝ)
    let C:=(p.R/p.γ)^2
    let M:=max (z^2) (C/2)
    let n:ℝ:=p.n
    let t:=last n z M
    10000000000≤z → 2147483648*z≤v → C≤2*z^4 → v≤C → VariableReserve.Fits z v C d →
    T≤⌊profile n p.ε t v/(2^(3*d+143)*boost z M)⌋₊ →
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  intro z C M n t large floor price vc fits bound
  have n1:1≤n:=by dsimp only [n];exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have np:=zero_lt_one.trans_le n1
  have z1:1≤z:=by linarith only [large]
  have v1:1≤v:=by linarith only [large,floor]
  have vp:=zero_lt_one.trans_le v1
  have m1:1≤M:=(one_le_pow₀ (n:=2) z1).trans (le_max_left ..)
  have maxM:M≤z^4:=max_le (pow_le_pow_right₀ z1 (by decide : 2≤4)) (by linarith only [price])
  have priceM:=le_max_right (z^2) (C/2)
  obtain ⟨nt,space,pr⟩:=rows (n:=n) (v:=v) rfl np large m1 maxM (by linarith only [vc,priceM])
  change n≤t at nt
  change t*M*z≤n^2 at space
  have tp:=np.trans_le nt
  let W:ℝ:=envelope (131072*t) v
  have w1:1≤W:=by dsimp only [W]; exact_mod_cast Balance.one (show 1≤131072*t by linarith only [nt,n1]) v1
  have wp:=zero_lt_one.trans_le w1
  let a:=v/(t*W)
  have ap:0<a:=div_pos vp (mul_pos tp wp)
  have aq:a≤1/4:=by
    apply (div_le_iff₀ (mul_pos tp wp)).mpr
    nlinarith only [nt,pr,mul_le_mul_of_nonneg_left w1 tp.le]
  let e:=max p.ε a
  have ee:p.ε≤e:=le_max_left ..
  have ee':a≤e:=le_max_right ..
  have pos:=ep.trans_le ee
  have acc:e<Real.log 2:=max_lt he (by linarith only [aq,Real.log_two_gt_d9])
  have credit:v≤t*e*W:=by
    have c':=(div_le_iff₀ (mul_pos tp wp)).mp ee'
    linarith only [c']
  have idx:=cutoff_le n1 pos v1 credit
  have hs:scale n v e≤t:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) idx) np.le
  have cap:scale n v e*M*z≤n^2:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (zero_le_one.trans m1)) (zero_le_one.trans z1)).trans space
  have hspos:=np.trans_le (Balance.crossing n1 v1 pos).1
  have limited:profile n p.ε t v≤v/(scale n v e*e):=by
    rcases le_total a p.ε with left|right
    · rw [show e=p.ε from max_eq_left left];exact min_le_left ..
    · rw [show e=a from max_eq_right right] at hspos ⊢
      apply (min_le_right ..).trans
      apply (le_div_iff₀ (mul_pos hspos ap)).mpr
      have eq:t*a*W=v:=by dsimp only [a];field_simp
      rw [show e=a from max_eq_right right] at hs
      nlinarith only [eq,mul_le_mul_of_nonneg_right hs (mul_nonneg ap.le wp.le)]
  let q:Params:={p with ε:=e}
  obtain ⟨P⟩:=non
  let Q:Instance q:=⟨⟨P.val.x,P.val.positive⟩,P.property⟩
  have den:0<(2:ℝ)^(3*d+143)*boost z M:=by unfold boost;positivity
  have algebra:(v/(scale n v e*e))/((2:ℝ)^(3*d+143)*boost z M)=v/(scale n v e*e*((2:ℝ)^(3*d+143)*boost z M)):=by ring
  have limit:=bound.trans (Nat.floor_mono (div_le_div_of_nonneg_right limited den.le))
  rw [algebra] at limit
  obtain ⟨D,avoid⟩:=RowCapacity.hard (p:=q) pos acc rp yp step ⟨Q⟩ large floor cap price vc fits limit
  obtain ⟨I,miss⟩:=SeparableLogisticThermalAccuracy.lower ee T D (avoid T le_rfl)
  exact ⟨I,RowCapacity.persistent _ _ miss⟩

end LongTails.Proofs.SeparableLogisticIsotonic.CapacityPrice

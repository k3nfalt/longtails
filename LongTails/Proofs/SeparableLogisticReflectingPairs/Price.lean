import LongTails.Proofs.SeparableLogisticExactCalendar.Allowance

open Real LongTails.Proofs.SeparableLogisticObtuse
namespace LongTails.Proofs.SeparableLogisticReflectingPairs.PriorityStock
noncomputable section

def ratio (u e:ℝ):ℝ := (1+sqrt (e/u))^2
def weight (R:ℝ) (d i:ℕ):ℝ := R^i/R^d

lemma transfer {u e:ℝ} (up:0<u) (en:0≤e) :
    1≤ratio u e ∧ e≤u*(ratio u e-1) ∧ e*ratio u e ≤u*(ratio u e-1)^2:=by
  let v:=sqrt (e/u)
  have v0:0≤v:=sqrt_nonneg _
  have vs:v^2=e/u:=sq_sqrt (div_nonneg en up.le)
  have ident:u*v^2=e:=by rw [vs];field_simp
  change 1≤(1+v)^2 ∧ e≤u*((1+v)^2-1) ∧ e*(1+v)^2≤u*((1+v)^2-1)^2
  refine ⟨by nlinarith only [sq_nonneg v,v0],?_,?_⟩
  · rw [←ident];nlinarith only [mul_nonneg up.le v0]
  · rw [←ident]
    nlinarith only [mul_nonneg up.le (sq_nonneg v), mul_nonneg (mul_nonneg up.le v0) (sq_nonneg v)]

lemma weightBounds {R:ℝ} (r:1≤R) {i d:ℕ} (id:i≤d):
    0≤weight R d i ∧ weight R d i≤1:=by
  have rp:0<R:=zero_lt_one.trans_le r
  exact ⟨by dsimp [weight];positivity,(div_le_one (pow_pos rp _)).mpr (pow_le_pow_right₀ r id)⟩

lemma rootDrift {u e R:ℝ} (rp:0<R) (root:e≤u*(R-1)) (d:ℕ):
    weight R d 0≤(1-e-u)*weight R d 0+u*weight R d 1:=by
  dsimp [weight];simp only [pow_zero,pow_one];field_simp;nlinarith only [root]

lemma interiorDrift {u e R:ℝ} (rp:0<R) (drift:e*R≤u*(R-1)^2) (d i:ℕ):
    weight R d (i+1)≤(1-e-2*u)*weight R d (i+1)+u*weight R d i+u*weight R d (i+2):=by
  dsimp [weight];field_simp
  simp only [pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_left drift (pow_pos rp i).le]

lemma seedShare {u e:ℝ} (d:ℕ) :
    exp (-2*(d:ℝ)*sqrt (e/u))≤weight (ratio u e) d 0:=by
  have h:1≤ratio u e:=by dsimp [ratio];nlinarith only [sqrt_nonneg (e/u),sq_nonneg (sqrt (e/u))]
  have rp:0<ratio u e:=zero_lt_one.trans_le h
  have base:0<1+sqrt (e/u):=by positivity
  have logbound:log (ratio u e)≤2*sqrt (e/u):=by
    rw [ratio,log_pow];push_cast;linarith only [log_le_sub_one_of_pos base]
  dsimp [weight];rw [pow_zero,←Real.exp_log (one_div_pos.mpr (pow_pos rp _)),Real.exp_le_exp,
    one_div,Real.log_inv,Real.log_pow]
  nlinarith only [mul_le_mul_of_nonneg_left logbound (Nat.cast_nonneg d)]

end
end LongTails.Proofs.SeparableLogisticReflectingPairs.PriorityStock

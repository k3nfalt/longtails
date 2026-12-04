import LongTails.Proofs.SeparableLogisticFirstFaceJoint

namespace LongTails.Proofs.SeparableLogisticModerateFaceFormula

lemma scale {ε q v Z : ℝ} (ep : 0<ε) (eu : ε≤1) (qp : 0<q) (qu : q≤1)
    (vp : 0<v) (vu : v≤8388608*q) (zp : 0<Z) (zu : Z≤64/ε) :
    Real.log Z/Real.log (1+1/v) ≤ 201326592*(Real.log (2/ε)/Real.log (4/q)) := by
  have inv : 0<1/v := one_div_pos.mpr vp
  have hp : 0<Real.log (1+1/v) := Real.log_pos (by linarith only [inv])
  have lp : 0<Real.log (2/ε) := Real.log_pos ((lt_div_iff₀ ep).mpr (by linarith only [eu]))
  have lq : 0<Real.log (4/q) := Real.log_pos ((lt_div_iff₀ qp).mpr (by linarith only [qu]))
  have growth := one_add_mul_le_pow (show -(2:ℝ)≤1/v by linarith only [inv]) 33554432
  have dom : 4/q≤33554432*(1/v) := by
    rw [mul_one_div,div_le_div_iff₀ qp vp]
    linarith only [vu]
  change 1+(33554432:ℝ)*(1/v)≤(1+1/v)^33554432 at growth
  have raised := dom.trans ((le_add_of_nonneg_left zero_le_one).trans growth)
  have lower := Real.log_le_log (show 0<4/q by positivity) raised
  rw [Real.log_pow] at lower
  have bound := Real.log_le_log zp zu
  rw [show 64/ε=2^5*(2/ε) by ring,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at bound
  have ln2 := Real.log_le_log zero_lt_two (show 2≤2/ε from (le_div_iff₀ ep).mpr (by linarith only [eu]))
  have num : Real.log Z≤6*Real.log (2/ε) := by linarith only [bound,ln2]
  rw [div_le_iff₀ hp]
  have positive : 0≤Real.log (2/ε)/Real.log (4/q) := (div_pos lp lq).le
  have fee:=mul_le_mul_of_nonneg_right lower positive
  have factor : Real.log (4/q)*(Real.log (2/ε)/Real.log (4/q))=Real.log (2/ε) := by field_simp
  rw [factor] at fee
  push_cast at fee
  nlinarith only [num,fee]

lemma saturation {ε : ℝ} (ep : 0<ε) (eu : ε≤1) :
    Real.log (2/ε)/Real.log (4/ε)≤1 := by
  have h : 0<Real.log (4/ε) := Real.log_pos ((lt_div_iff₀ ep).mpr (by linarith only [eu]))
  apply (div_le_one h).mpr
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) ep.le)

end LongTails.Proofs.SeparableLogisticModerateFaceFormula

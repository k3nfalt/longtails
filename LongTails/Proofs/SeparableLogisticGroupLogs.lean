import LongTails.Proofs.SeparableLogisticGroupThreshold

namespace LongTails.Proofs.SeparableLogisticGroupLogs

lemma shifts {n k ε c : ℝ} (kp : 2≤k) (large : 2^30*k^4≤n) (ep : 0<ε) (eu : ε≤1)
    (near : c≤k+2) :
    let C:=k+n^2/((n-k)^2-k)
    let q:=max ε (c-C)
    let a:=max ε (c-(k+1))
    0<q ∧ q≤1 ∧
    (C+1/(128*n)≤c → Real.log (4/q)≤2*Real.log (4/a)) ∧
    (k+1+1/256≤c → Real.log (4/q)≤11) := by
  intro C q a
  have kn : 0≤k := by linarith only [kp]
  have np : 0<n := (show 0<2^30*k^4 by positivity).trans_le large
  obtain ⟨qp,_,_,shift⟩:=SeparableLogisticGroupThreshold.scale kp large
  change n*(C-(k+1))≤2*k+1/128 at shift
  let Q:=(n-k)^2-k
  have Ql : Q≤n^2 := by
    dsimp only [Q];nlinarith only [mul_le_mul_of_nonneg_right (show k≤n by
      nlinarith only [large,sq_nonneg (k^2-1),mul_le_mul_of_nonneg_right kp kn,kp]) kn,kn]
  have base : k+1≤C := by
    have y : 1≤n^2/Q := (le_div_iff₀ qp).mpr (by linarith only [Ql])
    dsimp only [C,Q] at *;linarith only [y]
  have qpos : 0<q := ep.trans_le (le_max_left _ _)
  have apos : 0<a := ep.trans_le (le_max_left _ _)
  have qu : q≤1 := max_le eu (by linarith only [near,base])
  have kstep : k^2≤k^4 := by nlinarith only [sq_nonneg (k^2-1),mul_le_mul_of_nonneg_right kp kn,kp]
  have level : k≤k^2 := by nlinarith only [mul_le_mul_of_nonneg_right kp kn,kp]
  have nk : 2048*k^2≤n := by nlinarith only [large,kstep,sq_nonneg k]
  let h:=(2*k+1)/n
  have hn : 0≤h := by dsimp only [h];positivity
  have heq : n*h=2*k+1 := by dsimp only [h];field_simp
  have sh : C-(k+1)≤h := by apply (mul_le_mul_iff_right₀ np).mp;linarith only [heq,shift]
  have sm : h≤1/512 := by apply (mul_le_mul_iff_right₀ np).mp;nlinarith only [heq,nk,level,kp]
  have card : h^2≤1/(128*n) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply (mul_le_mul_iff_right₀ np).mp
    nlinarith only [congrArg (fun z:ℝ=>z^2) heq,nk,level,kp]
  refine ⟨qpos,qu,?_,?_⟩
  · intro above
    have qh : h^2≤q := card.trans (by linarith only [above,le_max_right ε (c-C)])
    have qa : a≤q+h := max_le (by linarith only [le_max_left ε (c-C),hn])
      (by linarith only [le_max_right ε (c-C),sh])
    have aq : a^2≤4*q := by
      nlinarith only [pow_le_pow_left₀ apos.le qa 2,sq_nonneg (q-h),mul_le_mul_of_nonneg_right qu qpos.le,qh]
    have cmp : 4/q≤(4/a)^2 := by
      rw [div_pow,div_le_div_iff₀ qpos (sq_pos_of_pos apos)]
      nlinarith only [aq]
    have fee:=Real.log_le_log (by positivity : 0<4/q) cmp
    rwa [Real.log_pow,Nat.cast_ofNat] at fee
  · intro past
    have minq : 1/512≤q := by linarith only [le_max_right ε (c-C),past,sm,sh]
    have rate:=Real.log_le_log (by positivity : 0<4/q) (show 4/q≤2^11 by
      apply (div_le_iff₀ qpos).mpr;nlinarith only [minq])
    rw [Real.log_pow] at rate
    norm_num only [Nat.cast_ofNat] at rate
    linarith only [rate,Real.log_le_sub_one_of_pos zero_lt_two]

end LongTails.Proofs.SeparableLogisticGroupLogs

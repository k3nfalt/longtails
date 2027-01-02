import LongTails.Proofs.MeanLogisticList

open LongTails.Setups.SeparableLogisticLossGDExpectation MeasureTheory OracleTemplate

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {T : ℕ}

lemma lower (hp : spec.valid p) (μ : ProbabilityMeasure (Seed p)) (b : Fin 1 → ℕ)
    (hb : b 0 < depth p) :
    ∃ (I : Instance p) (O : Oracle (Point p) (Point p × Bool)),
      spec.admissible p I O ∧
      let A := gd p μ
      let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
      ¬ spec.successful p I out ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  classical
  obtain ⟨P⟩ := plan_exists hp
  let T := b 0
  let ν := (μ : Measure (Seed p))
  by_contra! good
  have ok (I : Instance p) : Integrable (risk I.val T) ν ∧
      (∫ s, risk I.val T s ∂ν) ≤ p.ε := by
    let O : Oracle (Point p) (Point p × Bool) := { answer := fun _ q _ => answer I.val q.2 }
    have ho : spec.admissible p I O := fun _ _ _ => rfl
    exact (risk_run I μ O ho b).mp (by by_contra h; exact good I O ho h)
  let f := frame hp.2 (0,false,fun _ => false)
  let A := P.base hp f
  let C := P.base hp (Plan.flip f)
  let pair := fun s => risk A.val T s + risk C.val T s
  have pi : Integrable pair ν := (ok A).1.add (ok C).1
  have ph : (∫ s, pair s ∂ν) ≤ 2*p.ε := by
    unfold pair
    rw [integral_add (ok A).1 (ok C).1]
    linarith only [(ok A).2,(ok C).2]
  have ep := hp.1.2.2.1
  have eu := hp.1.2.2.2.1
  by_cases zero : T = 0
  · have lo (s) : 2*Real.log 2 ≤ pair s := by
      have h := P.sum_bound hp f T s
      rw [zero] at h
      norm_num at h
      unfold pair
      rw [zero]
      exact h
    have a := integral_mono (integrable_const _) pi lo
    rw [integral_const, probReal_univ, one_smul] at a
    linarith
  let N := (size p : ℝ)
  have np : 0 < N := by unfold N; exact_mod_cast size_pos hp
  have hi (i) := (ok (P.sample hp i)).1
  have bi : Integrable (P.batch hp T) ν := integrable_finsetSum _ fun i _ => hi i
  have bh : (∫ s, P.batch hp T s ∂ν) ≤ 768*N*p.ε := by
    unfold Plan.batch
    rw [integral_finsetSum _ fun i _ => hi i]
    apply (Finset.sum_le_sum fun i _ => (ok (P.sample hp i)).2).trans
    rw [Finset.sum_const, Finset.card_univ, count, nsmul_eq_mul]
    simp [N]
  by_cases small : p.ε ≤ 1/2^23
  · have lo (s) : N*(4096*p.ε) ≤ P.batch hp T s := by
      have h := P.total hp hb s
      change N * Plan.charge p T _ ≤ P.batch hp T s at h
      rwa [Plan.charge, ite_eq_right zero, ite_eq_left small] at h
    have a := integral_mono (integrable_const _) bi lo
    rw [integral_const, probReal_univ, one_smul] at a
    linarith only [a,bh,mul_pos np ep]
  let Δ := Real.log 2-p.ε
  have dp : 0 < Δ := sub_pos.mpr eu
  have lo (s) : N*(2*Real.log 2 - Δ/2) ≤ N*pair s + Δ/2048*P.batch hp T s := by
    have h := Plan.compensation hp hb (lt_of_not_ge small) s
    have a := P.sum_bound hp f T s
    change _ ≤ pair s at a
    have v := P.total hp hb s
    change N * Plan.charge p T _ ≤ P.batch hp T s at v
    dsimp only at h
    unfold Δ at *
    linarith only [mul_le_mul_of_nonneg_left h np.le,
      mul_le_mul_of_nonneg_left a np.le, mul_le_mul_of_nonneg_left v dp.le]
  have h := integral_mono (integrable_const _)
    ((pi.const_mul N).add (bi.const_mul (Δ/2048))) lo
  simp only [Pi.add_apply] at h
  rw [integral_const, probReal_univ, one_smul,
    integral_add (pi.const_mul N) (bi.const_mul (Δ/2048)),
    integral_const_mul, integral_const_mul] at h
  have ee : p.ε < 1 := by linarith [Real.log_two_lt_d9]
  have e := mul_lt_mul_of_pos_left ee (mul_pos dp np)
  have a := mul_le_mul_of_nonneg_left bh dp.le
  unfold Δ at h e a
  linarith only [h,e,a,mul_le_mul_of_nonneg_left ph np.le, mul_pos (sub_pos.mpr eu) np]

end

end LongTails.Proofs.MeanLogistic

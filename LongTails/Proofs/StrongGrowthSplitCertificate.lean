import LongTails.Proofs.StrongGrowthSplitCount
import LongTails.Proofs.StrongGrowthSplitCold

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex

noncomputable def debt (p : Params) (k : ℕ) (A : ℝ) : ℝ :=
  if 16*p.R^2/p.ε ≤ A then 0 else
    max 0 (((k:ℝ) - (progress p A-progress p (initialWeight p)))/charge p)

lemma debt_nonneg (p : Params) (k : ℕ) (A : ℝ) : 0 ≤ debt p k A := by
  unfold debt
  split_ifs <;> simp

lemma debt_zero (p : Params) : debt p 0 (initialWeight p) = 0 := by simp [debt]

lemma debt_next (p : Params) (hR : 0 < p.R) (h0 : 0 < p.L0)
    (hQ : 1 ≤ confidence p) {A : ℝ} (hA : 0 < A) (k : ℕ) (v G : Space p)
    (hp : ‖v-G‖ ≤ ‖G‖/8) (hrun : A < 16*p.R^2/p.ε) :
    let a := increment p A v
    debt p (k+1) (A+a) ≤ debt p k A + 32*confidence p*a^2*‖G‖^2 := by
  let a := increment p A v
  have hq : 0 < confidence p := lt_of_lt_of_le zero_lt_one hQ
  have hj : 0 < scale p := lt_of_lt_of_le zero_lt_one (scale_ge_one p hR)
  have hc : 0 < charge p := by unfold charge; positivity
  have hgain := progress_step p hR h0 hQ hA v G hp
  change 1 ≤ progress p (A+a)-progress p A+charge p*(32*confidence p*a^2*‖G‖^2) at hgain
  have hx := debt_nonneg p k A
  change debt p (k+1) (A+a) ≤ _
  unfold debt
  rw [ite_eq_right (not_le.mpr hrun)]
  split_ifs
  · positivity
  apply max_le (by positivity)
  apply (div_le_iff₀ hc).mpr
  have hbase := le_max_right 0 (((k:ℝ) - (progress p A-progress p (initialWeight p)))/charge p)
  have hb := (div_le_iff₀ hc).mp hbase
  push_cast
  linarith only [hgain,hb]

lemma terminal_certificate (p : Params) (hR : 0 < p.R) (h0 : 0 < p.L0)
    (h1 : 0 ≤ p.L1) (hε : 0 < p.ε) (hQ : 1 ≤ confidence p)
    (f : Space p → ℝ) (u : Space p) (hu : IsMinOn f Set.univ u)
    (s : State p) (hA : 0 < s.2.1) (hbad : p.ε < f s.2.2.1-f u) :
    16*p.R^2 ≤ energy p f u s + debt p (horizon p) s.2.1 := by
  let A := s.2.1
  let U := 16*p.R^2/p.ε
  have hU : 0 < U := by dsimp [U]; positivity
  have hq : 0 < confidence p := lt_of_lt_of_le zero_lt_one hQ
  have hj : 0 < scale p := lt_of_lt_of_le zero_lt_one (scale_ge_one p hR)
  have hc : 0 < charge p := by unfold charge; positivity
  by_cases hr : U ≤ A
  · have he := (div_le_iff₀ hε).mp hr
    have := mul_le_mul_of_nonneg_left hbad.le hA.le
    have hd := debt_nonneg p (horizon p) s.2.1
    unfold energy
    change 16*p.R^2 ≤ A*p.ε at he
    nlinarith only [he,this,hd,sq_nonneg ‖s.2.2.2-u‖]
  · have hm : progress p A ≤ progress p U := by
      unfold progress
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hA (le_of_not_ge hr)) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_not_ge hr)) (by positivity))
    have hh := terminal_cost p hR h0 h1 hε hQ
    change progress p U - _ + _ < _ at hh
    have hd : 16*p.R^2 ≤ debt p (horizon p) A := by
      unfold debt
      rw [ite_eq_right hr]
      apply le_trans _ (le_max_right _ _)
      apply (le_div_iff₀ hc).mpr
      linarith
    have hgap : 0 ≤ f s.2.2.1-f u := sub_nonneg.mpr (hu (Set.mem_univ _))
    have he : 0 ≤ energy p f u s := by unfold energy; positivity
    exact hd.trans (le_add_of_nonneg_left he)

end OracleTemplate.StrongGrowthSplit

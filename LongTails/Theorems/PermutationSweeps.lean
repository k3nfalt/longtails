import LongTails.Setups.PermutationCoordinateDescent
import LongTails.Proofs.RpcdWitness
import LongTails.Proofs.RpcdIndependent

namespace LongTails.Theorems.PermutationSweeps

open OracleTemplate LongTails.Setups.PermutationCoordinateDescent LongTails.Proofs.Rpcd

def dim (p : Params) : ℕ := p.n

def s (p : Params) : ℝ := p.σ

noncomputable def M : ℝ := amplitude

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let a := 1 - s p
  let d := ((dim p : ℝ) - 1) * a
  let q := M ^ 2 + 10 * a / (1 + 31 * a)
  let K := if 1 ≤ p.ε then 0
    else if d = 0 then 1
    else if d ≤ 1/4 then ⌈Real.log (1 / p.ε) / (-Real.log (d^2 / (1-d^2)))⌉₊
    else if 9/10 ≤ s p then ⌈Real.log ((1 + 10 * dim p * a^2) / p.ε) / (-Real.log q)⌉₊ + 2
    else ⌈Real.log (((s p + dim p * a) / s p) / p.ε) / (-Real.log (1 - min (s p) (1/2)))⌉₊
  K * dim p

theorem result :
    Convergence LongTails.Setups.PermutationCoordinateDescent.spec budget := by
  unfold budget dim s M
  apply (upper_iff _).mpr
  intro p hp hε A hA
  have h := model_of_accepts p.toProblem hp A hA
  have hx := sq_pos p.x0
  have hs := hp.1
  have hu := hp.2.1
  have hn : (1:ℝ) ≤ p.n := by exact_mod_cast (NeZero.pos p.n)
  let d := ((p.n:ℝ)-1)*(1-p.σ)
  have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hu)
  rw [mean_eq]
  split
  · next he =>
      simpa only [repeats, one_mul] using mul_le_mul_of_nonneg_right he hx
  split
  · next he =>
      have hz := h.near_bound (d := d) rfl (by change d = 0 at he; rw [he]; norm_num) 1 p.x0
      apply hz.trans
      change d = 0 at he
      simpa [he] using mul_nonneg hε.le hx
  next he =>
    have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm he)
    have hl : p.σ < 1 := lt_of_le_of_ne hu (by
      intro h1
      exact he (by simp [h1]))
    split
    · next ht =>
        have hb : d^2 ≤ 1/4 := by change d ≤ 1/4 at ht; nlinarith
        have hv : 0 < 1-d^2 := by linarith
        have hh := accuracy_power (q := d^2/(1-d^2)) (by positivity)
          ((div_lt_iff₀ hv).mpr (by linarith)) (by norm_num : (0:ℝ) < 1) hε
        rw [mul_one] at hh
        exact (h.near_bound rfl hb _ _).trans (mul_le_mul_of_nonneg_right hh hx)
    split
    · next ht =>
        have hq := factor_mem (sub_nonneg.mpr hu) (by linarith)
        exact hit hq.1 (by linarith [hq.2]) (by positivity) hε hx (h.sweep_bound ht hl _ _)
    · have hq : 0 < 1 - min p.σ (1/2) := by linarith [min_le_right p.σ (1/2)]
      have ht : 1 - min p.σ (1/2) < 1 := sub_lt_self _ (lt_min hs (by norm_num))
      have ha := sub_nonneg.mpr hu
      exact hit hq ht (by positivity) hε hx (h.base_bound _ _)

end LongTails.Theorems.PermutationSweeps

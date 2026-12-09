import LongTails.TemplateLowerBound
import LongTails.Setups.GaussNewtonKrylovGain
import LongTails.Proofs.GaussNewton.InnerExecution

open OracleTemplate MeasureTheory LongTails.GaussNewtonOracle

namespace LongTails.Theorems.GaussNewtonKrylovGainLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.GaussNewtonKrylovGain.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  ⌊Real.sqrt (p.κ/8)⌋₊

theorem result : NonConvergence LongTails.Setups.GaussNewtonKrylovGain.spec budget := by
  intro p ⟨hM,hf,hκ⟩ A ha b hb
  obtain ⟨s,r,z,hn,hs,hmin,hpos,hard⟩ := GaussNewton.Chebyshev.inner_lower_bound hM hf hκ
  let I : LongTails.GaussNewtonInner.Instance (Vec p.dimension) (Vec p.dimension) :=
    ⟨r,GaussNewton.Chebyshev.diagonalCLM s,z⟩
  let O : Oracle (Option (Vec p.dimension)) (Vec p.dimension) :=
    {answer := fun _ q _ ↦ LongTails.GaussNewtonInner.product I p.M q.2}
  have eq (v) : LongTails.GaussNewtonInner.objective I p.M v =
      GaussNewton.Chebyshev.threeSquares p.M p.f I.J r v := by
    exact congrArg (fun f ↦ f/2 + ‖r+I.J v‖^2/(2*f) + p.M/2*‖v‖^2) hn
  refine ⟨I,O,⟨hn,hs,?_,?_,fun _ _ _ ↦ rfl⟩,?_⟩
  · intro v _
    change LongTails.GaussNewtonInner.objective I p.M z ≤ LongTails.GaussNewtonInner.objective I p.M v
    simp only [eq]
    exact hmin v
  · change LongTails.GaussNewtonInner.objective I p.M z < LongTails.GaussNewtonInner.objective I p.M 0
    simp only [eq]; exact hpos
  · change ¬ (∀ᵐ ω ∂((A.law : Measure _).prod (O.law : Measure _)),
      2/3*(LongTails.GaussNewtonInner.objective I p.M 0-LongTails.GaussNewtonInner.objective I p.M z) ≤
        LongTails.GaussNewtonInner.objective I p.M 0-LongTails.GaussNewtonInner.objective I p.M
          (execute O A b ω.1 ω.2))
    intro hsuc
    obtain ⟨⟨seed,ξ⟩,hit⟩ := hsuc.exists
    have bconst : b = fun _ ↦ b 0 := funext fun i ↦ congrArg b (Subsingleton.elim i 0)
    have unique : ξ = fun _ ↦ () := Subsingleton.elim _ _
    rw [unique,bconst] at hit
    simp only [eq] at hit
    have ha' := GaussNewtonJMLR.CG.reachable I p.M A ha seed (b 0)
    have hb' : (b 0 : ℝ) ≤ Real.sqrt (p.κ/8) :=
      (by exact_mod_cast hb 0 : (b 0 : ℝ) ≤ (⌊Real.sqrt (p.κ/8)⌋₊ : ℕ)).trans
        (Nat.floor_le (Real.sqrt_nonneg _))
    have lo := hard (b 0) hb' _ ha'
    let Q := GaussNewton.Chebyshev.threeSquares p.M p.f I.J r
    let out := execute O A (fun _ ↦ b 0) seed (fun _ ↦ ())
    change 2/3*(Q 0-Q z) ≤ Q 0-Q out at hit
    change Q 0-Q out ≤ 16/25*(Q 0-Q z) at lo
    change Q z < Q 0 at hpos
    linarith only [hit, lo, hpos]

end LongTails.Theorems.GaussNewtonKrylovGainLowerBound

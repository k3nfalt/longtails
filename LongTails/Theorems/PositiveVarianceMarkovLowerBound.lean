import LongTails.TemplateLowerBound
import LongTails.Setups.HighDimensionalPositiveVarianceMarkov
import LongTails.Proofs.MarkovOmissionTuning

namespace LongTails.Theorems.PositiveVarianceMarkovLowerBound

open OracleTemplate LongTails.Proofs LongTails.Proofs.MarkovOmission
open LongTails.Setups.HighDimensionalPositiveVarianceMarkov

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) :=
  fun p _ => ⌊p.τ * p.L * p.Δ * (max (4096*p.ε) p.σ)^2 / (2^56*p.ε^4)⌋₊ + 1

theorem result : NonConvergence LongTails.Setups.HighDimensionalPositiveVarianceMarkov.spec budget := by
  intro p hp A _ b hb
  have hn := hb 0
  simp only [budget, Nat.lt_succ_iff] at hn
  have he : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  rw [he]
  have hd := hp.2.2
  by_cases hσ : 4096*p.ε ≤ p.σ
  · rw [ite_eq_left hσ] at hd
    rw [max_eq_right hσ] at hn
    have hv : LongTails.Setups.MarkovSmoothNonconvex.spec.valid p :=
      ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hσ,hp.2.1,hd⟩
    obtain ⟨π,hπ⟩ := MarkovParityLower.exists_failure p hv A (b 0) hn
    exact ⟨_,_,MarkovParityOracle.admissible p hv π,hπ⟩
  · rw [ite_eq_right hσ] at hd
    obtain ⟨B⟩ := layout_exists hd
    have : NeZero (width p) := ⟨Nat.succ_ne_zero _⟩
    have : NeZero (16*(horizon p+1)) := ⟨by positivity⟩
    let c : Fin (labels p) := ⟨0,Nat.succ_pos _⟩
    have h := design p hp (b 0) (hn.trans_eq (low_limit p hp (lt_of_not_ge hσ)))
    obtain ⟨w,hw⟩ := failure B c A h
    exact ⟨_,_,admissible w _ c _ _ B h, hw⟩

end LongTails.Theorems.PositiveVarianceMarkovLowerBound

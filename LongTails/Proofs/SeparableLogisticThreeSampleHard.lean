import LongTails.Proofs.SeparableLogisticThreeSampleHot

namespace LongTails.Proofs.SeparableLogisticThreeSampleHard

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticThreeSampleModerate (cutoff)

lemma hard {p : Params} (hn : (p.n:ℕ)=3) {B η c g D L : ℝ}
    (hc : 10^9≤c) (hR : 0<p.R) (hg : 0<g) (hγ : p.R*g=p.γ) (norm : c*g^2=1)
    (bp : 0<B) (stepSize : 3*B=η*p.R^2) (ε : p.ε=Real.exp (-L)) (he : p.ε<Real.log 2)
    (deep : 16384≤D) (dl : D≤L) (accuracy : 2*Real.log c+Real.log D+Real.log L+240+D/256≤L) (T : ℕ) (cap : (T:ℝ)≤c^2*D/2^40) :
    ∃ I : Instance p,∀ j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  have large := deep.trans dl
  have cp : 0<c := by linarith only [hc]
  have tcap : (T:ℝ)≤c^2*D := by nlinarith only [cap,Nat.cast_nonneg T (α:=ℝ)]
  by_cases small : B≤cutoff c D L
  · exact SeparableLogisticThreeSampleModerate.short hn deep dl accuracy hc ε he hR hg norm hγ bp stepSize small T tcap
  apply SeparableLogisticThreeSampleHot.hot hn hc hR hg hγ norm bp stepSize (not_le.mp small).le _ deep dl accuracy T cap
  rw [ε]
  apply (Real.log_lt_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) cp.ne',Real.log_exp,Real.log_exp]
  linarith only [accuracy, Real.log_nonneg (show 1≤c by linarith only [hc]),
    Real.log_nonneg (show 1≤D by linarith only [deep]), Real.log_nonneg (show 1≤L by linarith only [large]),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]

end LongTails.Proofs.SeparableLogisticThreeSampleHard

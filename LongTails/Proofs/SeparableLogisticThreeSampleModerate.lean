import LongTails.Proofs.SeparableLogisticModerateBridge

namespace LongTails.Proofs.SeparableLogisticThreeSampleModerate

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma logL {L : ℝ} (large : 16384≤L) : Real.log L ≤ L/64 := by
  have lp : 0<L := by linarith only [large]
  have z := Real.log_le_sub_one_of_pos (div_pos lp (by norm_num : (0:ℝ)<128))
  rw [Real.log_div lp.ne' (by norm_num),show (128:ℝ)=2^7 by norm_num,Real.log_pow] at z
  norm_num only [Nat.cast_ofNat] at z
  linarith only [z,large,Real.log_two_lt_d9]


noncomputable def cutoff (c D L : ℝ) := Real.exp L/(2^20*c*D)

lemma short {p : Params} (hn : (p.n:ℕ)=3) {c D L B η g : ℝ}
    (deep : 16384≤D) (dl : D≤L) (hc : 10^9≤c)
    (hε : p.ε=Real.exp (-L)) (he : p.ε<Real.log 2) (hR : 0<p.R)
    (hg : 0<g) (norm : c*g^2=1) (hγ : p.R*g=p.γ)
    (bp : 0<B) (hη : 3*B=η*p.R^2) (small : B≤cutoff c D L) (T : ℕ)
    (ht : (T:ℝ)≤c^2*D) :
    ∃ I : Instance p,∀ t≤T,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have rn : (p.n:ℝ)=3 := by exact_mod_cast hn
  have hp : 0<p.ε := hε ▸ Real.exp_pos _
  have cp : 0<c := by linarith only [hc]
  have dp : 0<D := by linarith only [deep]
  have gsmall : g^2≤1/1000000 := by
    nlinarith only [norm,mul_le_mul_of_nonneg_right hc (sq_nonneg g)]
  have gr : g≤1/8 := by nlinarith only [gsmall,sq_nonneg (g-1/8)]
  rw [show η=B*(p.n:ℝ)/p.R^2 by rw [rn,eq_div_iff (by positivity)];linarith only [hη]]
  apply SeparableLogisticModerateHorizon.linear_horizon (k := 2) (by decide) (by omega)
    hg gr hR hγ bp hp he T
  have bcap := (le_div_iff₀ (show 0<2^20*c*D by positivity)).mp small
  have ht' := mul_le_mul_of_nonneg_right ht (mul_nonneg bp.le (sq_nonneg g))
  have product : c^2*D*(B*g^2)=B*c*D := by
    calc c^2*D*(B*g^2) = B*c*D*(c*g^2) := by ring
         _ = B*c*D := by rw [norm,mul_one]
  rw [product] at ht'
  rw [rn,hε,Real.exp_neg]
  rw [show 3*(Real.exp L)⁻¹*(2+4*(T:ℝ)*(B*g^2))=(3*(2+4*(T:ℝ)*(B*g^2)))/Real.exp L by ring,
    div_lt_one (Real.exp_pos _)]
  nlinarith only [ht',bcap,Real.add_one_le_exp L,deep,dl]

end LongTails.Proofs.SeparableLogisticThreeSampleModerate

import LongTails.Proofs.LogisticTargetLower
import LongTails.Proofs.SeparableLogisticFineProfile

open Real
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.LogisticTargetLoss

set_option exponentiation.threshold 20000 in
lemma cubic_hard {p : Params} (hp : spec.valid p)
    (fine : (p.n : ℝ) < 1/sqrt p.ε) (hn : 2^91*log (1/sqrt p.ε) ≤ (p.n : ℝ))
    (gate : max (2^91*log (1/sqrt p.ε)) ((log (1/sqrt p.ε))^3) ≤ (p.R/p.γ)^2)
    (ch : (p.R/p.γ)^2 < 1/sqrt p.ε) {η : ℝ} (hη : 0 < η) (t : ℕ)
    (ht : t ≤ ⌊(p.R/p.γ)^2*(1/sqrt p.ε)/(2^18000*exp (3*2^42))⌋₊) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨I⟩ := instance_exists hp
  obtain ⟨n5, hc, ep, eu, gp, _⟩ := hp
  let H := 1/sqrt p.ε
  let L := log H
  let c := (p.R/p.γ)^2
  let g := p.γ/p.R
  change (p.n:ℝ) < H at fine
  change 2^91*L ≤ (p.n:ℝ) at hn
  change max (2^91*L) (L^3) ≤ c at gate
  obtain ⟨cap,cube⟩ := max_le_iff.mp gate
  have l1 : 1 ≤ L := (precision ep n5 fine).1
  have rp := (SeparableLogisticNormalization.rows_scaled I gp).1
  have gg : 0 < g := div_pos gp rp
  have inv : c*g^2 = 1 := by dsimp [c,g]; field_simp
  have eqc : 1/g^2 = c := (div_eq_iff (sq_pos_of_pos gg).ne').mpr inv.symm
  have g1 : g ≤ 1 := by nlinarith only [inv,gg,sq_nonneg (g-1),
    mul_le_mul_of_nonneg_right (show 64 ≤ c from hc) (sq_nonneg g)]
  have hq : (1+L)^3 ≤ (2*L)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hx : g*(1+L)*sqrt (1+L) ≤ 4 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [mul_pow, mul_pow, sq_sqrt (by linarith)]
    nlinarith only [inv, mul_le_mul_of_nonneg_right hq (sq_nonneg g),
      mul_le_mul_of_nonneg_right cube (sq_nonneg g)]
  have discount : 3*max 0 (2^40*g*(1+L)*sqrt (1+L)-4) ≤ 3*2^42 := by
    apply mul_le_mul_of_nonneg_left (max_le (by norm_num) _) (by norm_num)
    linarith only [hx]
  have hlog : log c/H ≤ 1 := by
    apply (div_le_one (by dsimp [H]; positivity)).mpr
    exact (log_le_sub_one_of_pos (by change 64 ≤ c at hc; linarith)).trans (by change c < H at ch; linarith)
  apply SeparableLogisticFineProfile.at_scale I gg g1 rp
    (show p.R*g = p.γ by dsimp [g]; field_simp) hη ep eu
    (show p.ε*H^2 = 1 by dsimp [H]; rw [div_pow,one_pow,sq_sqrt ep.le]; field_simp)
    fine.le (by change 128*(1+L) ≤ _; linarith only [l1,hn])
    (by rw [eqc]; change 81*2^78*(1+L) ≤ c; linarith only [l1,cap]) t
  apply ht.trans (Nat.floor_mono _)
  change c*H/(2^18000*exp (3*2^42)) ≤ H/(2^18000*g^2*exp _*max 1 (log (1/g^2)/H))
  rw [eqc,max_eq_left hlog,mul_one]
  have fac : H/(2^18000*g^2*exp (3*max 0 (2^40*g*(1+L)*sqrt (1+L)-4))) =
      c*H/(2^18000*exp (3*max 0 (2^40*g*(1+L)*sqrt (1+L)-4))) := by
    rw [←eqc]; ring
  rw [show SeparableLogisticAttenuatedHorizon.distance H g = 2^40*g*(1+L)*sqrt (1+L) from rfl,fac]
  apply div_le_div_of_nonneg_left (by dsimp [c,H]; positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr discount) (by positivity)

end LongTails.Proofs.LogisticTargetLoss

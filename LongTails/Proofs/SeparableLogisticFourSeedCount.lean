import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Proofs.SeparableLogisticRepeatTuning
namespace LongTails.Proofs.SeparableLogisticFourSeedCount
noncomputable section
lemma depth {a eps Q : ℝ} {m : ℕ} (ap : 0<a) (au : a≤1/32) (ep : 0<eps)
    (hQ : Q=(1/(8*eps))^(1/100:ℝ)) (hm : 0<m)
    (cut : (m:ℝ)≤Real.log (1/eps)/(2000*Real.log (1/a))) :
    1024≤Q ∧ 2*(m:ℝ)+4≤Q ∧ 32≤a^(2*m+1)*(a/32)*Q := by
  let V:=a*Q/1024
  let L:=Real.log (1/eps)
  let l:=Real.log (1/a)
  have pq : 0<Q:=by rw [hQ];positivity
  have pv : 0<V:=by dsimp [V];positivity
  have small : 32≤1/a:=(le_div_iff₀ ap).mpr (by linarith)
  have small' : 3≤1/a:=by linarith
  have ll : 1≤l:= by
    simpa [l] using Real.log_le_log (Real.exp_pos _) ((le_of_lt Real.exp_one_lt_three).trans small')
  have m1 : 1≤(m:ℝ):=by exact_mod_cast hm
  change _≤ L/(2000*l) at cut
  have mc:=(le_div_iff₀ (by positivity : 0<2000*l)).mp cut
  have logV : Real.log V=(L-Real.log 8)/100-l-Real.log 1024:=by
    dsimp only [V,l,L];rw [hQ,Real.log_div (mul_pos ap (by positivity)).ne' (by norm_num),
      Real.log_mul ap.ne' (by positivity),Real.log_rpow (by positivity)]
    simp only [one_div,Real.log_inv,Real.log_mul (by norm_num : (8:ℝ)≠0) ep.ne'];ring
  have logtown : Real.log 1024≤10:=by
    have hh:=Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    rw [show (1024:ℝ)=2^10 by norm_num,Real.log_pow];norm_num at *;linarith only [hh]
  have low : 2*((m:ℝ)+1)*l≤Real.log V:=by
    nlinarith only [logV,Real.log_le_sub_one_of_pos (by norm_num : 0<(8:ℝ)),logtown,mc,
      mul_le_mul_of_nonneg_right m1 (by linarith : 0≤l),ll]
  have enough : (m:ℝ)+1≤Real.log V/(2*l):=(le_div_iff₀ (by positivity)).mpr (by linarith)
  have vpos : 1≤V := (Real.log_nonneg_iff pv).mp (by nlinarith only [low,mul_nonneg (show 0≤(m:ℝ) by positivity) (show 0≤l by linarith),ll])
  have logle:=Real.log_le_sub_one_of_pos pv
  have mass : (m:ℝ)+1≤V/2:=by nlinarith only [logle,low,mul_le_mul_of_nonneg_left ll (show 0≤(m:ℝ)+1 by positivity)]
  have bd:=LongTails.Proofs.SeparableLogisticRepeatTuning.bounds (d:=1) (by decide) ap (by linarith) pv (m:=m) (by simpa [l] using le_min mass enough)
  change 1024≤Q ∧ _ ∧ _
  have auq:=mul_le_mul_of_nonneg_right au pq.le
  change 1≤a*Q/1024 at vpos
  have vb : 1≤a^(2*m+1)*V := by simpa using bd.2.2
  dsimp only [V] at vb mass
  refine ⟨by linarith,by linarith,by nlinarith only [vb]⟩
end
end LongTails.Proofs.SeparableLogisticFourSeedCount

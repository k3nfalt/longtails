import LongTails.Proofs.SeparableLogisticThermalWeakPair
import LongTails.Proofs.SeparableLogisticThermalParameters

namespace LongTails.Proofs.SeparableLogisticThermalPolynomial

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTrajectory
open SeparableLogisticThermalRegion SeparableLogisticThermalPure

lemma clock {y B b m Q : ℝ} (yp : 32≤y) (bp : 0<b) (bu : b≤1) (Bp : 0<B)
    (Bcap : B≤(y^64)^3) (cal : m*B=1/16) (_qn : 0≤Q) (qcap : Q≤512*y^64) :
    let α := 1/y^4
    let μ := (width b:ℝ)*(b*m/2)
    1+2*Q/(α*μ)<(1+1/(32*α))^512 := by
  intro α μ
  have gy : 0<y := by linarith only [yp]
  have y1 : 1≤y := by linarith only [yp]
  have ap : 0<α := by dsimp [α];positivity
  have mp : 0<m := pos_of_mul_pos_left (by linarith only [cal] : 0<m*B) Bp.le
  obtain ⟨jp,_,_,lb⟩ := resources bp bu Bp cal
  have up : 0<μ := mul_pos (by exact_mod_cast jp) (div_pos (mul_pos bp mp) (by norm_num))
  have base : 4≤B*b*μ := by
    dsimp only [μ];nlinarith only [lb,congrArg (fun x : ℝ => x*((width b:ℝ)*b^2)) cal]
  have paid : 1≤B*μ := by nlinarith only [base,mul_le_mul_of_nonneg_right bu (mul_pos Bp up).le]
  have den : 1/μ≤B := (div_le_iff₀ up).mpr paid
  have ratio : 2*Q/(α*μ)≤1024*y^260 := by
    have q := mul_le_mul qcap (mul_le_mul_of_nonneg_left (den.trans Bcap) (pow_nonneg gy.le 4))
      (mul_nonneg (pow_nonneg gy.le 4) (one_div_nonneg.mpr up.le)) (by positivity)
    have eq : 2*Q/(α*μ)=2*(Q*(y^4*(1/μ))) := by dsimp only [α];field_simp
    rw [eq]
    nlinarith only [q]
  have y2 : (1024:ℝ)≤y^2 := (by norm_num : (1024:ℝ)≤32^2).trans (pow_le_pow_left₀ (by norm_num) yp 2)
  have x1 := one_le_pow₀ (n:=262) y1
  have x : 1+1024*y^260<y^263 := by
    nlinarith only [mul_le_mul_of_nonneg_right y2 (pow_nonneg gy.le 260),
      mul_le_mul_of_nonneg_right yp (pow_nonneg gy.le 262),x1]
  have low : y≤1+1/(32*α) := by
    dsimp only [α]
    field_simp
    have p := pow_le_pow_right₀ y1 (by decide : 2≤4)
    nlinarith only [p,mul_le_mul_of_nonneg_right yp gy.le]
  have goal := pow_le_pow_left₀ gy.le low 512
  have index := pow_le_pow_right₀ y1 (by decide : 263≤512)
  exact (add_le_add_right ratio 1).trans_lt (x.trans_le (index.trans goal))

end LongTails.Proofs.SeparableLogisticThermalPolynomial

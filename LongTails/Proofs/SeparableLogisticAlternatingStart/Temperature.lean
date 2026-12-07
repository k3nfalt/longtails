import LongTails.Proofs.SeparableLogisticPairedClock.Temperature
import LongTails.Proofs.SeparableLogisticShadowScale

open LongTails.Proofs.SeparableLogisticPairedClock.Geometry
open LongTails.Proofs.SeparableLogisticShadowScale
namespace LongTails.Proofs.SeparableLogisticAlternatingStart

lemma heat {a Q B:ℝ} (qp:1024 ≤ Q) (aff:4 ≤ a*Q) (au:a ≤ 1) (hot:Q^8 ≤ B)
    (t r:ℕ) (tq:(t:ℝ)+4 ≤ Q) (rq:(r:ℝ)+2 ≤ Q) :
    let δ:=1/Q^2
    let V:=(a/4)*δ/4
    let H:=Real.exp (-(B*V))
    (∀m heatThreshold:ℝ, 0 ≤ m → m ≤ Q^2 → 2*V ≤ heatThreshold → m*Real.exp (-(B*heatThreshold)) ≤ H) ∧
    H ≤ 1/(100*Q^2) ∧
    (t:ℝ)*(2*Real.log (2/δ)/B) ≤ min ((1/64)/2) (min (a*δ/4) (min δ (1/4))) ∧
    Real.log (2/δ)/B ≤ δ/2 ∧
    ∃e:ℕ→ℝ,H ≤ e 0 ∧ (∀j,H+(1+(r:ℝ)*B)*e j+(r:ℝ)*Real.exp (-(B*a*δ/4)) ≤ e (j+1)) ∧
    ∀j ≤ t,B*e j ≤ δ/8 ∧ (r:ℝ)*e j ≤ (1/64)/4 := by
  intro δ V H
  have q0 : 0<Q := by linarith
  have q1 : 1 ≤ Q := by linarith
  have b1 : 1 ≤ B := (one_le_pow₀ q1).trans hot
  have bp : 0<B := by linarith
  have ap : 0<a := pos_of_mul_pos_left (by linarith:0<a*Q) q0.le
  have dpos : 0<δ := by dsimp [δ];positivity
  have dz:δ*Q^2=1 := div_mul_cancel₀ _ (sq_pos_of_pos q0).ne'
  have qsq : (1024:ℝ)^2 ≤ Q^2 := pow_le_pow_left₀ (by norm_num) qp 2
  have tiny : δ ≤ 1/128 := by dsimp [δ];apply one_div_le_one_div_of_le (by norm_num);nlinarith only [qsq]
  have Vp:0<V := by dsimp [V];positivity
  have vf:V ≤ a*δ/8 := by dsimp [V];nlinarith only [mul_nonneg ap.le dpos.le]
  have td:=temperature (f:=a/4) qp (by linarith) (by linarith) (Nat.cast_nonneg t) tq hot
  obtain ⟨lg,s1,s2⟩:=td
  have expq : 100*Q^2 ≤ Real.exp (B*V) := by
    have s8:=mul_le_mul_of_nonneg_right hot Vp.le
    have ga:=mul_le_mul_of_nonneg_right aff (pow_nonneg q0.le 5)
    have q4:=pow_le_pow_left₀ (show (0:ℝ) ≤ 1024 by norm_num) qp 3
    have gq:=mul_le_mul_of_nonneg_right (show 400 ≤ Q^3 by nlinarith only [q4]) (sq_nonneg Q)
    have ie : Q^8*V=a*Q^6/16 := by dsimp [V,δ];field_simp;ring
    rw [ie] at s8
    linarith only [Real.add_one_le_exp (B*V),s8,show 4*Q^5 ≤ a*Q^6 by linear_combination ga,show 400*Q^2 ≤ Q^5 by linear_combination gq]
  have epos := Real.exp_pos (B*V)
  have hcap : H ≤ 1/(100*Q^2) := by
    dsimp [H];rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) expq
  have hp : 0 ≤ Real.log (2/δ) := Real.log_nonneg ((le_div_iff₀ dpos).mpr (by linarith))
  have lg' : (t:ℝ)*(2*Real.log (2/δ)/B) ≤ 2*V := by
    have cmp : 2/δ ≤ 8*Q^2*B := by dsimp [δ];field_simp;nlinarith [mul_le_mul_of_nonneg_left b1 (sq_nonneg Q)]
    have small:=Real.log_le_log (by positivity:0<2/δ) cmp
    rw [←mul_div_assoc,div_le_iff₀ bp]
    have prod:=mul_le_mul_of_nonneg_left small (show 0 ≤ (t:ℝ)+4 by positivity)
    change ((t:ℝ)+4)*Real.log (8*Q^2*B) ≤ B*V at lg
    nlinarith only [lg,prod,hp]
  have cap : (t:ℝ)*(2*Real.log (2/δ)/B) ≤ min ((1/64)/2) (min (a*δ/4) (min δ (1/4))) :=le_min (s1.trans (show δ≤(1/64)/2 by linarith only [tiny])) (le_min (lg'.trans (by linarith)) (le_min s1 (s1.trans (by linarith))))
  refine ⟨?_,hcap,cap,s2,?_⟩
  · intro m heatThreshold mn mq lt
    have z:=Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left lt bp.le))
    calc
      _  ≤  m*Real.exp (-(B*(2*V))) := mul_le_mul_of_nonneg_left z mn
      _ = (m/Real.exp (B*V))*H := by dsimp [H];rw [show -(B*(2*V))= -(B*V)+ -(B*V) by ring,Real.exp_add,Real.exp_neg,div_eq_mul_inv];ring
      _  ≤  H := mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one epos).mpr (by nlinarith [sq_nonneg Q]))
  · have c1 : Real.exp (-(B*a*δ/4)) ≤ H := by apply Real.exp_le_exp.mpr;nlinarith [mul_le_mul_of_nonneg_left vf bp.le]
    have z8 : 8 ≤ δ*(8*Q^2) := by nlinarith only [dz]
    apply initialized_errors t b1 (by nlinarith only [qsq]) (Nat.cast_nonneg r) (by nlinarith only [rq,qsq,sq_nonneg (Q-1)]) z8
      (by nlinarith only [qsq]) (Real.exp_pos _).le (by positivity) _ lg
    change H+(r:ℝ)*Real.exp (-(B*a*δ/4))≤((r:ℝ)+1)*H
    nlinarith only [mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg r:0 ≤ (r:ℝ))]
end LongTails.Proofs.SeparableLogisticAlternatingStart

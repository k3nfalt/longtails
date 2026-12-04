import LongTails.Proofs.SeparableLogisticThermalContact

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalMotion

open SeparableLogisticTriplePair SeparableLogisticTripleScores SeparableLogisticTrajectory

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B b m : ℝ}

lemma single (z : Rows x g) (e : Fin 3≃ι) (t : ℕ) (gp : 0≤g) (mp : 0<m) (bp : 0<b)
    (len : b≤z.l (e 0) ∧ b≤z.l (e 1)) (active : m≤∑ i,weight x B t i)
    (cold : 256*weight x B t (e 2)≤angle z e*(b*m))
    (dp : 0≤angle z e) :
    let q (i : Fin 3) := weight x B t (e i)
    let P := z.l (e 0)*q 0+z.l (e 1)*q 1
    b*m/2≤P ∧ 64*mass z B t (t+1) (e 2)≤angle z e*(b*m/2) ∧
      angle z e*P/2≤pairScore z e B (t+1)-pairScore z e B t ∧ b*m/2≤z.used B (t+1)-z.used B t := by
  intro q P
  have du : angle z e≤2 := by dsimp only [angle];linarith only [(abs_le.mp (corr z (e 0) (e 1))).2]
  have bu : b≤1 := len.1.trans (z.len _).2
  have qn (i : Fin 3) : 0≤q i := Real.sigmoid_nonneg _
  have form (i : Fin 3) : mass z B t (t+1) (e i)=z.l (e i)*q i := by
    simp [mass,coeff,Finset.sum_range_succ,q,mul_comm]
  let F := mass z B t (t+1) (e 2)
  have fn : 0≤F := by dsimp only [F];rw [form];exact mul_nonneg (gp.trans (z.len _).1) (qn 2)
  have fu : F≤q 2 := by dsimp only [F];rw [form];exact mul_le_of_le_one_left (qn 2) (z.len _).2
  rw [sum_three e] at active
  change m≤q 0+q 1+q 2 at active
  change 256*q 2≤angle z e*(b*m) at cold
  have cm : q 2≤m/2 := by
    nlinarith only [cold,mul_le_mul_of_nonneg_right du (mul_pos bp mp).le,
      mul_le_mul_of_nonneg_right bu mp.le,mp]
  have count : b*m/2≤P := by
    dsimp only [P]
    nlinarith only [mul_le_mul_of_nonneg_left active bp.le,mul_le_mul_of_nonneg_left cm bp.le,
      mul_le_mul_of_nonneg_right len.1 (qn 0),mul_le_mul_of_nonneg_right len.2 (qn 1)]
  have leak : 64*F≤angle z e*(b*m/2) := by linarith only [cold,fu,qn 2]
  have masssum := total_mass z B t (t+1)
  rw [sum_three e,form 0,form 1] at masssum
  change P+F=_ at masssum
  have move := pair_motion z e B t (t+1)
  change pairScore z e B (t+1)=pairScore z e B t+angle z e*((z.used B (t+1)-z.used B t)-F)+_*F at move
  rw [←masssum,add_sub_cancel_right] at move
  have c := add_le_add (abs_le.mp (corr z (e 2) (e 0))).1 (abs_le.mp (corr z (e 2) (e 1))).1
  refine ⟨count,leak,?_,by linarith only [masssum,fn,count]⟩
  nlinarith only [move,mul_le_mul_of_nonneg_right c fn,leak,mul_le_mul_of_nonneg_left count dp,fn]

lemma sums (z : Rows x g) (e : Fin 3≃ι) (s k : ℕ) (gp : 0≤g) (mp : 0<m) (bp : 0<b)
    (len : b≤z.l (e 0) ∧ b≤z.l (e 1)) (active : ∀ j<k,m≤∑ i,weight x B (s+j) i)
    (cold : ∀ j<k,256*weight x B (s+j) (e 2)≤angle z e*(b*m)) (dp : 0≤angle z e) :
    (k:ℝ)*(b*m/2)≤z.used B (s+k)-z.used B s ∧
      64*mass z B s (s+k) (e 2)≤angle z e*((k:ℝ)*(b*m/2)) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    obtain ⟨h₀,h₁⟩ := ih (fun j hj => active j (by omega)) (fun j hj => cold j (by omega))
    have r := single z e (s+k) gp mp bp len (active k (by omega)) (cold k (by omega)) dp
    have pay := r.2.2.2
    have leak := r.2.1
    rw [Nat.cast_succ,←Nat.add_assoc]
    refine ⟨by linarith only [pay,h₀],?_⟩
    have add : mass z B s (s+k+1) (e 2)=mass z B s (s+k) (e 2)+mass z B (s+k) (s+k+1) (e 2) := by
      dsimp only [mass];ring
    rw [add]
    linarith only [leak,h₁]

end LongTails.Proofs.SeparableLogisticThermalMotion

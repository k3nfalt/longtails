import LongTails.Proofs.SeparableLogisticFourthCriticalHitting
import LongTails.Proofs.SeparableLogisticSparseJointLower
import LongTails.Proofs.SeparableLogisticAccuracyRange

namespace LongTails.Proofs.SeparableLogisticFourthCriticalRange

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticFourthRate (count)
open LongTails.Algorithms.SeparableLogisticFourthCriticalRate

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (large : (10:ℝ)^6≤p.n) (near : (p.R/p.γ)^2≤3+(p.n:ℝ)^2/(((p.n:ℝ)-3)^2-3)+min (1/(100*(p.n:ℝ))) ((p.n:ℝ)*p.ε/2^22)) (acc : (p.n:ℝ)*p.ε≤1)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let K:=⌈64*((p.n:ℝ)+Real.log (2/p.ε))⌉₊
    0<rate p ∧ ∀ (s : (gd p (rate p)).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p (rate p)) (fun _=>K) s ξ)≤p.ε := by
  intro K
  have n1 : (1:ℝ)≤p.n := by exact_mod_cast p.n.pos
  have np : (0:ℝ)<p.n := by linarith only [n1]
  have ee : p.ε≤1 := by linarith only [he,Real.log_le_sub_one_of_pos zero_lt_two]
  let L:=Real.log (2/p.ε)
  have lp : 0<L := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith only [ee]))
  have hh:=Real.one_sub_inv_le_log_of_pos (by norm_num : 0<(3/2:ℝ))
  norm_num at hh
  have log3 : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have offset : Real.log 10≤9 := by have h:=Real.log_le_sub_one_of_pos (by norm_num : 0<(10:ℝ));linarith only [h]
  have num : Real.log (20/p.ε)=L+Real.log 10 := by
    dsimp only [L];rw [←Real.log_mul (by positivity) (by norm_num)];congr 1;ring
  have ratio : Real.log (20/p.ε)/Real.log (3/2)≤3*(L+9) := (div_le_iff₀ log3).mpr (by
    have bound:=mul_le_mul_of_nonneg_right hh (show 0≤3*(L+9) by linarith only [lp])
    linarith only [num,offset,bound])
  have bound := (Nat.floor_le (div_nonneg (Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [ee]))) log3.le)).trans ratio
  have enough : count p≤K := by
    unfold count
    dsimp only
    rw [min_eq_right (by linarith only [acc] : (p.n:ℝ)*p.ε/2≤1/2),
      show 10*(p.n:ℝ)/((p.n:ℝ)*p.ε/2)=20/p.ε by field_simp;ring]
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    apply le_trans _ (Nat.le_ceil _)
    change _≤64*((p.n:ℝ)+L)
    linarith only [bound,large,lp]
  let C:=3+(p.n:ℝ)^2/(((p.n:ℝ)-3)^2-3)
  let c:=(p.R/p.γ)^2
  change c≤C+min (1/(100*(p.n:ℝ))) ((p.n:ℝ)*p.ε/2^22) at near
  have left:=min_le_left (1/(100*(p.n:ℝ))) ((p.n:ℝ)*p.ε/2^22)
  have right:=min_le_right (1/(100*(p.n:ℝ))) ((p.n:ℝ)*p.ε/2^22)
  have cap:=(SeparableLogisticFourthReturn.shape large).2.2
  change (p.n:ℝ)*(C-4)≤601/100 at cap
  have range : (p.n:ℝ)*(c-4)≤61/10 := by
    have tilt:=mul_le_mul_of_nonneg_left (show c-C≤1/(100*(p.n:ℝ)) by linarith only [near,left]) np.le
    have cancel : (p.n:ℝ)*(1/(100*(p.n:ℝ)))=1/100 := by field_simp
    rw [cancel] at tilt;nlinarith only [tilt,cap]
  have gap : c≤C+(min (1/2) ((p.n:ℝ)*p.ε/2))/2^21 := by
    rw [min_eq_right (by linarith only [acc] : (p.n:ℝ)*p.ε/2≤1/2)]
    linarith only [near,right]
  obtain ⟨pos,hit⟩:=SeparableLogisticFourthCriticalHitting.hit D hγ hε large range gap
  refine ⟨pos,fun s ξ=>?_⟩
  rw [execute_stopped p D (rate p) O hO]
  exact SeparableLogisticAccuracyRange.stopped_later _ _ enough hit

end LongTails.Proofs.SeparableLogisticFourthCriticalRange

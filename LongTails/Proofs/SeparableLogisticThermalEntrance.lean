import LongTails.Proofs.SeparableLogisticThermalModel
import LongTails.Proofs.SeparableLogisticThermalCharge
import LongTails.Proofs.SeparableLogisticStableTail

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalEntrance

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticTrajectory SeparableLogisticExecution
open SeparableLogisticNormalization SeparableLogisticTripleScores SeparableLogisticThermalModel
open SeparableLogisticThermalParameters

lemma prefix_run {p : Params} (D : Instance p) (γp : 0<p.γ) (hn : (p.n:ℕ)=3)
    {B y : ℝ} (yp : 32≤y) (lp : y^64≤B) (up : B≤(y^64)^3)
    (eq : p.γ/(2*p.R)=1/y^32) (K : ℕ)
    (miss : ∀ j<K,1/8<B*(p.n:ℝ)*loss D.val ((step D.val (B*(p.n:ℝ)/p.R^2))^[j] 0)) :
    ∃ (x : Fin p.n→Point p) (z : Rows x (1/y^32)),Model z y B (1/(16*B)) (threshold B y) (level B y) ∧
      total x B K≤512*y^64 ∧ ∀ j<K,1/(16*B)≤∑ i,weight x B j i := by
  obtain ⟨hR,x,u,unit,norm,sep,form⟩ := rows_scaled D γp
  have y0 : 0<y := by linarith only [yp]
  have y1 : 1≤y := by linarith only [yp]
  have Bp := (pow_pos y0 64).trans_le lp
  have B1 := (one_le_pow₀ (n:=64) y1).trans lp
  have gp : 0<1/y^32 := by positivity
  change ∀ i,p.γ/(2*p.R)≤⟪u,x i⟫ at sep
  rw [eq] at sep
  have npos : (0:ℝ)<p.n := by exact_mod_cast p.n.pos
  have mpos : 0<1/(16*B) := by positivity
  have cal : B*(1/(16*B))=1/16 := by field_simp
  have active (j : ℕ) (jk : j<K) : 1/(16*B)≤∑ i,weight x B j i := by
    have hf := miss j jk
    rw [path_scaled D.val x hR.ne' form B j] at hf
    unfold loss at hf
    simp_rw [score_scaled D.val x hR.ne' form] at hf
    let L := ∑ i,Real.log (1+Real.exp (-(B*⟪point x B j,x i⟫)))
    change 1/8<B*(p.n:ℝ)*(L/(p.n:ℝ)) at hf
    have ea : B*(p.n:ℝ)*(L/(p.n:ℝ))=B*L := by field_simp
    rw [ea] at hf
    have f : (Fintype.card (Fin p.n):ℝ)*(1/(8*B*(p.n:ℝ)))<L := by
      rw [Fintype.card_fin]
      have rhs : (p.n:ℝ)*(1/(8*B*(p.n:ℝ)))=1/(8*B) := by field_simp
      rw [rhs,div_lt_iff₀ (by positivity)];linarith only [hf]
    have a := mass_of_failure x B (1/(8*B*(p.n:ℝ))) j f
    rw [Fintype.card_fin] at a
    have id : (p.n:ℝ)*(1/(8*B*(p.n:ℝ)))/2=1/(16*B) := by field_simp;ring
    have small : 1/(16*B)≤1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith only [B1]
    simpa only [id,min_eq_right small] using a
  have total := total_bound_factor (c:=32) x u B gp unit sep norm mpos Bp (by norm_num)
    (by rw [cal];norm_num) K active
  rw [Fintype.card_fin,show (p.n:ℝ)=3 by exact_mod_cast hn] at total
  have den : 1/(1/y^32)^2=y^64 := by field_simp
  have cap : SeparableLogisticTrajectory.total x B K≤512*y^64 := by
    calc
      _≤_ := total
      _=99*(1/(1/y^32)^2) := by ring
      _≤_ := by rw [den];nlinarith only [pow_nonneg y0.le 64]
  obtain ⟨v⟩ := rows x u gp norm unit sep
  obtain ⟨z,_,_,dual⟩ := SeparableLogisticThermalCharge.raw_dual v gp unit.le sep
  exact ⟨x,z,⟨yp,lp,up,rfl,rfl,rfl,rfl,⟨u,unit,sep⟩,dual B⟩,cap,active⟩

end LongTails.Proofs.SeparableLogisticThermalEntrance

import LongTails.Proofs.SeparableLogisticMixedWalk
import LongTails.Proofs.SeparableLogisticMixedData
import LongTails.Proofs.SeparableLogisticActiveData
import LongTails.Proofs.SeparableLogisticNormalization

namespace LongTails.Proofs.SeparableLogisticThreeSamplePhysical

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticMixedEpoch SeparableLogisticMixedWalk SeparableLogisticMixedRows
open SeparableLogisticMixedData SeparableLogisticTrajectory
open scoped RealInnerProductSpace

lemma execution {p : Params} (hn : (p.n:ℕ)=3) {f : Frame} {B η m ξ : ℝ} (hm : 0≤f.m) (hs : 0≤f.s)
    (hR : 0<p.R) (stepSize : 3*B=η*p.R^2) (drop : 3*p.ε<m-ξ)
    {J T : ℕ} (length : T<J)
    (fail : ∀ X : ℕ→Fin 3→ℝ, X 0=0 → (∀ t,X (t+1)=exactStep f B (X t)) →
      ∀ s : Fin J,∃ a,m-ξ≤sigmoidAt B (X s) a) :
    ∀ j≤T,p.ε < loss (observations hn f) ((stoppedStep (observations hn f) η)^[j] 0) := by
  let D := observations hn f
  let e := ind hn
  let x (i : Fin p.n) := embed hn (row f (e.symm i))
  let X (j : ℕ) (i : Fin 3) := ⟪point x B j,x (e i)⟫
  have rn : (p.n:ℝ)=3 := by exact_mod_cast hn
  have eq : η=B*(p.n:ℝ)/p.R^2 := by rw [rn,eq_div_iff (by positivity)];linarith only [stepSize]
  have G (i j : Fin 3) : ⟪x (e i),x (e j)⟫=gram f i j := by
    dsimp only [x];rw [e.symm_apply_apply,e.symm_apply_apply,LinearIsometry.inner_map_map,row_gram f hm hs]
  have start : ∀ i,X 0 i=scores f ⟨0,0,0⟩ i := by
    intro i;fin_cases i <;> simp [X,point,scores,Frame.score₂,Frame.score₃]
  have stepX (j : ℕ) : X (j+1)=exactStep f B (X j) := by
    funext i
    change ⟪point x B j+_,x (e i)⟫=_
    rw [inner_add_left,sum_inner]
    simp only [real_inner_smul_left]
    rw [←e.sum_comp (fun a => Real.sigmoid (-(B*⟪point x B j,x a⟫))*⟪x a,x (e i)⟫)]
    simp only [G];rfl
  have init : X 0=0 := by
    funext i;rw [start i];fin_cases i <;> simp [scores,Frame.score₂,Frame.score₃]
  have miss := fail X init stepX
  have raw (j : ℕ) (hj : j≤T) : p.ε<loss D ((step D η)^[j] 0) := by
    obtain ⟨i,wt⟩ := miss ⟨j,by omega⟩
    have h := SeparableLogisticActiveData.row_loss D ((B/p.R) • point x B j) (e i)
    rw [SeparableLogisticNormalization.score_scaled D x hR.ne' (signed_data hn f) B] at h
    rw [eq,SeparableLogisticNormalization.path_scaled D x hR.ne' (signed_data hn f)]
    rw [rn] at h
    change Real.sigmoid (-(B*⟪point x B j,x (e i)⟫))/3≤_ at h
    change m-ξ≤Real.sigmoid (-(B*⟪point x B j,x (e i)⟫)) at wt
    linarith only [wt,drop,h]
  intro j hj
  rw [stopped_of_miss D η j (fun i hi => raw i (by omega))]
  exact raw j hj

end LongTails.Proofs.SeparableLogisticThreeSamplePhysical

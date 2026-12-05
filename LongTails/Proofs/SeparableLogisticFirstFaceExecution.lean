import LongTails.Proofs.SeparableLogisticFirstFaceSeparator
import LongTails.Proofs.SeparableLogisticFirstFaceHorizon
import LongTails.Proofs.SeparableLogisticFirstFaceTuning

namespace LongTails.Proofs.SeparableLogisticFirstFaceExecution

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open SeparableLogisticExecution SeparableLogisticTrajectory SeparableLogisticNormalization
open scoped RealInnerProductSpace

noncomputable def scale (p : Params) : ℝ :=
  let n := (p.n:ℝ)
  let c := (p.R/p.γ)^2
  let C := 2+n^2/((n-2)^2-2)
  let T := (4096*(p.n:ℕ)+3:ℕ)
  let m := min (1/2) (n*p.ε/2)
  let τ := min (1/128) ((C-c)/10^5)
  let κ := min τ (1/(100*n))
  let θ := min (κ*m/(8*n)) (τ/(4*n*((T:ℝ)+1)))
  max (2*n/m) (max (128/θ) (max (4/(θ*κ*m)) (4/(θ*τ))))

lemma success {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε)
    (large : (10:ℝ)^6≤p.n)
    (gap : (p.R/p.γ)^2<2+(p.n:ℝ)^2/(((p.n:ℝ)-2)^2-2))
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let η := scale p*(p.n:ℝ)/p.R^2
    0<η ∧ ∀ (s : (gd p η).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p η) (fun _=>4096*(p.n:ℕ)+3) s ξ) ≤ p.ε := by
  obtain ⟨hR,x,_,_,hx,_,hr⟩ := rows_scaled D hγ
  obtain ⟨u,hu,sep⟩ := SeparableLogisticFirstFaceSeparator.exact_margin D hγ
  let n := (p.n:ℝ)
  let c := (p.R/p.γ)^2
  let C := 2+n^2/((n-2)^2-2)
  let T := (4096*(p.n:ℕ)+3:ℕ)
  let m := min (1/2) (n*p.ε/2)
  let τ := min (1/128) ((C-c)/10^5)
  let κ := min τ (1/(100*n))
  let θ := min (κ*m/(8*n)) (τ/(4*n*((T:ℝ)+1)))
  let B := scale p
  have np : 0<n := by dsimp [n];exact_mod_cast p.n.pos
  have mp : 0<m := lt_min (by norm_num) (by positivity)
  obtain ⟨bp,tp,tau,tau1,price,kp,ku,smallK,kt,heat,window,therm,size,coal,paid⟩ :=
    SeparableLogisticFirstFaceTuning.tune (by linarith only [large] : 1≤n) gap mp (Nat.cast_nonneg T : 0≤(T:ℝ))
  change 0<B at bp
  intro η
  refine ⟨by change 0<B*n/p.R^2;positivity,fun s ξ=>?_⟩
  rw [execute_stopped p D η O hO]
  suffices hit : ∃ j<T,loss D.val ((step D.val η)^[j] 0) ≤ p.ε by
    obtain ⟨j,hj,hs⟩ := hit
    exact stopped_reaches _ _ hj.le hs
  by_contra! miss
  have mass (t : ℕ) (ht : t<T) : m≤∑ i,weight x B t i := by
    have h := miss t ht
    rw [path_scaled D.val x hR.ne' hr B t] at h
    unfold loss at h
    simp_rw [score_scaled D.val x hR.ne' hr B] at h
    rw [lt_div_iff₀ np] at h
    simpa [m,n,Fintype.card_fin] using mass_of_failure x B p.ε t (by simpa [mul_comm] using h)
  have sep' (i) : p.γ/p.R≤⟪u,x i⟫ := by
    have h := sep i
    rw [hr i,real_inner_smul_right] at h
    exact (div_le_iff₀ hR).mpr (by linarith only [h])
  exact SeparableLogisticFirstFaceHorizon.impossible x u hu hx (div_pos hγ hR)
    (sq_pos_of_pos (div_pos hR hγ)) (by field_simp) sep' large bp tp mp tau tau1 price
    kp ku smallK kt heat window therm size coal rfl paid mass

end LongTails.Proofs.SeparableLogisticFirstFaceExecution

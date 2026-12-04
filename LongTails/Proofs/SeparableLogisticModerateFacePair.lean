import LongTails.Algorithms.SeparableLogisticPrecisionRates
import LongTails.Proofs.SeparableLogisticModerateFaceCommon
import LongTails.Proofs.SeparableLogisticSparseJointLower

namespace LongTails.Proofs.SeparableLogisticModerateFacePair

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open SeparableLogisticExecution

lemma persist {p : Params} (D : Data p) (η : ℝ) {t T : ℕ} (le : t≤T)
    (hit : loss D ((stoppedStep D η)^[t] 0)≤p.ε) :
    loss D ((stoppedStep D η)^[T] 0)≤p.ε := by
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le le
  rw [hd,Nat.add_comm,Function.iterate_add_apply,Function.iterate_fixed (f:=stoppedStep D η)
    (by simp [stoppedStep,hit] : stoppedStep D η ((stoppedStep D η)^[t] 0)=(stoppedStep D η)^[t] 0)]
  exact hit

export LongTails.Algorithms.SeparableLogisticPrecisionRates.Transition (rate)

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (large : (14:ℝ)≤p.n)
    (hc : 3≤(p.R/p.γ)^2) (cu : (p.R/p.γ)^2≤16/5) (acc : (p.n:ℝ)*p.ε≤1)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    0<rate p ∧ ∀ (s : (gd p (rate p)).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p (rate p)) (fun _=>SeparableLogisticModerateFaceCommon.budget p) s ξ)≤p.ε := by
  obtain ⟨hR,_⟩:=SeparableLogisticNormalization.rows_scaled D hγ
  have costs:=SeparableLogisticModerateFaceCommon.sizes hε large hc cu acc
  dsimp only at costs
  by_cases band : (p.n:ℝ)*((p.R/p.γ)^2-(2+(p.n:ℝ)^2/(((p.n:ℝ)-2)^2-2)))≤1/10000
  · rw [show rate p=SeparableLogisticModerateFaceJoint.scale p*(p.n:ℝ)/p.R^2 by exact ite_eq_left band]
    rw [ite_eq_left band] at costs
    obtain ⟨pos,hh⟩:=SeparableLogisticModerateFaceJoint.success D hγ hε large hc cu band O hO
    refine ⟨pos,fun s ξ=>?_⟩
    rw [execute_stopped]
    · apply persist _ _ costs
      have h:=hh s ξ
      rwa [execute_stopped p D (SeparableLogisticModerateFaceJoint.scale p*(p.n:ℝ)/p.R^2) O hO (SeparableLogisticModerateFaceJoint.count p) s ξ] at h
    · exact hO
  · rw [show rate p=LogisticUniformSparseHitting.rate p by exact ite_eq_right band]
    rw [ite_eq_right band] at costs
    obtain ⟨pos,hit⟩:=LogisticUniformSparseHitting.hit D hR hγ hε hc cu
    refine ⟨pos,fun s ξ=>?_⟩
    rw [execute_stopped p D (LogisticUniformSparseHitting.rate p) O hO (SeparableLogisticModerateFaceCommon.budget p) s ξ]
    exact persist _ _ costs hit

noncomputable def lowerCount (p : Params) : ℕ :=
  let n:ℝ:=p.n
  let C:=2+n^2/((n-2)^2-2)
  let q:=max p.ε ((p.R/p.γ)^2-C)
  ⌊(n+Real.log (2/p.ε)/Real.log (4/q))/65536⌋₊

lemma lower {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (large : (14:ℝ)≤p.n) (hc : 3≤(p.R/p.γ)^2) (cu : (p.R/p.γ)^2≤16/5)
    (acc : (p.n:ℝ)*p.ε<Real.log 2) (η : ℝ) (hη : 0<η) :
    ∃ I : Instance p,∀ j≤lowerCount p,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  obtain ⟨hR,_⟩:=SeparableLogisticNormalization.rows_scaled D hγ
  let n:ℝ:=p.n
  let k:ℕ:=(p.n:ℕ)-2
  let c:=(p.R/p.γ)^2
  let C:=2+n^2/((n-2)^2-2)
  have h6 : (6:ℝ)≤p.n := by linarith only [large]
  have six : 6≤(p.n:ℕ) := by exact_mod_cast h6
  have hk : 4≤k := by dsimp only [k];omega
  have kn : 2+k=(p.n:ℕ) := by dsimp only [k];omega
  have kk : (k:ℝ)+2=n := by dsimp only [n];exact_mod_cast (show k+2=(p.n:ℕ) by omega)
  by_cases small : c-C≤p.ε
  · have ee : p.ε≤1 := by linarith only [he,Real.log_le_sub_one_of_pos zero_lt_two]
    have sat:=SeparableLogisticModerateFaceFormula.saturation hε ee
    apply LogisticUniformSparseJointLower.linear hk kn hR hγ he acc hc η hη
    change (⌊(n+Real.log (2/p.ε)/Real.log (4/max p.ε (c-C)))/65536⌋₊:ℝ)≤n/12
    rw [max_eq_left small]
    have ratio : 0≤Real.log (2/p.ε)/Real.log (4/p.ε) := div_nonneg
      (Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [ee])))
      (Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [ee])))
    apply (Nat.floor_le (by positivity)).trans
    linarith only [sat,large]
  · let a:=(c-C)/4
    have ha : 0<a := by dsimp only [a];linarith only [lt_of_not_ge small,hε]
    have angle : 2+((k:ℝ)+2)^2/((k:ℝ)^2-2)+4*a=c := by
      dsimp only [a,C]
      rw [←kk]
      ring_nf
    have h:=LogisticUniformSparseJointLower.hard D hk kn hR hγ hε he acc (show c=(p.R/p.γ)^2 from rfl) cu ha angle η hη
    dsimp only at h
    have eq : 1/a=4/(c-C) := by dsimp only [a];rw [div_div_eq_mul_div,one_mul]
    rw [eq] at h
    change ∃ I : Instance p,∀ j≤⌊(n+Real.log (2/p.ε)/Real.log (4/max p.ε (c-C)))/65536⌋₊,_
    rwa [max_eq_right (le_of_lt (lt_of_not_ge small))]

end LongTails.Proofs.SeparableLogisticModerateFacePair

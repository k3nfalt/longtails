import LongTails.Algorithms.GaussNewton
import LongTails.Proofs.GaussNewton.OracleExecution
import LongTails.Proofs.GaussNewton.UpperSolvable

open Set OracleTemplate LongTails.GaussNewtonOracle
open LongTails.Algorithms.GaussNewton
open LongTails.Proofs.GaussNewtonThreeSquaresPL LongTails.Proofs.GaussNewtonWeakConvexity

namespace GaussNewton.Upper

noncomputable section
universe u
variable {E Y : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [FiniteDimensional ℝ E] [CompleteSpace Y] in
lemma localModel_eq (three : Bool) (I : Instance E Y) (x : E) (L : ℝ) :
    localModel three (I.F x) (I.J x) L = model three I.F I.J L x := by
  classical
  funext v
  by_cases ht : three = true ∧ I.F x ≠ 0
  · have hn := norm_ne_zero_iff.mpr ht.2
    simp [localModel, model, ht.1, ht.2, upperModel, squaredModel]
    field_simp [hn]
    ring
  · simp [localModel, model, ht, normModel]

lemma step_properties (three : Bool) (L : ℝ) (r : Reply E Y) (hL : 0 < L) :
    IsMinOn (localModel three r.residual r.jacobian L) univ (step three L r) ∧
      step three L r ∈ r.jacobian.adjoint.range := by
  classical
  let I : Instance E Y := ⟨fun _ ↦ r.residual, fun _ ↦ r.jacobian⟩
  obtain ⟨v, hv⟩ := model_min_exists three I.F I.J (0:E) hL
  rw [← localModel_eq] at hv
  change IsMinOn (localModel three r.residual r.jacobian L) univ v at hv
  have hr : v ∈ r.jacobian.adjoint.range := by
    let g := fun z : Y ↦ if three = true ∧ r.residual ≠ 0 then
      (‖r.residual‖^2 + ‖r.residual + z‖^2)/(2*‖r.residual‖) else ‖r.residual + z‖
    have hv' : IsMinOn (fun u ↦ g (r.jacobian u) + L/2*‖u-(0:E)‖^2) univ v := by
      intro w hw
      have hh := hv hw
      change localModel _ _ _ _ v ≤ localModel _ _ _ _ w at hh
      change g (r.jacobian v) + L/2*‖v-0‖^2 ≤ g (r.jacobian w) + L/2*‖w-0‖^2
      simpa only [sub_zero, g, localModel] using hh
    have hh := minimizer_in_range r.jacobian g hL (0:E) v hv'
    simpa using hh
  have ex : ∃ v, IsMinOn (localModel three r.residual r.jacobian L) univ v ∧
      v ∈ r.jacobian.adjoint.range := ⟨v, hv, hr⟩
  simpa only [step, dite_eq_left ex] using ex.choose_spec

lemma step_range (three : Bool) (L : ℝ) (r : Reply E Y) :
    step three L r ∈ r.jacobian.adjoint.range := by
  classical
  simp only [step]
  split
  next h => exact h.choose_spec.2
  next => exact Submodule.zero_mem _

lemma method_allowed (three cert : Bool) (L ε : ℝ) :
    SpanAlgorithm (method (E := E) (Y := Y) three cert L ε) := by
  classical
  intro s r
  let A := method (E := E) (Y := Y) three cert L ε
  let t := state A s r
  have allPts (k : ℕ) : (t k).x ∈ memory r k ∧ (t k).certificate ∈ memory r k := by
    induction k with
    | zero => exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    | succ k ih =>
      have up := seen_mono (fun i ↦ (r i).jacobian.adjoint) (Nat.le_succ k)
      obtain ⟨u, hu⟩ := step_range three L (r k)
      refine ⟨(memory r (k+1)).add_mem (up ih.1) (hu ▸ memory_step r k u), ?_⟩
      change (if _ then (t k).x else (t k).certificate) ∈ _
      split <;> first | exact up ih.1 | exact up ih.2
  intro k
  exact ⟨(allPts k).1, by cases cert <;> first | exact (allPts k).1 | exact (allPts k).2⟩

variable (three cert : Bool) {L ε : ℝ} (I : Instance E Y) (O : Oracle E (Reply E Y))
  (hO : Exact I O)
  (s : (method (E := E) (Y := Y) three cert L ε).Seed) (ξ : (k : ℕ) → O.Seed k)

def points (k : ℕ) : E :=
  let A := method (E := E) (Y := Y) three cert L ε
  (state A s (replies A O s ξ) k).x

include hO in
lemma accepted_execution (hL : 0 < L) (hS : Smooth I L) :
    AcceptedRun three I.F I.J (points three cert O s ξ) (fun _ ↦ L) := by
  apply fixed_run three I.F I.J _ hL hS.1 hS.2
  intro k
  let A := method (E := E) (Y := Y) three cert L ε
  let r := replies A O s ξ
  let x := points three cert O s ξ
  have h := (step_properties three L (r k) hL).1
  obtain ⟨hr, hj⟩ := replies_exact A O s ξ I hO k
  change (r k).residual = I.F (x k) at hr
  change (r k).jacobian = I.J (x k) at hj
  rw [hr, hj, localModel_eq] at h
  change IsMinOn _ _ ((x k + step three L (r k)) - x k)
  simpa only [add_sub_cancel_left] using h

include hO in
lemma certificate_execution {Δ c : ℝ} (hL : 0 < L) (he : 0 < ε) (hS : Smooth I L)
    (hgap : ‖I.F 0‖-c ≤ Δ) (hc : ∀ x, c ≤ ‖I.F x‖) :
    let A := method (E := E) (Y := Y) three true L ε
    let b := max 1 ⌈2*L*Δ/ε^2⌉₊
    ∀ (seed : A.Seed) (ξ : (k : ℕ) → O.Seed k),
      let z := execute O A (fun _ ↦ b) seed ξ
      ∃ v, IsMinOn (localModel three (I.F z) (I.J z) L) univ v ∧ L*‖v‖ ≤ ε := by
  intro A b seed ξ
  let r := replies A O seed ξ
  let t := state A seed r
  let x := points three true O seed ξ
  let good := fun z : E ↦ ∃ v, IsMinOn (localModel three (I.F z) (I.J z) L) univ v ∧ L*‖v‖ ≤ ε
  have hcert (k : ℕ) : L*‖step three L (r k)‖ ≤ ε → good (t k).x := by
    intro hshort
    obtain ⟨hr,hj⟩ := replies_exact A O seed ξ I hO k
    exact ⟨step three L (r k), hr ▸ hj ▸ (step_properties three L (r k) hL).1, hshort⟩
  have result (n : ℕ) : (∃ k<n, L*‖step three L (r k)‖ ≤ ε) → good (t n).certificate := by
    induction n with
    | zero => rintro ⟨k, hk, _⟩; omega
    | succ n ih =>
      rintro ⟨k,hk,hs⟩
      change good (if L*‖step three L (r n)‖ ≤ ε then (t n).x else (t n).certificate)
      split
      next h => exact hcert n h
      next h =>
        have hne : k ≠ n := fun eq ↦ h (eq ▸ hs)
        exact ih ⟨k, by omega, hs⟩
  have run := accepted_execution three true I O hO seed ξ hL hS
  obtain ⟨k, hk, hs⟩ := stationarity_budget run he (fun i ↦ hc (x i))
  have bound : max 1 ⌈2*L*(‖I.F 0‖-c)/ε^2⌉₊ ≤ b := by
    apply max_le_max_left
    exact Nat.ceil_le_ceil (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgap (by positivity)) (sq_nonneg _))
  change L*‖x k + step three L (r k) - x k‖ ≤ ε at hs
  rw [add_sub_cancel_left] at hs
  dsimp only
  rw [execution_output]
  exact result b ⟨k, hk.trans_le bound, hs⟩

end
end GaussNewton.Upper

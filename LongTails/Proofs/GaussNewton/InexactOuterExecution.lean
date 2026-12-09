import LongTails.Algorithms.InexactGaussNewton
import LongTails.Proofs.GaussNewton.MethodExecution

open OracleTemplate LongTails.GaussNewtonOracle LongTails.Algorithms.InexactGaussNewton
open GaussNewtonJMLR.CG GaussNewtonJMLR.Implementation
noncomputable section
namespace GaussNewton.Upper.Inexact

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma direction_range (L : ℝ) (r : Reply E Y) :
    direction L r ∈ r.jacobian.adjoint.range := by
  classical
  let W := r.jacobian.adjoint.range
  let H := hessian r.residual r.jacobian L
  let b := -(‖r.residual‖⁻¹ • r.jacobian.adjoint r.residual)
  have hb : b ∈ W := W.neg_mem (W.smul_mem _ ⟨r.residual,rfl⟩)
  have hH (v) (hv : v ∈ W) : H v ∈ W := W.add_mem
    (W.smul_mem _ ⟨r.jacobian v,rfl⟩) (W.smul_mem _ hv)
  have inv (j : ℕ) :
      let z := iterate H b j
      z.x ∈ W ∧ z.r ∈ W ∧ z.p ∈ W := by
    induction j with
    | zero => exact ⟨W.zero_mem,hb,hb⟩
    | succ j ih =>
      obtain ⟨hx,hr,hp⟩ := ih
      simp only [iterate,GaussNewtonJMLR.CG.step]
      split
      · exact ⟨hx,hr,hp⟩
      · exact ⟨W.add_mem hx (W.smul_mem _ hp),W.sub_mem hr (W.smul_mem _ (hH _ hp)),
          W.add_mem (W.sub_mem hr (W.smul_mem _ (hH _ hp))) (W.smul_mem _ hp)⟩
  simp only [direction]
  split
  · exact W.zero_mem
  · exact (inv _).1

lemma certified_allowed (L : ℝ) : SpanAlgorithm (method (E := E) (Y := Y) L) := by
  intro seed r k
  let A := method (E := E) (Y := Y) L
  have hm (i : ℕ) : (state A seed r i : E) ∈ memory r i := by
    induction i with
    | zero => exact (memory r 0).zero_mem
    | succ i ih =>
      obtain ⟨u,hu⟩ := direction_range L (r i)
      exact (memory r (i+1)).add_mem (seen_mono _ (Nat.le_succ i) ih) (hu ▸ memory_step r i u)
  exact ⟨hm k,hm k⟩

lemma certified_budget (nd : Bool) {L μ ε f₀ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (he : 0 < ε)
    (I : Instance E Y) (O : Oracle E (Reply E Y)) (hs : Smooth I L) (ho : Exact I O)
    (h₀ : ‖I.F 0‖ ≤ f₀)
    (reg : if nd then ∀ y, ‖I.F y‖ ≤ ‖I.F 0‖ → ∀ u : Y, Real.sqrt μ*‖u‖ ≤ ‖(I.J y).adjoint u‖
      else ∀ y, ‖I.F y‖ ≤ ‖I.F 0‖ → μ*‖I.F y‖^2 ≤ ‖(I.J y).adjoint (I.F y)‖^2)
    (N : ℕ) (cap : (if nd then 4 else 6)*L*f₀/((2/3)*μ)+9*max (Real.log ((μ/L)/ε)) 0 ≤ N)
    (seed : (method (E := E) (Y := Y) L).Seed) (ξ : (k : ℕ) → O.Seed k) :
    ‖I.F (execute O (method L) (fun _ ↦ N) seed ξ)‖ ≤ ε := by
  classical
  let A := method (E := E) (Y := Y) L
  let r := replies A O seed ξ
  let x : ℕ → E := state A seed r
  have jet (k) : (r k).residual = I.F (x k) ∧ (r k).jacobian = I.J (x k) :=
    replies_exact A O seed ξ I ho k
  have diff (k) : x (k+1)-x k = direction L (r k) := add_sub_cancel_left _ _
  have hz (k) (h : I.F (x k) = 0) : x (k+1) = x k := by
    change x k + direction L (r k) = _
    simp [direction, (jet k).1.trans h]
  have localStep (k) (h : I.F (x k) ≠ 0) :
      let Q := GaussNewtonJMLR.Implementation.model (I.F (x k)) (I.J (x k)) L
      (∀ w, (2:ℝ)/3*(Q 0-Q w) ≤ Q 0-Q (x (k+1)-x k)) ∧ ‖I.F (x (k+1))‖ ≤ Q (x (k+1)-x k) := by
    have hf := norm_pos_iff.mpr h
    let κ := condition (r k).residual (r k).jacobian L
    let j := ⌈Real.sqrt κ/4*Real.log (8*κ+4)⌉₊
    have nonzero : (r k).residual ≠ 0 := (jet k).1 ▸ h
    have test := (iteration_budgets (r k).residual (r k).jacobian hL (norm_pos_iff.mpr nonzero) j).2.2
      (Nat.le_ceil _)
    have frac := tested_fraction (r k).residual (r k).jacobian hL (direction L (r k))
      (by simpa only [direction,ite_eq_right nonzero] using test)
    dsimp only
    refine ⟨?_,?_⟩
    · rw [diff,←(jet k).1,←(jet k).2]; exact frac
    · let v := x (k+1)-x k
      have hm := model_majorization true I.F I.J (x k) v hL.le le_rfl hs.1 hs.2
      rw [←localModel_eq] at hm
      have eq : localModel true (I.F (x k)) (I.J (x k)) L v =
          GaussNewtonJMLR.Implementation.model (I.F (x k)) (I.J (x k)) L v := by
        simp [localModel,GaussNewtonJMLR.Implementation.model,h]
        field_simp [hf.ne']
      rw [eq] at hm
      simpa only [v,add_sub_cancel] using hm
  have rates := iteration_budget I.F I.J x (fun _ ↦ L) hμ (θ := 2/3) (by norm_num) (by norm_num)
    (fun _ ↦ hL) (fun _ ↦ le_rfl) hs.1 hs.2 hz localStep nd reg
  rw [execution_output]
  apply rates.2 ε he N
  apply le_trans _ cap
  have hC : 0 ≤ (if nd then (4:ℝ) else 6) := by split <;> norm_num
  change (if nd then (4:ℝ) else 6)*L*‖I.F 0‖/((2/3)*μ)+(6/(2/3))*_ ≤ _
  rw [show (6:ℝ)/(2/3) = 9 by norm_num]
  gcongr

end GaussNewton.Upper.Inexact

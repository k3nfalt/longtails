import LongTails.Algorithms.AcceleratedProxLinear
import LongTails.GaussNewtonComposite
import LongTails.Proofs.GaussNewton.OracleExecution
import LongTails.Proofs.GaussNewton.ConvexExecution

open Set Metric OracleTemplate LongTails.GaussNewtonOracle
open LongTails.Algorithms.ProxLinear

noncomputable section
namespace GaussNewton.ConvexModels

universe u
variable {E Y : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

lemma composite_prox (h : Y → ℝ) (hc : ConvexOn ℝ univ h) (hl : LipschitzWith 1 h)
    (x v : E) (r : Reply E Y) {a : ℝ} (ha : 0 < a) :
    IsProx (linearModel h r.residual r.jacobian x) a v (compositeProx h x v a r) := by
  classical
  obtain ⟨p,hp⟩ := linearModel_prox_exists hl r.residual r.jacobian x v ha
  have hr : p-v ∈ r.jacobian.adjoint.range := by
    simpa only [ContinuousLinearMap.adjoint_toLinearMap] using prox_range hc ha.le hp
  have ex : ∃ z, IsProxPoint (linearModel h r.residual r.jacobian x) a v z ∧
      z-v ∈ r.jacobian.adjoint.range := ⟨p,hp,hr⟩
  unfold compositeProx
  dsimp only
  split
  next hex => exact hex.choose_spec.1
  next hn => exact (hn ex).elim

lemma composite_range (h : Y → ℝ) (x v : E) (r : Reply E Y) (a : ℝ) :
    compositeProx h x v a r-v ∈ r.jacobian.adjoint.range := by
  classical
  simp only [compositeProx]
  split
  next hex => exact hex.choose_spec.2
  next => simp

lemma prox_mem (h : Y → ℝ) (x v : E) (a : ℝ) (r : ℕ → Reply E Y) (k : ℕ)
    (hv : v ∈ memory r k) : compositeProx h x v a (r k) ∈ memory r (k+1) := by
  obtain ⟨u, hu⟩ := composite_range h x v (r k) a
  have hstep := hu ▸ memory_step r k u
  have hsum := (memory r (k+1)).add_mem hstep
    (seen_mono (fun i ↦ (r i).jacobian.adjoint) (Nat.le_succ k) hv)
  simpa only [sub_add_cancel] using hsum

omit [FiniteDimensional ℝ E] in
lemma average_mem {V : Submodule ℝ E} {t : Iterate E} (L : ℝ) {v : E}
    (hx : t.x ∈ V) (hv : v ∈ V) : average L t v ∈ V :=
  V.add_mem (V.smul_mem _ hx) (V.smul_mem _ hv)

lemma accelerated_allowed (L : ℝ) (h : Y → ℝ) :
    SpanAlgorithm (accelerated (E := E) L (compositeProx h)) := by
  intro s r
  let A := accelerated (E := E) L (compositeProx h)
  let t := state A s r
  have pts (k : ℕ) : (t k).x ∈ memory r k ∧ (t k).u ∈ memory r k := by
    induction k with
    | zero => exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    | succ k ih =>
      have hv := prox_mem h (average L (t k) (t k).u) (t k).u (weight (t k).A L) r k ih.2
      exact ⟨average_mem _ (seen_mono _ (Nat.le_succ k) ih.1) hv, hv⟩
  intro k
  exact ⟨average_mem _ (pts k).1 (pts k).2, (pts k).1⟩

lemma plain_allowed (L : ℝ) (h : Y → ℝ) :
    SpanAlgorithm (plain (E := E) L (compositeProx h)) := by
  intro s r k
  let A := plain (E := E) L (compositeProx h)
  have hm (k : ℕ) : (state A s r k : E) ∈ memory r k := by
    induction k with
    | zero => exact (memory r 0).zero_mem
    | succ k ih => exact prox_mem h _ _ _ r k ih
  exact ⟨hm k, hm k⟩

variable {h : Y → ℝ} (I : Instance E Y) {L : ℝ} (O : Oracle E (Reply E Y))
variable (ho : Exact I O) (hL : 0 < L) (hc : ConvexOn ℝ univ h) (hl : LipschitzWith 1 h)

include ho hL hc hl in
lemma plain_trace (s : (plain (E := E) L (compositeProx h)).Seed) (ξ : (k : ℕ) → O.Seed k) :
    let A := plain (E := E) L (compositeProx h)
    let x : ℕ → E := state A s (replies A O s ξ)
    ∀ k, IsProx (linearModel h (I.F (x k)) (I.J (x k)) (x k)) (1/L) (x k) (x (k+1)) := by
  intro A x k
  let r := replies A O s ξ
  obtain ⟨hr,hj⟩ := replies_exact A O s ξ I ho k
  have hp := composite_prox h hc hl (x k) (x k) (r k) (one_div_pos.mpr hL)
  rw [hr,hj] at hp
  exact hp

include ho hL hc hl in
lemma accelerated_trace (s : (accelerated (E := E) L (compositeProx h)).Seed)
    (ξ : (k : ℕ) → O.Seed k) :
    let A := accelerated (E := E) L (compositeProx h)
    let t : ℕ → Iterate E := state A s (replies A O s ξ)
    Accelerated (fun x ↦ linearModel h (I.F x) (I.J x) x) (fun _ ↦ L)
      (fun k ↦ (t k).A) (fun k ↦ (t k).x) (fun k ↦ (t k).u) (fun k ↦ (A.query (t k)).2) := by
  intro A t
  let r := replies A O s ξ
  have nonneg (k : ℕ) : 0 ≤ (t k).A := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg ih (weight_spec ih hL).1.le
  refine ⟨rfl,rfl,fun _ ↦ rfl,fun _ ↦ rfl,?_,fun _ ↦ rfl⟩
  intro k
  obtain ⟨hr,hj⟩ := replies_exact A O s ξ I ho k
  have hp := composite_prox h hc hl (A.query (t k)).2 (t k).u (r k) (weight_spec (nonneg k) hL).1
  rw [hr,hj] at hp
  exact hp

end GaussNewton.ConvexModels

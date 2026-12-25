import LongTails.Proofs.SaddleScaling
import LongTails.Proofs.RelativeHessianAveraging
import LongTails.Proofs.Execution

namespace LongTails.Proofs.SaddleSimulation

open LongTails.Setups.EnvelopeSaddle SaddleScaling SaddleLocalization SaddleOverlay
open RelativeHessianSimulation RelativeHessianGeometry
open RelativeHessianOracle (jet)
open OracleTemplate
open scoped RealInnerProductSpace Topology

noncomputable section

abbrev Alg (p : Bounds) := Algorithm (Point p.toPublic) (Reply p.toPublic) (Point p.toPublic)

variable {p : Bounds} {m : ℕ}

def exactOracle (p : Bounds) (f : Point p.toPublic → ℝ) :
    Oracle (Point p.toPublic) (Reply p.toPublic) where
  answer _ q _ := jet f q.2

def trim {E : Type*} [Zero E] (v : Fin (m + 1) → E) (k : ℕ) (i : Fin (m + 1)) :=
  if i.val ≤ k then v i else 0

lemma link_flat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b x : E)
    (h : |⟪a, x⟫| ≤ 1 / 10) : link a b x = 0 := by
  simp only [link, RidgeJets.value, SaddleProfiles.switch_off h, zero_mul]

lemma body_trim (p : Bounds) (v : Fin (m + 1) → Point p.toPublic) (k : ℕ) (y : Point p.toPublic)
    (hy : ∀ i : Fin m, k ≤ i.val → |⟪v i.castSucc, y⟫| ≤ 1 / 2 ^ 84) :
    body v y = body (trim v k) y := by
  have hzero : trim v k 0 = v 0 := by simp [trim]
  have hp (i : Fin m) (hi : i.val < k) : trim v k i.castSucc = v i.castSucc ∧
      trim v k i.succ = v i.succ := by
    simp [trim, hi.le, hi]
  have ht (i : Fin m) (hi : k ≤ i.val) : |⟪trim v k i.castSucc, y⟫| ≤ 1 / 2 ^ 84 := by
    unfold trim
    split_ifs
    · exact hy i hi
    · simp
  have hs (a : Point p.toPublic) (ha : |⟪a, y⟫| ≤ 1 / 2 ^ 84) :
      |⟪a, K • y⟫| ≤ 1 / 10 := by
    rw [inner_smul_right, abs_mul, abs_of_pos (by unfold K; positivity)]
    unfold K
    linarith
  unfold body chain overlay raw links
  rw [hzero]
  congr 2
  · apply Finset.sum_congr rfl
    intro i _
    rcases lt_or_ge i.val k with hi | hi
    · rw [(hp i hi).1, (hp i hi).2]
    rw [RelativeHessianOracle.edge_flat _ _ _ ((hy i hi).trans (by norm_num)),
      RelativeHessianOracle.edge_flat _ _ _ ((ht i hi).trans (by norm_num))]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_or_ge i.val k with hi | hi
    · rw [(hp i hi).1, (hp i hi).2]
    rw [link_flat _ _ _ (hs _ (hy i hi)), link_flat _ _ _ (hs _ (ht i hi))]

lemma hidden_reply (hp : Regular p) (π : Fin (m + 1) ↪ Fin p.d) (k : ℕ) (x : Point p.toPublic)
    (hx : ‖frequency p • x‖ ≤ 2 * radius p m → ∀ i : Fin (m + 1), k ≤ i.val →
      |(frequency p • x) (π i)| ≤ 1 / 2 ^ 85) :
    jet (objective p (axes π)) x = jet (objective p (trim (axes π) k)) x := by
  have hc : Continuous (fun z : Point p.toPublic => frequency p • z) := by fun_prop
  have he : objective p (axes π) =ᶠ[𝓝 x] objective p (trim (axes π) k) := by
    by_cases h : ‖frequency p • x‖ ≤ 2 * radius p m
    · have hi (i : Fin m) : ∀ᶠ z in 𝓝 x, k ≤ i.val →
          |⟪axes π i.castSucc, frequency p • z⟫| ≤ 1 / 2 ^ 84 := by
        by_cases hj : k ≤ i.val
        · have ha : |⟪axes π i.castSucc, frequency p • x⟫| < 1 / 2 ^ 84 := by
            rw [axes_inner]
            exact (hx h i.castSucc hj).trans_lt (by norm_num)
          have hh := (((innerSL ℝ (axes π i.castSucc)).continuous.comp hc).abs).continuousAt.eventually
            (gt_mem_nhds ha)
          exact hh.mono (fun _ hz _ => le_of_lt hz)
        exact Filter.Eventually.of_forall (fun _ hz => (hj hz).elim)
      filter_upwards [Filter.eventually_all.mpr hi] with y hy
      unfold objective value localized
      rw [body_trim p (axes π) k _ hy]
    · filter_upwards [hc.norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge h))] with y hy
      have hcut := (RelativeHessianCutoffSpatial.outside_jets (radius_pos hp m) (frequency p • y)
        (le_of_lt hy)).1
      simp only [objective, value, localized, hcut, zero_mul]
  obtain ⟨hf, hg, hH, _⟩ := ThirdOrderAffineCalculus.local_jets_eq he
  simp only [jet, hf, hg, hH]

def step (p : Bounds) (A : Alg p) (f : Point p.toPublic → ℝ) (s : A.State) :=
  A.update s (jet f (A.query s).2)

def simState (p : Bounds) (A : Alg p) (seed : A.Seed) (π : Fin (m + 1) ↪ Fin p.d) : ℕ → A.State
  | 0 => A.initial seed
  | t + 1 => step p A (objective p (trim (axes π) (t + 1))) (simState p A seed π t)

lemma prefix_eq (p : Bounds) (A : Alg p) (seed : A.Seed) (π ρ : Fin (m + 1) ↪ Fin p.d)
    (t : ℕ) (h : ∀ i : Fin (m + 1), i.val < t + 1 → π i = ρ i) :
    simState p A seed π t = simState p A seed ρ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hv : trim (axes π) (t + 1) = trim (axes ρ) (t + 1) := by
      funext i
      unfold trim
      split_ifs with hi
      · simp only [axes, h i (by omega)]
      · rfl
    rw [simState, simState, hv, ih (fun i hi => h i (by omega))]

def observed (p : Bounds) (A : Alg p) (seed : A.Seed) (T : ℕ) (j : Fin (T + 1))
    (π : Fin (m + 1) ↪ Fin p.d) :=
  frequency p • RelativeHessianExposure.observation (fun s => (A.query s).2) A.output T j
    (simState p A seed π j.val)

open FiniteSumNondualLowerHiding FiniteSumNondualLowerExposure SmoothConvexFiniteHiding

def bad (p : Bounds) (A : Alg p) (seed : A.Seed) (T : ℕ) (π : Fin (m + 1) ↪ Fin p.d) : Prop :=
  ∃ j : Fin (T + 1), 0 < hits
    (largeSet (2 * radius p m) (1 / 2 ^ 85) (observed p A seed T j π))
    ((List.ofFn π).drop (j.val + 1))

lemma output_eq (p : Bounds) (A : Alg p) (seed : A.Seed) (ξ : ℕ → Unit)
    (f : Point p.toPublic → ℝ) (T : ℕ) :
    execute (exactOracle p f) A (fun _ => T) seed ξ =
      A.output ((step p A f)^[T] (A.initial seed)) := by
  have hξ : ξ = fun _ => () := by funext i; exact Subsingleton.elim _ _
  subst ξ
  exact execute_iterate (jet f) A T seed

lemma event_bad (hp : Regular p) (A : Alg p) (seed : A.Seed) (ξ : ℕ → Unit)
    (T : ℕ) (hT : T < m) (π : Fin (m + 1) ↪ Fin p.d)
    (hs : stationary p.toPublic (objective p (axes π))
      (execute (exactOracle p (objective p (axes π))) A (fun _ => T) seed ξ)) :
    bad p A seed T π := by
  by_contra hn
  have small (j : Fin (T + 1)) (hx : ‖observed p A seed T j π‖ ≤ 2 * radius p m)
      (i : Fin (m + 1)) (hi : j.val + 1 ≤ i.val) :
      |observed p A seed T j π (π i)| ≤ 1 / 2 ^ 85 := by
    apply not_largeSet_small _ _ _ hx
    intro hm
    exact hn ⟨j, hits_drop_positive π _ _ i hi hm⟩
  have he (t : ℕ) (ht : t ≤ T) : (step p A (objective p (axes π)))^[t] (A.initial seed) =
      simState p A seed π t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      let j : Fin (T + 1) := ⟨t, by omega⟩
      have ho : observed p A seed T j π = frequency p • (A.query (simState p A seed π t)).2 := by
        simp [observed, RelativeHessianExposure.observation, j, show t < T by omega]
      have hj := hidden_reply hp π (t + 1) (A.query (simState p A seed π t)).2 (by
        intro hx i hi
        rw [← ho] at hx ⊢
        exact small j hx i hi)
      rw [Function.iterate_succ_apply', ih (by omega), simState]
      unfold step
      rw [hj]
  rw [output_eq, he T le_rfl] at hs
  obtain ⟨hx, hg⟩ := necessary hp (axes_orthonormal π) _ hs
  let j : Fin (T + 1) := ⟨T, by omega⟩
  let i : Fin (m + 1) := ⟨T + 1, by omega⟩
  have ho : observed p A seed T j π = frequency p • A.output (simState p A seed π T) := by
    simp [observed, RelativeHessianExposure.observation, j]
  specialize hg i
  rw [axes_inner, ← ho] at hg
  rw [← ho] at hx
  exact hg.not_ge (small j hx i le_rfl)

end

end LongTails.Proofs.SaddleSimulation

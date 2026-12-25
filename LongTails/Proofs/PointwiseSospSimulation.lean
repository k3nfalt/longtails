import LongTails.Proofs.PointwiseSospLocalized
import LongTails.Proofs.RelativeHessianAveraging
import LongTails.Proofs.RelativeHessianInstance

namespace LongTails.Proofs.PointwiseSospSimulation

open PointwiseSospChain PointwiseSospLocalized PointwiseSospLinks PointwiseSospWells
open RelativeHessianOracle OracleTemplate
open RelativeHessianSimulation (axes axes_inner)
open scoped RealInnerProductSpace Topology

noncomputable section

variable {d m : ℕ}

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Policy (d : ℕ) := Algorithm (Vec d) (Reply (Vec d)) (Vec d)

def mask (π : Fin (m + 1) ↪ Fin d) (t : ℕ) (i : Fin (m + 1)) : Vec d :=
  if i.val < t + 2 then axes π i else 0

lemma flat (v : Fin (m + 1) → Vec d) (x : Vec d) (i : Fin (m + 1)) (hi : i ≠ 0)
    (ha : |⟪v i, x⟫| ≤ 1 / 10) (hb : |⟪v (prev i), x⟫| ≤ 1 / 10) : node v i x = 0 := by
  simp [node, link, RidgeJets.value, switch, hi, (well_flat ha).1,
    (trigger_off (show |⟪v (prev i), x⟫| ≤ 3 / 5 by linarith)).1]

lemma local_eq (R : ℝ) (π : Fin (m + 1) ↪ Fin d) (t : ℕ) (x : Vec d)
    (hx : ∀ i : Fin (m + 1), t < i.val → |x (π i)| ≤ 1 / 20) :
    value R (axes π) =ᶠ[𝓝 x] value R (mask π t) := by
  have hi (i : Fin (m + 1)) : ∀ᶠ y in 𝓝 x, t < i.val → |⟪axes π i, y⟫| < 1 / 10 := by
    by_cases h : t < i.val
    · have hh : |⟪axes π i, x⟫| < 1 / 10 := by rw [axes_inner]; linarith [hx i h]
      have he := ((innerSL ℝ (axes π i)).continuous.abs).continuousAt.eventually (gt_mem_nhds hh)
      exact he.mono (fun _ h' _ => h')
    exact Filter.Eventually.of_forall (fun _ hh => (h hh).elim)
  have he : ∀ᶠ y in 𝓝 x, ∀ i : Fin (m + 1), t < i.val → |⟪axes π i, y⟫| < 1 / 10 :=
    Filter.eventually_all.mpr hi
  filter_upwards [he] with y hy
  have hchain : chain (axes π) y = chain (mask π t) y := by
    apply Finset.sum_congr rfl
    intro i _
    have hp : (prev i).val = i.val - 1 := rfl
    by_cases h : i.val < t + 2
    · simp only [node, mask, ite_eq_left h, ite_eq_left (show (prev i).val < t + 2 by omega)]
    have hm (j : Fin (m + 1)) (hj : t < j.val) : |⟪mask π t j, y⟫| ≤ 1 / 10 := by
      unfold mask
      split_ifs
      · exact (hy j hj).le
      · simp
    have hn : i ≠ 0 := by intro e; subst i; simp at h
    rw [flat _ _ i hn (hy i (by omega)).le (hy _ (by omega)).le,
      flat _ _ i hn (hm _ (by omega)) (hm _ (by omega))]
  simp only [value, perturb, hchain]

lemma jet_mask {R : ℝ} (hr : 0 < R) (π : Fin (m + 1) ↪ Fin d) (t : ℕ) (x : Vec d)
    (hx : ‖x‖ ≤ 2 * R → ∀ i : Fin (m + 1), t < i.val → |x (π i)| ≤ 1 / 20) :
    jet (value R (axes π)) x = jet (value R (mask π t)) x := by
  by_cases h : ‖x‖ ≤ 2 * R
  · obtain ⟨hf,hg,hh,_⟩ := ThirdOrderAffineCalculus.local_jets_eq (local_eq R π t x (hx h))
    simp only [jet, hf, hg, hh]
  exact (cutoff_jet_outside hr (chain_smooth (axes π)) 1 x (le_of_not_ge h)).trans
    (cutoff_jet_outside hr (chain_smooth (mask π t)) 1 x (le_of_not_ge h)).symm

def oracle (a β R : ℝ) (π : Fin (m + 1) ↪ Fin d) : Oracle (Vec d) (Reply (Vec d)) where
  answer _ q _ := RelativeHessianScaling.scaleReply a β (jet (value R (axes π)) (β • q.2))

def sim (a β R : ℝ) (A : Policy d) (seed : A.Seed)
    (π : Fin (m + 1) ↪ Fin d) : ℕ → A.State
  | 0 => A.initial seed
  | t + 1 =>
    let s := sim a β R A seed π t
    RelativeHessianInstance.normalizedUpdate a β A s
      (jet (value R (mask π t)) (β • (A.query s).2))

def observe (a β R : ℝ) (A : Policy d) (seed : A.Seed) (T : ℕ)
    (j : Fin (T + 1)) (π : Fin (m + 1) ↪ Fin d) : Vec d :=
  let s := sim a β R A seed π j.val
  if j.val < T then β • (A.query s).2 else β • A.output s

lemma sim_prefix (a β R : ℝ) (A : Policy d) (seed : A.Seed)
    (π ρ : Fin (m + 1) ↪ Fin d) (t : ℕ) (hp : ∀ j, j.val < t + 1 → π j = ρ j) :
    sim a β R A seed π t = sim a β R A seed ρ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hm : mask π t = mask ρ t := by
      funext i
      unfold mask
      split_ifs with h
      · simp only [axes, hp i h]
      · rfl
    simp only [sim, hm, ih (fun i hi => hp i (by omega))]

open SmoothConvexFiniteHiding FiniteSumNondualLowerHiding FiniteSumNondualLowerExposure
open FiniteSumNondualLowerAveraging Classical

def bad (a β R : ℝ) (A : Policy d) (seed : A.Seed) (T : ℕ)
    (π : Fin (m + 1) ↪ Fin d) : Prop :=
  ∃ j : Fin (T + 1), 0 < hits (largeSet (2 * R) (1 / 20) (observe a β R A seed T j π))
    ((List.ofFn π).drop (j.val + 1))

lemma small {a β R : ℝ} {A : Policy d} {seed : A.Seed} {T : ℕ}
    {π : Fin (m + 1) ↪ Fin d} (hn : ¬bad a β R A seed T π) (j : Fin (T + 1))
    (hx : ‖observe a β R A seed T j π‖ ≤ 2 * R)
    (i : Fin (m + 1)) (hi : j.val < i.val) :
    |observe a β R A seed T j π (π i)| ≤ 1 / 20 := by
  apply not_largeSet_small _ _ _ hx
  intro hm
  exact hn ⟨j, hits_drop_positive π _ _ i (by omega) hm⟩

lemma hidden_output {a β R : ℝ} (hr : 0 < R) (A : Policy d) (seed : A.Seed)
    (ξ : ℕ → Unit) (T : ℕ) (hT : T < m) (π : Fin (m + 1) ↪ Fin d)
    (hn : ¬bad a β R A seed T π) :
    let x := β • execute (oracle a β R π) A (fun _ => T) seed ξ
    ‖x‖ ≤ R → ∃ i, |⟪axes π i, x⟫| ≤ 13 / 20 := by
  have hξ : ξ = fun _ => () := by funext t; exact Subsingleton.elim _ _
  subst ξ
  let reply := fun x => RelativeHessianScaling.scaleReply a β (jet (value R (axes π)) (β • x))
  let F := fun s => A.update s (reply (A.query s).2)
  have hc (t : ℕ) (ht : t ≤ T) : F^[t] (A.initial seed) = sim a β R A seed π t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      let j : Fin (T + 1) := ⟨t, by omega⟩
      have he : observe a β R A seed T j π = β • (A.query (sim a β R A seed π t)).2 := by
        simp [observe, j, show t < T by omega]
      have hj := jet_mask hr π t (β • (A.query (sim a β R A seed π t)).2) (by
        intro hx i hi
        rw [← he] at hx ⊢
        exact small hn j hx i hi)
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [F, reply, hj, sim, RelativeHessianInstance.normalizedUpdate]
  have hex : execute (oracle a β R π) A (fun _ => T) seed (fun _ => ()) =
      A.output (sim a β R A seed π T) :=
    (execute_iterate reply A T seed).trans (congrArg A.output (hc T le_rfl))
  let j := Fin.last T
  have he : observe a β R A seed T j π = β • A.output (sim a β R A seed π T) := by
    simp [observe, j]
  rw [hex]
  dsimp only
  intro hx
  refine ⟨Fin.last m, ?_⟩
  rw [axes_inner, ← he]
  apply (small hn j _ (Fin.last m) hT).trans (by norm_num)
  rw [he]
  linarith

end

end LongTails.Proofs.PointwiseSospSimulation

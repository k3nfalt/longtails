import LongTails.Proofs.BarrierSaddleLocalization
import LongTails.Proofs.RelativeHessianAveraging
import LongTails.Proofs.RelativeHessianInstance

namespace LongTails.Proofs.BarrierSaddleSimulation

open scoped RealInnerProductSpace Topology
open Filter OracleTemplate BarrierSaddleLocalization BarrierSaddleChain
open RelativeHessianOracle (jet Reply cutoff_jet_outside)
open RelativeHessianSimulation (axes axes_inner axes_orthonormal)
open RelativeHessianScaling (scaleReply)
open RelativeHessianInstance (normalizedQuery normalizedUpdate)

noncomputable section

variable {d m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R : ℝ}

def truncate (v : Fin (m + 1) → E) (r : ℕ) (i : Fin (m + 1)) : E :=
  if i.val ≤ r + 1 then v i else 0

lemma link_flat (v : Fin (m + 1) → E) (x : E) (i : Fin (m + 1)) (hi : i ≠ 0)
    (hl : |⟪v (i - 1), x⟫| ≤ 1) (hr : |⟪v i, x⟫| ≤ 1) : link v i x = 0 := by
  unfold link RidgeJets.value
  rw [BarrierSaddleBounds.near hr, gate, ite_eq_right hi,
    (BarrierSaddleSwitch.A_flat (hl.trans (by norm_num))).1, zero_mul, sub_zero]

lemma truncate_eq (v : Fin (m + 1) → E) (r : ℕ) (x : E)
    (hx : ∀ i : Fin (m + 1), r < i.val → |⟪v i, x⟫| < 1) :
    objective R v =ᶠ[𝓝 x] objective R (truncate v r) := by
  have hh (i : Fin (m + 1)) : ∀ᶠ y in 𝓝 x, r < i.val → |⟪v i, y⟫| < 1 := by
    by_cases h : r < i.val
    · exact (((innerSL ℝ (v i)).continuous.abs).continuousAt.eventually
        (gt_mem_nhds (hx i h))).mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [eventually_all.mpr hh] with y hy
  have he : chain v y = chain (truncate v r) y := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = 0
    · subst i
      have he : truncate v r 0 = v 0 := by simp [truncate]
      simp only [link, RidgeJets.value, he, gate, ite_true]
    have hprev := Fin.val_sub_one_of_ne_zero hi
    by_cases ht : i.val ≤ r + 1
    · simp only [link, truncate, ite_eq_left ht, ite_eq_left (by omega : (i - 1).val ≤ r + 1)]
    have hp := (hy (i - 1) (by omega)).le
    have hc := (hy i (by omega)).le
    have hs (j : Fin (m + 1)) (h : |⟪v j, y⟫| ≤ 1) : |⟪truncate v r j, y⟫| ≤ 1 := by
      unfold truncate
      split
      · exact h
      · simp
    rw [link_flat v y i hi hp hc, link_flat _ y i hi (hs _ hp) (hs _ hc)]
  rw [objective,objective,cut,cut,he]

lemma hidden_jet [CompleteSpace E] [FiniteDimensional ℝ E] (hR : 0 < R)
    (v : Fin (m + 1) → E) (r : ℕ) (x : E)
    (hx : ‖x‖ ≤ 2 * R → ∀ i : Fin (m + 1), r < i.val → |⟪v i, x⟫| ≤ 1 / 2) :
    jet (objective R v) x = jet (objective R (truncate v r)) x := by
  by_cases h : ‖x‖ ≤ 2 * R
  · have he := truncate_eq (R := R) v r x (fun i hi => (hx h i hi).trans_lt (by norm_num))
    obtain ⟨hv,hg,hH,_⟩ := ThirdOrderAffineCalculus.local_jets_eq he
    exact Prod.ext hv (Prod.ext hg hH)
  · exact (cutoff_jet_outside hR (BarrierSaddleChain.smooth v) 1 x (le_of_not_ge h)).trans
      (cutoff_jet_outside hR (BarrierSaddleChain.smooth (truncate v r)) 1 x (le_of_not_ge h)).symm

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Alg (d : ℕ) := Algorithm (Space d) (Reply (Space d)) (Space d)

def oracle (a β R : ℝ) (π : Fin (m + 1) ↪ Fin d) : Oracle (Space d) (Reply (Space d)) where
  answer _ q _ := scaleReply a β (jet (objective R (axes π)) (β • q.2))

def sim (a β R : ℝ) (A : Alg d) (seed : A.Seed) (π : Fin (m + 1) ↪ Fin d) : ℕ → A.State
  | 0 => A.initial seed
  | t + 1 =>
    let s := sim a β R A seed π t
    normalizedUpdate a β A s (jet (objective R (truncate (axes π) t)) (normalizedQuery β A s))

variable (a β R : ℝ) (A : Alg d) (seed : A.Seed)

lemma sim_prefix (π ρ : Fin (m + 1) ↪ Fin d) (t : ℕ)
    (h : ∀ j, j.val < t + 1 → π j = ρ j) :
    sim a β R A seed π t = sim a β R A seed ρ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he : truncate (axes π) t = truncate (axes ρ) t := by
      funext j
      unfold truncate
      split
      · simp only [axes,h j (by omega)]
      · rfl
    rw [sim, sim, ih (fun j hj => h j (by omega)), he]

def observe (T : ℕ) (j : Fin (T + 1)) (π : Fin (m + 1) ↪ Fin d) : Space d :=
  let s := sim a β R A seed π j.val
  if j.val < T then normalizedQuery β A s else β • A.output s

def hidden (T : ℕ) (π : Fin (m + 1) ↪ Fin d) : Prop :=
  ∀ j : Fin (T + 1), ‖observe a β R A seed T j π‖ ≤ 2 * R →
    ∀ i : Fin (m + 1), j.val < i.val → |observe a β R A seed T j π (π i)| ≤ 1 / 2

lemma final_hidden (hR : 0 < R) (T : ℕ) (hT : T < m) (π : Fin (m + 1) ↪ Fin d)
    (hh : hidden a β R A seed T π) (ξ : ℕ → Unit) :
    let y := β • execute (oracle a β R π) A (fun _ => T) seed ξ
    ‖y‖ < R → ∃ i, |⟪axes π i, y⟫| ≤ 5 / 2 := by
  let next := fun s : A.State => normalizedUpdate a β A s
    (jet (objective R (axes π)) (normalizedQuery β A s))
  have he (t : ℕ) (ht : t ≤ T) : next^[t] (A.initial seed) = sim a β R A seed π t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      let j : Fin (T + 1) := ⟨t, by omega⟩
      have ho : observe a β R A seed T j π = normalizedQuery β A (sim a β R A seed π t) := by
        simp only [observe,j,ite_eq_left (by omega : t < T)]
      rw [Function.iterate_succ_apply', ih (by omega), sim]
      unfold next
      rw [hidden_jet hR (axes π) t _ (by
        intro hn i hi
        rw [axes_inner]
        have hh' := hh j (by rwa [ho]) i hi
        rwa [ho] at hh')]
  have hx : execute (oracle a β R π) A (fun _ => T) seed ξ = A.output (sim a β R A seed π T) := by
    have hξ : ξ = fun _ => () := by funext t; exact Subsingleton.elim _ _
    subst ξ
    rw [← he T le_rfl]
    exact execute_iterate (fun x : Space d => scaleReply a β (jet (objective R (axes π)) (β • x))) A T seed
  dsimp only
  rw [hx]
  intro hn
  let j : Fin (T + 1) := ⟨T, by omega⟩
  let i : Fin (m + 1) := ⟨T + 1, by omega⟩
  have ho : observe a β R A seed T j π = β • A.output (sim a β R A seed π T) := by
    simp [observe,j]
  have h := hh j (by rw [ho]; linarith) i (by dsimp [j,i]; omega)
  rw [ho] at h
  exact ⟨i, by rw [axes_inner]; linarith⟩

end
end LongTails.Proofs.BarrierSaddleSimulation

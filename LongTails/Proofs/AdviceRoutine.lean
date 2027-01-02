import LongTails.Proofs.AdviceInstance

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice LongTails.Algorithms.ScheduleAdvice

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

variable (p : Params) (A : Method p.data) (s : A.Seed)
  (a : ℕ → Point p.data → Point p.data)

def routine : ℕ → A.State × List (Point p.data)
  | 0 => (A.initial s, [])
  | t+1 =>
    let h := routine t
    let x := (A.query h.1).2
    let xs := h.2 ++ [x]
    let lag := (p.delay t).val
    (A.update h.1 (lag, a t (xs.getD (t - lag) x)),xs)

def view (T t : ℕ) :=
  if t < T then (A.query (routine p A s a t).1).2
  else A.output (routine p A s a t).1

lemma routine_length (t : ℕ) : (routine p A s a t).2.length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [routine, List.length_append, List.length_cons, List.length_nil, ih]

lemma past (T t i : ℕ) (ht : t ≤ T) (hi : i < t) (x : Point p.data) :
    (routine p A s a t).2.getD i x = view p A s a T i := by
  induction t with
  | zero => omega
  | succ t ih =>
    have he := routine_length p A s a t
    rw [routine]
    dsimp only
    rw [List.getD_eq_getElem?_getD]
    by_cases h : i < t
    · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      exact ih (by omega) h
    · have h' : i = t := by omega
      subst i
      rw [List.getElem?_append_right (by omega), he, Nat.sub_self, view, ite_eq_left (show t < T from ht)]
      rfl

lemma routine_eq (a' : ℕ → Point p.data → Point p.data) (T t : ℕ) (ht : t ≤ T)
    (h : ∀ j < t, a j (view p A s a T (j - (p.delay j).val)) =
      a' j (view p A s a T (j - (p.delay j).val))) :
    routine p A s a t = routine p A s a' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := ih (by omega) (fun j hj => h j (by omega))
    have hx := past p A s a T (t+1) (t - (p.delay t).val) ht (by omega)
      (A.query (routine p A s a t).1).2
    rw [routine] at hx
    dsimp only at hx
    conv_lhs => rw [routine]
    conv_rhs => rw [routine]
    rw [← he]
    rw [hx, h t (by omega)]

lemma run_routine {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.ProbabilityMeasure Ω)
    (g : Point p.data → Ω → Point p.data) (z : ℕ → Ω) (T : ℕ) :
    execute (delayedOracle p μ g) A (fun _ => T) s z =
      A.output (routine p A s (fun t x => g x (z t)) T).1 := by
  refine (execute_indexed (delayedOracle p μ g) A T s z).trans ?_
  let next := fun h : A.State × History p.data =>
    let y := A.query h.1
    let ans := (delayedOracle p μ g).answer h.2 y (z h.2.length)
    (A.update h.1 ans,h.2 ++ [(y,ans)])
  let tr := fun t => next^[t] (A.initial s, [])
  let G := fun t x => g x (z t)
  have he (t : ℕ) : ((tr t).1, (tr t).2.map (fun v => v.1.2)) = routine p A s G t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hl := congrArg (fun h => h.2.length) ih
      dsimp only at hl
      rw [List.length_map, routine_length] at hl
      rw [routine, ← ih, show tr (t+1) = next (tr t) from Function.iterate_succ_apply' _ _ _]
      simp only [next, delayedOracle, List.map_append, List.map_cons, List.map_nil]
      rw [hl]
  exact congrArg A.output (congrArg Prod.fst (he T))

section
open MeasureTheory SmoothConvexFiniteHiding
open FiniteSumNondualLowerHiding FiniteSumNondualLowerExposure FiniteSumNondualLowerAveraging

variable {N b : ℕ} [NeZero N] (p : Params)
    (A : Method p.data) (s : A.Seed) (T : ℕ) (u : ℝ) (z : ℕ → Fin b)
    (π : Fin N ↪ Fin p.data.d)

def projected (t : ℕ) (x : Point p.data) :=
  weight (z t) • force p.data (hard p.data.R u π (level p z (t+1))) x

def observe (t : Fin (T+1)) (π : Fin N ↪ Fin p.data.d) :=
  view p A s (projected p u z π) T t - p.data.x0

def bad :=
  ∃ t : Fin (T+1), 0 < hits (largeSet (4*p.data.R) u (observe p A s T u z t π))
    ((List.ofFn π).drop (min (level p z t) N))

lemma observe_prefix (j : Fin (T+1)) (ρ : Fin N ↪ Fin p.data.d)
    (he : ∀ i : Fin N, i.val < min (level p z j) N → π i = ρ i) :
    observe p A s T u z j π = observe p A s T u z j ρ := by
  have hh : routine p A s (projected p u z π) j =
      routine p A s (projected p u z ρ) j := by
    refine routine_eq _ _ _ _ _ T _ (by omega) ?_
    intro t ht
    have hc : hard p.data.R u π (level p z (t+1)) =
        hard p.data.R u ρ (level p z (t+1)) :=
      roof_prefix _ _ _ _ _ fun i hi => he i (lt_min (hi.trans_le (level_mono p z ht)) i.isLt)
    unfold projected
    rw [hc]
  unfold observe view
  rw [hh]

lemma small (hgood : ¬bad p A s T u z π) (t : Fin (T+1))
    (hx : ‖observe p A s T u z t π‖ ≤ 4*p.data.R)
    (i : Fin N) (hi : level p z t ≤ i.val) : |observe p A s T u z t π (π i)| ≤ u := by
  apply not_largeSet_small _ _ _ hx
  intro hm
  apply hgood
  exact ⟨t, hits_drop_positive π _ _ i ((min_le_left _ _).trans hi) hm⟩

lemma close_run [NeZero b] (hgood : ¬bad p A s T u z π)
    (hu : 0 < u) (ha : 16 * (N : ℝ) * u ≤ p.data.R) :
    actual p A T (hard p.data.R u π N) (s,z) - p.data.x0 =
      observe p A s T u z (Fin.last T) π := by
  let G := thin b (force p.data (hard p.data.R u π N))
  have hr : routine p A s (projected p u z π) T = routine p A s (fun t x => G x (z t)) T := by
    refine routine_eq _ _ _ _ _ T T le_rfl ?_
    intro j hj
    by_cases hw : (z j).val = 0
    · let i : Fin (T+1) := ⟨j - (p.delay j).val, by omega⟩
      have hh := field_prefix p.data.R u π (level p z (j+1))
        (observe p A s T u z i π) (level p z i) (level_gain p z j hw) hu ha
        (fun hx y hy => small p A s T u z π hgood i hx y hy)
      exact congrArg (fun v => weight (z j) • p.data.L • v) hh.symm
    · simp [G, projected, thin, weight, win, hw]
  have h := run_routine p A s (coins b) G z T
  unfold observe view
  rw [Fin.val_last, ite_eq_right (lt_irrefl T), hr]
  exact congrArg (fun v => v - p.data.x0) h

lemma path_gap [NeZero b] (hgood : ¬bad p A s T u z π) (hL : 0 < p.data.L)
    (hu : 0 < u) (ha : 16 * (N : ℝ) * u ≤ p.data.R) (hz : level p z T < N) :
    p.data.L * (N * u^2) ≤ loss p.data (hard p.data.R u π N)
      (actual p A T (hard p.data.R u π N) (s,z)) := by
  rw [loss, close_run p A s T u z π hgood hu ha]
  exact mul_le_mul_of_nonneg_left (hard_gap p.data.R u π (level p z T) _ hu ha hz
    (fun hx i hi => small p A s T u z π hgood (Fin.last T) hx i hi)) hL.le

end

end

end LongTails.Proofs.ScheduleAdvice

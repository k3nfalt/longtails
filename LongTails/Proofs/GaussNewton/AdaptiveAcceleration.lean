import LongTails.Algorithms.AdaptiveProxLinear
import LongTails.Proofs.GaussNewton.CompositeExecution
import LongTails.Proofs.GaussNewton.UpperBacktracking

open OracleTemplate Set LongTails.GaussNewtonOracle LongTails.Algorithms.ProxLinear
noncomputable section
namespace GaussNewton.ConvexModels

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma trial_mem (h : Y → ℝ) (s₀ : ℝ) (seed : (adaptive (E := E) s₀ h).Seed)
    (r : ℕ → Reply E Y) (k : ℕ) :
    let t : Iterate E × ℝ := state (adaptive s₀ h) seed r k
    t.1.x ∈ memory r k ∧ t.1.u ∈ memory r k := by
  classical
  let t : ℕ → Iterate E × ℝ := state (adaptive s₀ h) seed r
  induction k with
  | zero => exact ⟨(memory r 0).zero_mem,(memory r 0).zero_mem⟩
  | succ k ih =>
    have up := seen_mono (fun i ↦ (r i).jacobian.adjoint) (Nat.le_succ k)
    have hv := prox_mem h (average (t k).2 (t k).1 (t k).1.u) (t k).1.u
      (weight (t k).1.A (t k).2) r k ih.2
    change let next := if trialPass h (t k) (r k) then
                (advance (t k).2 (compositeProx h) (t k).1 (r k),(t k).2/2)
              else ((t k).1,2*(t k).2)
           next.1.x ∈ _ ∧ next.1.u ∈ _
    split
    · exact ⟨average_mem _ (up ih.1) hv,hv⟩
    · exact ⟨up ih.1,up ih.2⟩

lemma adaptive_allowed (h : Y → ℝ) (s₀ : ℝ) : SpanAlgorithm (adaptive (E := E) s₀ h) := by
  intro seed r k
  obtain ⟨hx,hu⟩ := trial_mem h s₀ seed r k
  exact ⟨average_mem _ hx hu,hx⟩

lemma adaptive_acceleration (h : Y → ℝ) {s₀ L : ℝ} (hs₀ : 0 < s₀) (hL : 0 ≤ L)
    (I : Instance E Y) (O : Oracle E (Reply E Y)) (ho : Exact I O) (hs : Smooth I L)
    (minor : Minorizing h I) (w : E)
    (seed : (adaptive (E := E) s₀ h).Seed) (ξ : (k : ℕ) → O.Seed k) :
    ∃ T : ℕ → ℕ, T 0 = 0 ∧ StrictMono T ∧ ∀ k : ℕ,
      let K := T (k+1)
      let out := execute O (adaptive s₀ h) (fun _ ↦ K) seed ξ
      (K : ℝ) ≤ 2*(k+1)+Real.logb 2 (max s₀ (2*L)/(2*s₀)) ∧
      ∃ a > 0, ((k:ℝ)+2)^2 ≤ 4*max s₀ (2*L)*a ∧
        h (I.F out)-h (I.F w) ≤ ‖w‖^2/(2*a) := by
  classical
  let A := adaptive (E := E) s₀ h
  let r := replies A O seed ξ
  let t : ℕ → Iterate E × ℝ := state A seed r
  let v := fun k ↦ advance (t k).2 (compositeProx h) (t k).1 (r k)
  let y := fun k ↦ average (t k).2 (t k).1 (t k).1.u
  let good := fun k ↦ trialPass h (t k) (r k)
  let m := fun x ↦ linearModel h (I.F x) (I.J x) x
  have model := compositeModel minor.1 minor.2.1 I.F I.J hL hs.1 hs.2 minor.2.2
  have update (k : ℕ) : t (k+1) = if good k then (v k,(t k).2/2) else ((t k).1,2*(t k).2) := rfl
  have positive (k : ℕ) : 0 < (t k).2 := by
    induction k with
    | zero => exact hs₀
    | succ k ih => rw [update]; split <;> dsimp <;> positivity
  have jet (k) : (r k).residual = I.F (y k) ∧ (r k).jacobian = I.J (y k) := replies_exact A O seed ξ I ho k
  have passes (k) : good k ↔ h (I.F (v k).x) ≤ m (y k) (v k).x+(t k).2/2*‖(v k).x-y k‖^2 := by
    have pts := trial_mem h s₀ seed r k
    have hv : (v k).x ∈ memory r (k+1) := average_mem _ (seen_mono _ (Nat.le_succ k) pts.1)
      (prox_mem h _ _ _ r k pts.2)
    change h ((r k).value (v k).x) ≤ h ((r k).residual+(r k).jacobian ((v k).x-y k))+_ ↔ _
    rw [value_exact A O seed ξ I ho k hv,(jet k).1,(jet k).2]
    rfl
  have large (k) (cap : L ≤ (t k).2) : good k := by
    apply (passes k).mpr
    have hh := model.upper (y k) (v k).x
    simp only [add_zero] at hh
    apply hh.trans
    gcongr
  have failed (n j : ℕ) (bad : ∀ i < j, ¬ good (n+i)) :
      (t (n+j)).1 = (t n).1 ∧ (t (n+j)).2 = (2:ℝ)^j*(t n).2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨h₁,h₂⟩ := ih (fun i hi ↦ bad i (by omega))
      rw [show n+(j+1) = n+j+1 by omega,update,ite_eq_right (bad j (by omega))]
      exact ⟨h₁,by dsimp only; rw [h₂,pow_succ]; ring⟩
  have hit (n : ℕ) : ∃ j : ℕ, good (n+j) := by
    by_contra! none
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (L/(t n).2) (by norm_num : (1:ℝ)<2)
    apply none j (large _ ?_)
    rw [(failed n j (fun i _ ↦ none i)).2]
    exact ((div_lt_iff₀ (positive n)).mp hj).le
  let i (n : ℕ) := Nat.find (hit n)
  let T : ℕ → ℕ := Nat.rec 0 (fun _ n ↦ n+i n+1)
  let atTrial := fun k ↦ T k+i (T k)
  let M := fun k ↦ (t (atTrial k)).2
  let S := fun k ↦ (t (T k)).2
  let it := fun k ↦ (t (T k)).1
  have yes (k) : good (atTrial k) := Nat.find_spec (hit _)
  have early (k j : ℕ) (hj : j < i (T k)) : ¬ good (T k+j) := Nat.find_min (hit _) hj
  have fixed (k) := failed (T k) (i (T k)) (early k)
  have next (k) : t (T (k+1)) = (v (atTrial k),M k/2) := by
    change t (atTrial k+1) = _
    rw [update,ite_eq_left (yes k)]
  have Mpos (k) : 0 < M k := positive _
  have bounded (N : ℕ) (hn : 0 < N) := Upper.backtracking_count S (fun k ↦ i (T k)) hs₀
    (fun k ↦ by change (t (T (k+1))).2 = _; rw [next]; exact congrArg (·/2) (fixed k).2)
    (fun k j hj ↦ by
      have hj' := (failed (T k) j (fun l hl ↦ early k l (hl.trans hj))).2
      exact lt_of_not_ge fun hlt ↦ early k j hj (large _ (hj' ▸ hlt))) N hn
  have cap (k) : M k ≤ max s₀ (2*L) := (fixed k).2.le.trans ((bounded 1 (by decide)).1 k)
  have stepEq (k) : it (k+1) = advance (M k) (compositeProx h) (it k) (r (atTrial k)) := by
    change (t (T (k+1))).1 = _
    rw [next]
    exact congrArg (fun z ↦ advance (M k) (compositeProx h) z (r (atTrial k))) (fixed k).1
  have center (k) : y (atTrial k) = average (M k) (it k) (it k).u :=
    congrArg (fun z : Iterate E ↦ average (M k) z z.u) (fixed k).1
  have wt (k) : (it (k+1)).A = (it k).A + weight (it k).A (M k) := by rw [stepEq]; rfl
  have wtpos (k) : 0 ≤ (it k).A := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [wt]; exact add_nonneg ih (weight_spec ih (Mpos k)).1.le
  have run : Accelerated m M (fun k ↦ (it k).A) (fun k ↦ (it k).x) (fun k ↦ (it k).u)
      (fun k ↦ y (atTrial k)) := by
    refine ⟨rfl,rfl,wt,fun k ↦ ?_,fun k ↦ ?_,fun k ↦ ?_⟩
    · rw [center,wt]; rfl
    · have hp := composite_prox h minor.1 minor.2.1 (y (atTrial k)) (it k).u (r (atTrial k))
        (weight_spec (wtpos k) (Mpos k)).1
      rw [(jet _).1,(jet _).2] at hp
      rw [stepEq]
      simpa only [center k,m,advance,weight,LongTails.Algorithms.ProxLinear.weight] using hp
    · rw [wt,stepEq]; rfl
  have stop (k) : h (I.F (it (k+1)).x) ≤ m (y (atTrial k)) (it (k+1)).x +
      M k/2*‖(it (k+1)).x-y (atTrial k)‖^2 := by
    have hh := (passes _).mp (yes k)
    have hx : it (k+1) = v (atTrial k) := congrArg Prod.fst (next k)
    rwa [hx]
  have hmod : Model (h ∘ I.F) m (max s₀ (2*L)) 0 := ⟨model.convex,model.lower,fun a b ↦ by
    apply (model.upper a b).trans
    have : L ≤ max s₀ (2*L) := le_trans (by linarith) (le_max_right _ _)
    gcongr⟩
  refine ⟨T,rfl,strictMono_nat_of_lt_succ (fun k ↦ by change T k < T k+i (T k)+1; omega),?_⟩
  intro k
  dsimp only
  have time (n : ℕ) : T n = ∑ j ∈ Finset.range n, (i (T j)+1) := by
    induction n with
    | zero => simp [T]
    | succ n ih =>
      rw [Finset.sum_range_succ,←ih]
      change T n+i (T n)+1 = T n+(i (T n)+1)
      omega
  have cost := (bounded (k+1) (by omega)).2
  rw [show S 0 = s₀ from rfl] at cost
  have paid := congrArg (Nat.cast : ℕ → ℝ) (time (k+1))
  push_cast at paid
  refine ⟨paid.le.trans (by simpa only [Nat.cast_add,Nat.cast_one] using cost),
    (it (k+1)).A,weight_pos run Mpos k,
    weights_growth run Mpos cap k,?_⟩
  rw [execution_output]
  have rate := (accelerated_rate run Mpos hmod le_rfl cap (fun i ↦ by simpa only [add_zero,Function.comp_apply] using stop i) w k).1
  change h (I.F (it (k+1)).x)-h (I.F w) ≤ _
  simpa only [Function.comp_apply,show (it 0).x = 0 from rfl,sub_zero,mul_zero,add_zero] using rate

end GaussNewton.ConvexModels

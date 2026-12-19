import LongTails.Setups.DelayedStochasticConvex
import LongTails.Algorithms.DelayedStochasticConvex
import LongTails.Proofs.Execution
import LongTails.Proofs.SgdConvex
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace OracleTemplate.DelayedStochasticConvex

open LongTails.Setups.DelayedStochasticConvex
open OracleTemplate.StochasticGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Type} [MeasurableSpace Ω]

noncomputable def delayedOracle
    (p : ProbabilityMeasure Ω) (oracle : E → Ω → E) (x0 : E) (k : ℕ) : Oracle E E 1 where
  Seed := fun _ => Ω
  law := ⟨Measure.infinitePi (fun _ : ℕ => (p : Measure Ω)), inferInstance⟩
  answer := fun h (_, x) seed => oracle (stalePoint x0 h x k) seed

noncomputable def step (_p : ProbabilityMeasure Ω) (oracle : E → Ω → E) (x0 : E)
    (k τ : ℕ) (η : ℝ) (ξ : ℕ → Ω)
    (sc : WaitState E τ × List ((Fin 1 × E) × E)) :=
  let q := waitingQuery sc.1
  let r := oracle (stalePoint x0 sc.2 q.2 k) (ξ sc.2.length)
  (waitingUpdate η τ sc.1 r, sc.2 ++ [(q, r)])

lemma execute_step (p : ProbabilityMeasure Ω) (oracle : E → Ω → E) (x0 : E)
    (k τ : ℕ) (η : ℝ) (T : ℕ) (seed : (waitingSgd η x0 τ).Seed)
    (ξ : (j : ℕ) → (delayedOracle p oracle x0 k).Seed j) :
    execute (delayedOracle p oracle x0 k) (waitingSgd η x0 τ) (fun _ => T) seed ξ =
      waitingOutput x0 ((step p oracle x0 k τ η (fun j => (ξ j : Ω)))^[T]
        (({ round := 0, phase := 0, point := x0, total := 0 } : WaitState E τ), [])).1 := by
  rw [execute_indexed]
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma stalePoint_of_append_suffix (x0 : E)
    (h suffix : List ((Fin 1 × E) × E)) (x : E)
    (hq : ∀ e ∈ suffix, e.1.2 = x) (k : ℕ) (hk : k ≤ suffix.length) :
    stalePoint x0 (h ++ suffix) x k = x := by
  revert k
  induction suffix using List.reverseRecOn with
  | nil =>
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact stalePoint_zero x0 h x
  | append_singleton s e ih =>
      intro k hk
      have he : e.1.2 = x := hq e (by simp)
      cases k with
      | zero => exact stalePoint_zero x0 (h ++ (s ++ [e])) x
      | succ k =>
          have hk' : k ≤ s.length := by
            simp only [List.length_append, List.length_singleton] at hk
            omega
          have ihs : stalePoint x0 (h ++ s) x k = x :=
            ih (fun y hy => hq y (by simp [hy])) k hk'
          rw [← List.append_assoc, stalePoint_succ, he]
          exact ihs

lemma step_ignore (p : ProbabilityMeasure Ω) (oracle : E → Ω → E) (x0 : E) (k τ : ℕ)
    (η : ℝ) {r ℓ : ℕ} (hℓ : ℓ < τ)
    (h : List ((Fin 1 × E) × E)) (x sum : E) (ξ : ℕ → Ω) :
    step p oracle x0 k τ η ξ
        ({ round := r, phase := phaseOf τ ℓ (le_of_lt hℓ), point := x, total := sum }, h) =
      ({ round := r, phase := phaseOf τ (ℓ + 1) (Nat.succ_le_of_lt hℓ),
          point := x, total := sum },
        h ++ [((0, x), oracle (stalePoint x0 h x k) (ξ h.length))]) := by
  simp [step, waitingQuery, waitingUpdate, nextPhase, phaseOf, ne_of_lt hℓ, hℓ]

lemma step_last (p : ProbabilityMeasure Ω) (oracle : E → Ω → E) (x0 : E) (k τ : ℕ)
    (η : ℝ) (hk : k ≤ τ) {r : ℕ}
    (h h' suffix : List ((Fin 1 × E) × E)) (x sum : E) (ξ : ℕ → Ω)
    (hsuffix : h' = h ++ suffix) (hlen : h.length = r * (τ + 1))
    (hmap : suffix.map (fun e => e.1.2) = List.replicate τ x) :
    step p oracle x0 k τ η ξ
        ({ round := r, phase := phaseOf τ τ le_rfl, point := x, total := sum }, h') =
      ({ round := r + 1, phase := 0, point := x - η • oracle x (ξ (r * (τ + 1) + τ)),
          total := sum + x },
        h' ++ [((0, x), oracle x (ξ (r * (τ + 1) + τ)))]) := by
  have hq : ∀ e ∈ suffix, e.1.2 = x := by
    intro e he
    have hmem : e.1.2 ∈ List.replicate τ x := by
      rw [← hmap]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    exact List.eq_of_mem_replicate hmem
  have hslen : suffix.length = τ := by
    have := congrArg List.length hmap
    simpa using this
  have hstale : stalePoint x0 h' x k = x := by
    rw [hsuffix]
    exact stalePoint_of_append_suffix x0 h suffix x hq k (by rw [hslen]; exact hk)
  have hlen' : h'.length = r * (τ + 1) + τ := by
    rw [hsuffix, List.length_append, hlen, hslen]
  simp [step, waitingQuery, waitingUpdate, phaseOf, hstale, hlen']

lemma step_phase (p : ProbabilityMeasure Ω) (oracle : E → Ω → E) (x0 : E) (k τ : ℕ)
    (η : ℝ) (r ℓ : ℕ) (hℓ : ℓ ≤ τ)
    (h : List ((Fin 1 × E) × E)) (x sum : E) (ξ : ℕ → Ω) :
    ((step p oracle x0 k τ η ξ)^[ℓ]
      ({ round := r, phase := 0, point := x, total := sum }, h)).1 =
        (⟨r, phaseOf τ ℓ hℓ, x, sum⟩ : WaitState E τ) ∧
    ∃ suffix,
      ((step p oracle x0 k τ η ξ)^[ℓ]
        ({ round := r, phase := 0, point := x, total := sum }, h)).2 = h ++ suffix ∧
      suffix.length = ℓ ∧
      suffix.map (fun e => e.1.2) = List.replicate ℓ x := by
  revert hℓ
  induction ℓ with
  | zero =>
      intro hℓ
      refine ⟨?_, [], by simp, by simp, by simp⟩
      change ({ round := r, phase := 0, point := x, total := sum } : WaitState E τ) =
        { round := r, phase := phaseOf τ 0 hℓ, point := x, total := sum }
      ext <;> simp [phaseOf]
  | succ ℓ ih =>
      intro hℓ
      have hℓ' : ℓ ≤ τ := Nat.le_of_succ_le hℓ
      have hℓlt : ℓ < τ := Nat.lt_of_succ_le hℓ
      obtain ⟨hstate, suffix, hsuffix, hslen, hmap⟩ := ih hℓ'
      have hsc : (step p oracle x0 k τ η ξ)^[ℓ]
          ({ round := r, phase := 0, point := x, total := sum }, h) =
          ({ round := r, phase := phaseOf τ ℓ hℓ', point := x, total := sum },
            h ++ suffix) := Prod.ext hstate hsuffix
      rw [Function.iterate_succ_apply', hsc]
      rw [step_ignore (p := p) (oracle := oracle) (x0 := x0) (k := k) (τ := τ) (η := η)
        (r := r) (ℓ := ℓ) (hℓ := hℓlt) (h := h ++ suffix) (x := x) (sum := sum) (ξ := ξ)]
      let e : (Fin 1 × E) × E :=
        ((0, x), oracle (stalePoint x0 (h ++ suffix) x k) (ξ (h ++ suffix).length))
      refine ⟨?_, suffix ++ [e], ?_, ?_, ?_⟩
      · change (⟨r, phaseOf τ (ℓ + 1) (Nat.succ_le_of_lt hℓlt), x, sum⟩ : WaitState E τ) =
          ⟨r, phaseOf τ (ℓ + 1) hℓ, x, sum⟩
        ext <;> simp [phaseOf]
      · change h ++ suffix ++ [e] = h ++ (suffix ++ [e])
        rw [List.append_assoc]
      · simp [hslen]
      · change List.map (fun e' => e'.1.2) (suffix ++ [e]) = List.replicate (ℓ + 1) x
        simp [List.map_append, hmap, List.replicate_succ', e]

lemma step_round (p : ProbabilityMeasure Ω) (oracle : E → Ω → E) (x0 : E) (k τ : ℕ)
    (η : ℝ) (hk : k ≤ τ) (r : ℕ)
    (h : List ((Fin 1 × E) × E)) (hlen : h.length = r * (τ + 1))
    (x sum : E) (ξ : ℕ → Ω) :
    ((step p oracle x0 k τ η ξ)^[τ + 1]
      ({ round := r, phase := 0, point := x, total := sum }, h)).1 =
        (⟨r + 1, 0, x - η • oracle x (ξ (r * (τ + 1) + τ)), sum + x⟩ : WaitState E τ) ∧
    ((step p oracle x0 k τ η ξ)^[τ + 1]
      ({ round := r, phase := 0, point := x, total := sum }, h)).2.length =
        (r + 1) * (τ + 1) := by
  let init := ({ round := r, phase := 0, point := x, total := sum } : WaitState E τ)
  let scτ := (step p oracle x0 k τ η ξ)^[τ] (init, h)
  have hphase := step_phase p oracle x0 k τ η r τ le_rfl h x sum ξ
  obtain ⟨hstate, suffix, hsuffix, hslen, hmap⟩ := hphase
  have hscτ : scτ = ({ round := r, phase := phaseOf τ τ le_rfl, point := x, total := sum },
      h ++ suffix) := Prod.ext hstate hsuffix
  have hscτ' : (step p oracle x0 k τ η ξ)^[τ]
      ({ round := r, phase := 0, point := x, total := sum }, h) =
      ({ round := r, phase := phaseOf τ τ le_rfl, point := x, total := sum }, h ++ suffix) := by
    simpa [scτ] using hscτ
  rw [Function.iterate_succ_apply', hscτ']
  rw [step_last p oracle x0 k τ η hk h (h ++ suffix) suffix x sum ξ rfl hlen hmap]
  refine ⟨rfl, ?_⟩
  simp only [List.length_append, List.length_singleton, hlen, hslen]
  ring

omit [MeasurableSpace Ω] in
lemma run_snoc (oracle : E → Ω → E) (η : ℝ) {K : ℕ}
    (x : E) (ξ : Fin (K + 1) → Ω) :
    run oracle η (K + 1) x ξ =
      let r := run oracle η K x (fun i : Fin K => ξ i.castSucc)
      (r.1 - η • oracle r.1 (ξ (Fin.last K)), r.2 + r.1) := by
  induction K generalizing x with
  | zero => simp [run]
  | succ K ih =>
      rw [show run oracle η (K + 1 + 1) x ξ =
          ((run oracle η (K + 1) (x - η • oracle x (ξ 0))
              (fun i : Fin (K + 1) => ξ i.succ)).1,
           x + (run oracle η (K + 1) (x - η • oracle x (ξ 0))
              (fun i : Fin (K + 1) => ξ i.succ)).2)
        from rfl]
      rw [ih]
      rw [show run oracle η (K + 1) x (fun i : Fin (K + 1) => ξ i.castSucc) =
          ((run oracle η K (x - η • oracle x (ξ 0))
              (fun i : Fin K => ξ i.succ.castSucc)).1,
           x + (run oracle η K (x - η • oracle x (ξ 0))
              (fun i : Fin K => ξ i.succ.castSucc)).2)
        from rfl]
      simp only [Fin.succ_castSucc, Fin.succ_last, add_assoc]

omit [MeasurableSpace Ω] in
lemma run_snoc_selected (oracle : E → Ω → E) (η : ℝ) (τ K : ℕ)
    (x0 : E) (ξ : ℕ → Ω) :
    run oracle η (K + 1) x0 (fun j : Fin (K + 1) => ξ (j * (τ + 1) + τ)) =
      let r := run oracle η K x0 (fun j : Fin K => ξ (j * (τ + 1) + τ))
      (r.1 - η • oracle r.1 (ξ (K * (τ + 1) + τ)), r.2 + r.1) := by
  simpa [Fin.val_last] using run_snoc (oracle := oracle) (η := η) (K := K) x0
    (fun j : Fin (K + 1) => ξ (j * (τ + 1) + τ))

lemma rounds_state (p : ProbabilityMeasure Ω) (oracle : E → Ω → E) (x0 : E) (k τ : ℕ)
    (η : ℝ) (hk : k ≤ τ) (K : ℕ) (ξ : ℕ → Ω) :
    ((step p oracle x0 k τ η ξ)^[(τ + 1) * K]
      (({ round := 0, phase := 0, point := x0, total := 0 } : WaitState E τ), [])).1 =
        (⟨K, 0,
          (run oracle η K x0 (fun j : Fin K => ξ (j * (τ + 1) + τ))).1,
          (run oracle η K x0 (fun j : Fin K => ξ (j * (τ + 1) + τ))).2⟩ : WaitState E τ) ∧
    ((step p oracle x0 k τ η ξ)^[(τ + 1) * K]
      (({ round := 0, phase := 0, point := x0, total := 0 } : WaitState E τ), [])).2.length =
        (τ + 1) * K := by
  induction K with
  | zero => simp [run]
  | succ K ih =>
      let scK := (step p oracle x0 k τ η ξ)^[(τ + 1) * K]
        (({ round := 0, phase := 0, point := x0, total := 0 } : WaitState E τ), [])
      obtain ⟨hstate, hlen⟩ := ih
      let xK := (run oracle η K x0 (fun j : Fin K => ξ (j * (τ + 1) + τ))).1
      let sumK := (run oracle η K x0 (fun j : Fin K => ξ (j * (τ + 1) + τ))).2
      have hscK : scK = ({ round := K, phase := 0, point := xK, total := sumK }, scK.2) :=
        Prod.ext hstate rfl
      have hlen' : scK.2.length = K * (τ + 1) := by
        simpa [scK, Nat.mul_comm] using hlen
      have hround := step_round p oracle x0 k τ η hk K scK.2 hlen' xK sumK ξ
      have hW : (τ + 1) * (K + 1) = (τ + 1) + (τ + 1) * K := by ring
      have hrun := run_snoc_selected (oracle := oracle) (η := η) (τ := τ) K x0 ξ
      rw [hW, Function.iterate_add_apply]
      rw [show (step p oracle x0 k τ η ξ)^[(τ + 1) * K]
          (({ round := 0, phase := 0, point := x0, total := 0 } : WaitState E τ), []) = scK
        from rfl]
      rw [hscK]
      refine ⟨?_, ?_⟩
      · simpa [xK, sumK, hrun] using hround.1
      · have h : (K + 1) * (τ + 1) = τ + 1 + (τ + 1) * K := by ring
        simpa [h] using hround.2

lemma execute_waitingSgd (p : ProbabilityMeasure Ω) (oracle : E → Ω → E) (x0 : E)
    (k τ : ℕ) (η : ℝ) (hk : k ≤ τ) (K : ℕ) (hK : 0 < K) (seed : Unit) (ξ : ℕ → Ω) :
    execute (delayedOracle p oracle x0 k) (waitingSgd η x0 τ)
        (fun _ => (τ + 1) * K) seed ξ =
      (K : ℝ)⁻¹ • (run oracle η K x0 (fun j : Fin K => ξ (j * (τ + 1) + τ))).2 := by
  have hrounds := rounds_state p oracle x0 k τ η hk K ξ
  let ξ' : (j : ℕ) → (delayedOracle p oracle x0 k).Seed j := fun j => ξ j
  have hexec := execute_step (p := p) (oracle := oracle) (x0 := x0) (k := k) (τ := τ) (η := η)
    (T := (τ + 1) * K) (seed := seed) (ξ := ξ')
  rw [hexec]
  have hout : waitingOutput x0
      ((step p oracle x0 k τ η (fun j => (ξ' j : Ω)))^[(τ + 1) * K]
        (({ round := 0, phase := 0, point := x0, total := 0 } : WaitState E τ), [])).1 =
      (K : ℝ)⁻¹ • (run oracle η K x0 (fun j : Fin K => ξ (j * (τ + 1) + τ))).2 := by
    rw [hrounds.1]
    simp [waitingOutput, hK.ne']
  simpa using hout

lemma selected_measurePreserving
    (p : Measure Ω) [IsProbabilityMeasure p] (τ K : ℕ) :
    MeasurePreserving (fun ξ : ℕ → Ω => fun j : Fin K => ξ (j * (τ + 1) + τ))
      (Measure.infinitePi fun _ : ℕ => p) (Measure.pi fun _ : Fin K => p) := by
  refine ⟨by fun_prop, ?_⟩
  have hi : ProbabilityTheory.iIndepFun (fun k : ℕ => fun ξ : ℕ → Ω => ξ k)
      (Measure.infinitePi fun _ : ℕ => p) :=
    ProbabilityTheory.iIndepFun_infinitePi (fun _ => measurable_id)
  have hinj : Function.Injective (fun j : Fin K => j * (τ + 1) + τ) := by
    intro a b hab
    have h : a.val * (τ + 1) + τ = b.val * (τ + 1) + τ := by simpa using hab
    have hmul : a.val * (τ + 1) = b.val * (τ + 1) := Nat.add_right_cancel h
    have hpos : 0 < τ + 1 := Nat.succ_pos τ
    exact Fin.ext (Nat.mul_right_cancel hpos hmul)
  have hp := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin K => (measurable_pi_apply (i * (τ + 1) + τ)).aemeasurable)).mp
      (hi.precomp (g := fun i : Fin K => i * (τ + 1) + τ) hinj)
  simpa only [Measure.infinitePi_map_eval] using hp

end OracleTemplate.DelayedStochasticConvex

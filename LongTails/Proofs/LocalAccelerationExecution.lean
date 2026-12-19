import LongTails.Proofs.LocalAccelerationBudget
import LongTails.Proofs.LocalAccelerationRounds
import LongTails.Proofs.Execution

open OracleTemplate MeasureTheory LongTails.Algorithms.LocalAcceleration
open LongTails.Setups.IntermittentPairedGradients

namespace LongTails.Proofs.LocalAcceleration

variable {p : Params} {q : ℝ} (g : p.E → p.Ω → p.E)

lemma program_eq (z v a : p.E) (t n i : ℕ) (s : p.E × p.E × p.E) (ξ : ℕ → p.Ω) :
    run g n (plan q p.K t z v a n i s) ξ = finish (walk p g q t z v a n i s ξ) := by
  induction n generalizing i s ξ with
  | zero => rfl
  | succ n ih => rw [plan, run, walk, ih]; rfl

lemma reply_eq (hp : Valid p) (z v a : p.E) (t : ℕ) (ξ : ℕ → p.Ω) :
    answer p g (request q p t z v (some a)) ξ 0 = epoch p g q t z v a ξ := by
  simp only [answer, request, hp.workers, ↓reduceDIte, ↓reduceIte, zero_mul, zero_add]
  exact program_eq g z v a t p.K 0 (z,v,v) ξ

noncomputable def indexed (p : Params) (g : p.E → p.Ω → p.E) (q : ℝ)
    (ξ : ℕ → ℕ → p.Ω) (s : (algorithm q p).State × ℕ) :
    (algorithm q p).State × ℕ :=
  ((algorithm q p).update s.1 (answer p g ((algorithm q p).query s.1).2 (ξ s.2)), s.2+1)

lemma two_calls (hp : Valid p) (s : p.E × p.E) (t j : ℕ) (ξ : ℕ → ℕ → p.Ω) :
    indexed p g q ξ (indexed p g q ξ ((t,s,none),j)) =
      ((t+1,epoch p g q t s.1 s.2 (snapshot p g s.1 (ξ j)) (ξ (j+1)), none), j+2) := by
  rw [← reply_eq g hp]
  rfl

lemma indexed_output (hp : Valid p) (n : ℕ) (s : p.E × p.E) (t j : ℕ) (ξ : ℕ → ℕ → p.Ω) :
    output q p ((indexed p g q ξ)^[2*n] ((t,s,none), j)).1 =
      (rounds p g q n t s (fun i => ξ (j+i))).1 := by
  induction n generalizing s t j with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_succ_apply,
      Function.iterate_one, two_calls g hp]
    erw [ih]
    rw [rounds.eq_2]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 2]

lemma execution (hp : Valid p) (P : ProbabilityMeasure (ℕ → ℕ → p.Ω)) (R : ℕ)
    (seed : (algorithm q p).Seed) (ξ : ℕ → ℕ → p.Ω) :
    execute (oracle p g P) (algorithm q p) (fun _ => 2*R) seed ξ =
      (rounds p g q R 0 (p.x0,p.x0) ξ).1 := by
  rw [execute_indexed_of_answer (oracle p g P) (algorithm q p) (2*R) seed ξ
    (fun j a => answer p g a.2 (ξ j)) (by intros; rfl)]
  simpa only [Nat.zero_add] using! indexed_output (q := q) g hp R (p.x0,p.x0) 0 0 ξ

open LongTails.Setups.StochasticGeneralizedSmoothAndConvex (IID)

lemma accuracy {f : p.E → ℝ} {r : p.E} {μ : Measure p.Ω} [IsProbabilityMeasure μ]
    {ν : Measure (ℕ → p.Ω)} [IsProbabilityMeasure ν]
    {P : Measure (ℕ → ℕ → p.Ω)} [IsProbabilityMeasure P]
    (h : Model p f g μ r) (hp : Valid p)
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ ν)
    (ho : IID (fun i (ξ : ℕ → ℕ → p.Ω) => ξ i) ν P) :
    let out := fun ξ => (rounds p g (tuning p) (duration p) 0 (p.x0,p.x0) ξ).1
    Measurable out ∧ Integrable (fun ξ => f (out ξ) - f r) P ∧
      (∫ ξ, f (out ξ) - f r ∂P) ≤ p.ε := by
  intro out
  let R := duration p
  let q := tuning p
  let A := q * ((R : ℝ)+3)^2
  have hs := schedule hp
  have hr : R ≠ 0 := hs.rounds.ne'
  have hq : 0 < q := hs.pos
  have hA : 0 < A := by unfold A; positivity
  have hm : Measurable out :=
    (rounds_measurable h q R 0 (s := fun _ => (p.x0,p.x0)) measurable_const
      (measurable_id (α := ℕ → ℕ → p.Ω))).fst
  have hf : Measurable f := (continuous_iff_continuousAt.mpr
    (fun y => (h.grad y).continuousAt)).measurable
  have hb := rounds_bound h hs hd ho R 0 (by simp [R]) (p.x0,p.x0)
  let F := fun ξ => credit p q R f r (rounds p g q R 0 (p.x0,p.x0) ξ)
  have hl (ξ) : f (out ξ) - f r ≤ F ξ / A := by
    apply (le_div_iff₀ hA).mpr
    unfold F credit
    rw [ite_eq_right hr]
    unfold outer
    rw [mul_comm]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hi := (hb.1.div_const A).mono_nonneg ((hf.comp hm).sub_const (f r)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => gap_pos h (out ξ)) (Filter.Eventually.of_forall hl)
  refine ⟨hm, hi, (integral_mono hi (hb.1.div_const A) hl).trans ?_⟩
  erw [integral_div]
  apply (div_le_iff₀ hA).mpr
  rw [mul_comm]
  apply hb.2.trans
  apply le_trans _ (expense hp)
  simp only [credit, ↓reduceIte, R]
  exact add_le_add_left (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) h.radius 2) _) _

lemma success {f : p.E → ℝ} {r : p.E} {μ : Measure p.Ω} [IsProbabilityMeasure μ]
    {ν : Measure (ℕ → p.Ω)} [IsProbabilityMeasure ν]
    (P : ProbabilityMeasure (ℕ → ℕ → p.Ω))
    (h : Model p f g μ r) (hp : Valid p)
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ ν)
    (ho : IID (fun i (ξ : ℕ → ℕ → p.Ω) => ξ i) ν (P : Measure _)) :
    let A := algorithm (tuning p) p
    spec.successful p f (fun seed : A.Seed × (ℕ → ℕ → p.Ω) =>
      execute (oracle p g P) A (fun _ => 2 * duration p) seed.1 seed.2)
      ⟨(A.law : Measure _).prod (P : Measure _), inferInstance⟩ := by
  intro A
  have he : (fun seed : A.Seed × (ℕ → ℕ → p.Ω) =>
      execute (oracle p g P) A (fun _ => 2 * duration p) seed.1 seed.2) =
      fun seed => (rounds p g (tuning p) (duration p) 0 (p.x0,p.x0) seed.2).1 := by
    funext seed
    exact execution g hp P _ _ _
  rw [he]
  obtain ⟨hm, hi, hu⟩ := accuracy g h hp hd ho
  refine ⟨hm.comp measurable_snd, r, h.minimum, hi.comp_snd _, ?_⟩
  change (∫ seed : A.Seed × (ℕ → ℕ → p.Ω),
    f (rounds p g (tuning p) (duration p) 0 (p.x0,p.x0) seed.2).1 - f r
    ∂(A.law : Measure A.Seed).prod (P : Measure _)) ≤ p.ε
  rw [integral_fun_snd (fun ξ =>
    f (rounds p g (tuning p) (duration p) 0 (p.x0,p.x0) ξ).1 - f r), probReal_univ, one_smul]
  exact hu

end LongTails.Proofs.LocalAcceleration

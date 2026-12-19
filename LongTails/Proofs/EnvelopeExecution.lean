import LongTails.Proofs.EnvelopeSearch
import LongTails.Proofs.Execution

namespace LongTails.Proofs.EnvelopeExecution

open OracleTemplate MeasureTheory LongTails.Setups.EnvelopeSaddle
open LongTails.Algorithms.AdaptiveSaddle EnvelopeScale EnvelopeDescent EnvelopeSearch
open Classical

noncomputable section

variable {p : Params} {Δ c : ℝ}

def next (q : Public) (f : Point q → ℝ) (s : State q) : State q :=
  update q s (jet (q := q) f (query s))

def safe (p : Params) (Δ : ℝ) (f : Point p.toPublic → ℝ) (k : ℕ) : State p.toPublic → Prop
  | .start a => ready p Δ a ∧
      potential p Δ f a + k * (Δ / p.B / 8192) ≤ potential p Δ f (.high 0)
  | .done x => stationary p.toPublic f x
  | _ => False

lemma one_round (hp : Shape p.toProfile) (hb : band p Δ) (hB : 0 < p.B) (hc : 0 < c)
    (hcost : complexity (instanceBounds p Δ c) ≤ p.B)
    {f : Point p.toPublic → ℝ} {O : Oracle (Point p.toPublic) (Reply p.toPublic)}
    (hf : legal (instanceBounds p Δ c) f O)
    (k : ℕ) (s : State p.toPublic) (hi : safe p Δ f k s) :
    safe p Δ f (k + 1) ((next p.toPublic f)^[3] s) := by
  cases s with
  | done y => exact hi
  | check | verify => contradiction
  | start a =>
    obtain ⟨ha, hacc⟩ := hi
    have hh := stake_pos hp hb hB ha
    let x := anchor a
    let h := stake a
    let y := flow p.toPublic h x (jet (q := p.toPublic) f x)
    let z := proposal p.toPublic h y (jet (q := p.toPublic) f y)
    have hstep : (next p.toPublic f)^[3] (.start a) =
        next p.toPublic f (if stationary p.toPublic f y then .done y else .verify a (f x) z) := by
      rfl
    rw [hstep]
    by_cases hn : stationary p.toPublic f y
    · rw [ite_eq_left hn]
      exact hn
    rw [ite_eq_right hn]
    have hr := regular hp (gap_pos hp hb) hc
    have hu : Δ / p.B ≤ unitDrop (instanceBounds p Δ c) := by
      unfold unitDrop
      rw [le_inv_comm₀ (div_pos (gap_pos hp hb) (by positivity)) (rate_pos hr), inv_div]
      apply (le_div_iff₀ (gap_pos hp hb)).mpr
      rw [mul_comm]
      exact hcost
    have hbad : ¬ f z + h / 4096 ≤ f x → Δ / p.B < h := by
      intro hno
      apply lt_of_not_ge
      intro hs
      exact hno (trial hr hh (hs.trans hu) hf.1 hf.2.1 x hn)
    obtain ⟨ha', he⟩ := progress hp hb hB (f := f) hf.2.2.1 ha (z := z) hbad
    change safe p Δ f (k + 1) (.start (advance (p := p.toPublic) z (decide (f z + h / 4096 ≤ f x)) a))
    refine ⟨ha', ?_⟩
    push_cast
    unfold h x
    linarith

lemma count_large (hp : Shape p.toProfile) (hb : band p Δ) (hB : 0 < p.B)
    (f : Point p.toPublic → ℝ) :
    let n : ℕ := 2 ^ 15 * p.B + 3 * Nat.size p.K
    potential p Δ f (.high 0) ≤ (n : ℝ) * (Δ / p.B / 8192) := by
  have hd := gap_pos hp hb
  have hB' : (1 : ℝ) ≤ p.B := by exact_mod_cast hB
  have hB₀ : (0 : ℝ) < p.B := by positivity
  simp only [potential, effort, Nat.sub_zero, depth]
  push_cast
  field_simp
  linarith [mul_le_mul_of_nonneg_right hB' hd.le]

lemma certified_output (hp : Shape p.toProfile) (hb : band p Δ) (hB : 0 < p.B) (hc : 0 < c)
    (hcost : complexity (instanceBounds p Δ c) ≤ p.B)
    (f : Point p.toPublic → ℝ) (O : Oracle (Point p.toPublic) (Reply p.toPublic))
    (hf : legal (instanceBounds p Δ c) f O) (n : ℕ)
    (hn : potential p Δ f (.high 0) ≤ (n : ℝ) * (Δ / p.B / 8192)) :
    let A := algorithm p.toPublic
    spec.successful p f (fun ω : A.Seed × ((k : ℕ) → O.Seed k) =>
      execute O A (fun _ => 3 * n) ω.1 ω.2)
      ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  let s := (next p.toPublic f)^[3 * n] (.start (.high 0))
  have hi : safe p Δ f n s := by
    unfold s
    rw [Function.iterate_mul]
    clear hn
    induction n with
    | zero => exact ⟨Nat.zero_le _, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact one_round hp hb hB hc hcost hf k _ ih
  have hout : stationary p.toPublic f (output s) := by
    cases hs : s <;> rw [hs] at hi
    case done y => exact hi
    case check => contradiction
    case verify => contradiction
    case start a =>
      obtain ⟨h₁, h₂⟩ := hi
      exfalso
      linarith [positive hp hb hB (f := f) hf.2.2.1 h₁]
  let A := algorithm p.toPublic
  have he (a : A.Seed) (b : (k : ℕ) → O.Seed k) :
      execute O A (fun _ => 3 * n) a b = output s := by
    rw [execute_eq_of_answer_eq O (jet (q := p.toPublic) f) hf.2.2.2, execute_iterate]
    rfl
  let P : ProbabilityMeasure (A.Seed × ((k : ℕ) → O.Seed k)) :=
    ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩
  have huniv : {ω : A.Seed × ((k : ℕ) → O.Seed k) |
      stationary p.toPublic f (execute O A (fun _ => 3 * n) ω.1 ω.2)} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, he, hout]
  change MeasurableSet _ ∧ 1 - p.η ≤ (P : Measure (A.Seed × ((k : ℕ) → O.Seed k))).real _
  rw [huniv, probReal_univ]
  exact ⟨MeasurableSet.univ, sub_le_self _ hp.risk.le⟩

end

end LongTails.Proofs.EnvelopeExecution

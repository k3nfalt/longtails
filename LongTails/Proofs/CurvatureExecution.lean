import LongTails.Proofs.CurvatureModel
import LongTails.Proofs.CurvatureExposure
import LongTails.Proofs.Execution

open OracleTemplate MeasureTheory

set_option exponentiation.threshold 1024

namespace LongTails.Proofs.CurvatureExecution

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

open LongTails.Setups.StochasticFullHessianSosp
open CurvatureBits CurvatureFamily CurvatureExposure CurvatureModel
open scoped Topology RealInnerProductSpace
open Filter

variable {d M K B : ℕ} [NeZero M] [NeZero B]

noncomputable def stream (B M : ℕ) [NeZero B] : Measure (ℕ → Coin B M) :=
  Measure.infinitePi (fun _ : ℕ => law B M)

instance streamProb : IsProbabilityMeasure (stream B M) := by unfold stream; infer_instance

variable (h : 2 * K * M ≤ d) (r a : ℝ)

noncomputable def oracle (B : ℕ) [NeZero B] (θ : Labels K M) :
    Oracle (Space d) (Jet d) where
  Seed := fun _ => Coin B M
  law := ⟨stream B M, inferInstance⟩
  answer := fun _ (_, x) ω => jet (loss h θ r a ω) x

abbrev Policy (d : ℕ) := Algorithm (Space d) (Jet d) (Space d)

variable (A : Policy d) (seed : A.Seed) (ω : ℕ → Coin B M) (N : ℕ)

omit [NeZero B] in
lemma same_reply {θ θ' : Labels K M} {w : Coin B M} {x : Space d}
    (he : sample h θ w =ᶠ[𝓝 (r • x)] sample h θ' w) :
    jet (loss h θ r a w) x = jet (loss h θ' r a w) x := by
  have ht : Tendsto (fun y : Space d => r • y) (𝓝 x) (𝓝 (r • x)) :=
    (show Continuous (fun y : Space d => r • y) by fun_prop).continuousAt
  have hv : loss h θ r a w =ᶠ[𝓝 x] loss h θ' r a w :=
    (he.comp_tendsto ht).mono fun _ hy => congrArg (a * ·) hy
  exact Prod.ext hv.eq_of_nhds (Prod.ext hv.gradient_eq hv.gradient.fderiv_eq)

noncomputable def run (θ : Labels K M) : ℕ → A.State
  | 0 => A.initial seed
  | t + 1 =>
    let s := run θ t
    if t < N then A.update s (jet (loss h θ r a (ω t)) (A.query s).2) else s

noncomputable def point (t : ℕ) (s : A.State) : Space d :=
  r • (if t < N then (A.query s).2 else A.output s)

def pulse (t : ℕ) := (ω t).1.val = 0

def probe (t : ℕ) (s : A.State) := hit h (point r A N t s)

omit [NeZero B] in
lemma process (m : ℕ) :
    Process m (pulse ω) (fun t => (ω t).2) (run h r a A seed ω N) (probe h r A N) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro θ θ' i t hd ha hb hi hs he
  simp only [run, he]
  by_cases ht : t < N
  · rw [ite_eq_left ht, ite_eq_left ht]
    have qa : Quiet h θ m (count (pulse ω) t) (r • (A.query (run h r a A seed ω N θ' t)).2) := by
      simpa only [Safe, probe, point, ite_eq_left ht, he, Quiet] using ha
    have qb : Quiet h θ' m (count (pulse ω) t) (r • (A.query (run h r a A seed ω N θ' t)).2) := by
      simpa only [Safe, probe, point, ite_eq_left ht, Quiet] using hb
    rw [same_reply h r a (concealed h θ (ω := ω t) hd qa qb hi hs)]
  · simp [ht]

lemma execute_run (θ : Labels K M) :
    execute (oracle h r a B θ) A (fun _ => N) seed ω =
      A.output (run h r a A seed ω N θ N) := by
  let step := fun sc : A.State × ℕ =>
    (A.update sc.1 (jet (loss h θ r a (ω sc.2)) (A.query sc.1).2), sc.2 + 1)
  have e (t : ℕ) (ht : t ≤ N) :
      step^[t] (A.initial seed, 0) = (run h r a A seed ω N θ t, t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (by omega), run, ite_eq_left (by omega)]
  refine (execute_indexed_of_answer (oracle h r a B θ) A N seed ω
    (fun t q => jet (loss h θ r a (ω t)) q.2) (fun _ q => by cases q; rfl)).trans ?_
  exact congrArg (fun sc => A.output (Prod.fst sc)) (e N le_rfl)

lemma count_win {m : ℕ}
    (ok : Labels K M → Space d → Prop)
    (hw : ∀ θ x, ok θ x → ¬ Quiet h θ m (count (pulse ω) N) (r • x))
    (hM : 8 * (N + 1 : ℝ) * K * 2 ^ m * (2 ^ 278 * ((K : ℝ) + 1)) ≤ M) :
    ∑ θ, ind (ok θ (execute (oracle h r a B θ) A (fun _ => N) seed ω)) ≤
      (Fintype.card (Labels K M) : ℝ) / 8 := by
  let win := fun θ => ok θ (execute (oracle h r a B θ) A (fun _ => N) seed ω)
  have hitWin (θ) (hy : win θ) :
      ∃ t ≤ N, ¬ Safe m (pulse ω) (run h r a A seed ω N) (probe h r A N) θ t := by
    refine ⟨N, le_rfl, ?_⟩
    unfold win at hy
    rw [execute_run] at hy
    simpa only [Safe, probe, point, lt_self_iff_false, ite_false, Quiet] using hw θ _ hy
  have he := (process h r a A seed ω N m).total
    (fun t x l => few h (point r A N t x) l) N win hitWin
  have hpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  apply le_of_mul_le_mul_left _ hpos
  refine he.trans ?_
  have ht := mul_le_mul_of_nonneg_right hM
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Labels K M)))
  linarith only [ht]

end LongTails.Proofs.CurvatureExecution

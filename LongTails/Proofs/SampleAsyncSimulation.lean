import LongTails.Proofs.SampleAsyncOracle
import LongTails.Proofs.SampleAsyncHiding

open MeasureTheory OracleTemplate LongTails.Setups.SampleDependentAsync
open scoped RealInnerProductSpace
noncomputable section

namespace LongTails.Proofs.SampleAsync

open LongTails.Proofs.AbcChain LongTails.Proofs.AbcHardFunction LongTails.Proofs.AbcHardGeometry
open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcHardExecution
open LongTails.Proofs.FiniteSumNondualLowerComponents LongTails.Proofs.SmoothConvexFiniteGeometry

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

open LongTails.Proofs.AbcHardSimulation

variable {M d D n H : ℕ}

def reveal (π : Fin (n+1) ↪ Fin D) (x : Space D) (i : Fin M) (u : Fin H) (r : ℕ) :=
  let m := stageUpTo r (sel π x)
  knownGrad π m x - cut n x +
    if m < r then ((H:ℝ) * tick i u) • (visibleGrad π (m+1) x - knownGrad π m x) else 0

lemma reveal_prefix (π ρ : Fin (n+1) ↪ Fin D) (x : Space D) (i : Fin M) (u : Fin H)
    (r : ℕ) (h : ∀ k : Fin (n+1), k.val < r → π k = ρ k) :
    reveal π x i u r = reveal ρ x i u r := by
  have he : stageUpTo r (sel π x) = stageUpTo r (sel ρ x) := by
    apply stageUpTo_congr
    intro k hk
    rw [sel_apply,sel_apply,h k hk]
  have hl := stageUpTo_le r (sel ρ x)
  unfold reveal
  rw [he]
  dsimp only
  rw [knownGrad_prefix π ρ _ _ (fun k hk => h k (by omega))]
  split
  · rw [visibleGrad_prefix π ρ _ _ (fun k hk => h k (by omega))]
  · rfl

lemma reveal_eq (π : Fin (n+1) ↪ Fin D) (x : Space D) (i : Fin M) (u : Fin H)
    (l r : ℕ) (hl : l ≤ r) (ha : u.val = i.val → l < r ∨ n+1 ≤ r)
    (hh : ‖x‖ ≤ 2 * radius n → ∀ k : Fin (n+1), l ≤ k.val → |sel π x k| ≤ 1/4) :
    reveal π x i u r = emission π x i u := by
  by_cases hx : 2*radius n ≤ ‖x‖
  · simp only [reveal,emission,secret,slope,knownGrad_outside π _ _ hx,hardGrad_outside π _ hx,
      visibleGrad_outside π _ _ hx,sub_self,smul_zero,ite_self,add_zero]
  have hs := hh (le_of_not_ge hx)
  have he := stageUpTo_eq r _ (fun k hk => hs k (by omega))
  have hm : stage (sel π x) ≤ l := by
    rw [← stageUpTo_eq l _ hs]
    exact stageUpTo_le _ _
  simp only [reveal,he,emission,slope,secret,noise,sub_smul,one_smul]
  split
  · rw [visibleGrad_eq π _ _ (small_of_stage _)]
    abel
  · by_cases hf : n+1 ≤ stage (sel π x)
    · rw [knownGrad_full π _ _ hf]
      simp
    · have hne : u.val ≠ i.val := fun e => by have := ha e; omega
      simp only [tick,ite_eq_right hne,mul_zero,zero_smul]
      abel

variable {p : Params}

def pretend (b : Blocks M d p.d) (S : Scale) (π : MapSet M n d)
    (s : ℕ → Fin H) (i : Fin M) (t : ℕ) (x : Point p) (u : Fin H) :=
  (S.a / S.lam) • pack b (fun j =>
    if j = i then reveal (π i) (part b S p.x0 x i) i u (depth p s i (t+1))
    else emission (π j) (part b S p.x0 x j) j u)

def sim (A : Server p) (a : A.Seed) (b : Blocks M d p.d) (S : Scale)
    (π : MapSet M n d) (s : ℕ → Fin H) (i : Fin M) :=
  played A a M s (pretend (p := p) b S π s i)

lemma played_congr (A : Server p) (a : A.Seed) (s : ℕ → Fin H)
    (f g : ℕ → Point p → Fin H → Point p) (t : ℕ)
    (h : ∀ j < t, f j = g j) :
    played A a M s f t = played A a M s g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [played_succ,played_succ,ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h t (Nat.lt_succ_self _)]

lemma sim_prefix (A : Server p) (a : A.Seed) (b : Blocks M d p.d) (S : Scale)
    (π ρ : MapSet M n d) (s : ℕ → Fin H) (i : Fin M) (t : ℕ)
    (he : ∀ j, j ≠ i → π j = ρ j)
    (h : ∀ k : Fin (n+1), k.val < depth p s i t → π i k = ρ i k) :
    sim A a b S π s i t = sim A a b S ρ s i t := by
  apply played_congr
  intro l hl
  have hm := depth_mono p s i (show l+1 ≤ t from hl)
  funext x u
  unfold pretend
  apply congrArg ((S.a / S.lam) • ·)
  apply congrArg (pack b)
  funext j
  split
  · exact reveal_prefix _ _ _ _ _ _ (fun k hk => h k (lt_of_lt_of_le hk hm))
  · rename_i hj
    rw [he _ hj]

lemma actual_run [NeZero H] (A : Server p) (a : A.Seed) (b : Blocks M d p.d) (S : Scale)
    (π : MapSet M n d) (s : ℕ → Fin H) (t : ℕ) :
    execute (hard (p := p) H b S π) A (fun _ => t) a (prefixes p s) =
      A.output (played A a M s (fun _ => report b S π p.x0) t).1 := by
  refine (execute_play A a (tape H) (report b S π p.x0) (order p H M) s t).trans ?_
  have e : move (report b S π p.x0) (order p H M) s =
      fun h x => (who p M s h.length,
        report b S π p.x0 (pool h x (who p M s h.length)).1
          (s (pool h x (who p M s h.length)).2)) := by
    funext h x
    simp only [move,order_eq]
  rw [e]
  rfl

lemma same [NeZero H] (A : Server p) (a : A.Seed) (b : Blocks M d p.d) (S : Scale)
    (π : MapSet M n d) (s : ℕ → Fin H) (i : Fin M) (N : ℕ)
    (hh : ∀ t < N, let x := part b S p.x0 (A.query (sim A a b S π s i t).1).2 i
                   ‖x‖ ≤ 2 * radius n →
                    ∀ k : Fin (n+1), depth p s i t ≤ k.val → |sel (π i) x k| ≤ 1/4) :
    execute (hard (p := p) H b S π) A (fun _ => N) a (prefixes p s) =
      A.output (sim A a b S π s i N).1 := by
  refine (actual_run A a b S π s N).trans ?_
  suffices he : played A a M s (fun _ => report b S π p.x0) N = sim A a b S π s i N by rw [he]
  induction N with
  | zero => rfl
  | succ t ih =>
    let ans := pretend (p := p) b S π s i
    let z := sim A a b S π s i t
    let job := pool z.2 (A.query z.1).2 (who p M s t)
    obtain ⟨j,hj,hx,hk⟩ := advance A a s i ans t
    have hr : ans t job.1 (s job.2) = report b S π p.x0 job.1 (s job.2) := by
      unfold ans pretend report
      apply congrArg ((S.a/S.lam) • ·)
      apply congrArg (pack b)
      funext k
      split
      · rename_i e; subst k
        apply reveal_eq _ _ _ _ (depth p s i j) _ (depth_mono p s i (by omega))
          (fun h => Or.inl (hk h))
        change job.1 = (A.query (sim A a b S π s i j).1).2 at hx
        rw [hx]
        exact hh j (by omega)
      · rfl
    have hprev := ih (fun j hj => hh j (by omega))
    rw [played_succ,hprev]
    unfold sim
    rw [played_succ]
    exact congrArg (fun y => (A.update z.1 (who p M s t,y),
      ((A.query z.1).2,who p M s t)::z.2)) hr.symm

end LongTails.Proofs.SampleAsync

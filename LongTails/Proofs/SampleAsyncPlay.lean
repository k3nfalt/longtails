import LongTails.Setups.SampleDependentAsync
import LongTails.Proofs.Execution

open OracleTemplate MeasureTheory LongTails.Setups.SampleDependentAsync

noncomputable section

namespace LongTails.Proofs.SampleAsync

variable {p : Params} {Ω : Type} [MeasurableSpace Ω]

lemma tape_measurable : Measurable (prefixes p (Ω := Ω)) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun i => measurable_pi_apply i.val

lemma refresh (past : List (Event p)) (y x : Point p) (i : Worker p) :
    pending ((y,i)::past) x i = (x, Fin.last (p.W.val + past.length)) := by
  simp [pending]

lemma retained (past : List (Event p)) (y x : Point p) (i j : Worker p) (hne : i ≠ j) :
    pending ((y,j)::past) x i = ((pending past y i).1, (pending past y i).2.castSucc) := by
  simp [pending, hne]

lemma distinct (past : List (Event p)) (x : Point p) :
    Function.Injective (fun i : Worker p => (pending past x i).2.val) := by
  induction past generalizing x with
  | nil => exact fun _ _ h => Fin.ext h
  | cons e past ih =>
    obtain ⟨y,j⟩ := e
    intro i k h
    change (pending _ _ i).2.val = (pending _ _ k).2.val at h
    by_cases hi : i = j
    · subst i
      by_cases hk : k = j
      · exact hk.symm
      rw [refresh, retained _ _ _ _ _ hk] at h
      exact False.elim ((pending past y k).2.isLt.ne h.symm)
    · by_cases hk : k = j
      · subst k
        rw [retained _ _ _ _ _ hi, refresh] at h
        exact False.elim ((pending past y i).2.isLt.ne h)
      rw [retained _ _ _ _ _ hi, retained _ _ _ _ _ hk] at h
      exact ih y h

def pool : List (Event p) → Point p → Worker p → Point p × ℕ
  | [], x => fun i => (x,i.val)
  | (y,j)::past, x => Function.update (pool past y) j (x,p.W.val + past.length)

lemma job_identity (past : List (Event p)) (x : Point p) (i : Worker p) :
    ((pending past x i).1, (pending past x i).2.val) = pool past x i := by
  induction past generalizing x with
  | nil => rfl
  | cons e past ih =>
    obtain ⟨y,j⟩ := e
    by_cases h : i = j
    · subst i
      rw [refresh, pool, Function.update_self]
      rfl
    rw [retained _ _ _ _ _ h, pool, Function.update_of_ne h]
    exact ih y

lemma selected_job (P : ProbabilityMeasure (ℕ → Ω)) (g : Point p → Ω → Point p)
    (choose : Scheduler p Ω) (h : List ((Fin 1 × Point p) × Reply p)) (x : Point p)
    (s : ℕ → Ω) :
    (workers P g choose).answer h (0,x) (prefixes p s h.length) =
      let past := (h.map fun e => (e.1.2, e.2.1)).reverse
      let i := choose past.length (past.get, x, prefixes p s past.length)
      let job := pool past x i
      (i, g job.1 (s job.2)) := by
  have hc (n m : ℕ) (he : n = m)
      (ht : (Fin (p.W.val + n) → Ω) = (Fin (p.W.val + m) → Ω)) :
      ht.mpr (prefixes p s m) = prefixes p s n := by
    subst m
    rfl
  unfold workers
  dsimp only
  rw [hc _ h.length (by simp) _, ← job_identity]
  rfl


abbrev Server (p : Params) := Algorithm (Point p) (Reply p) (Point p)

def play (A : Server p) (a : A.Seed)
    (act : List (Event p) → Point p → Reply p) : ℕ → A.State × List (Event p)
  | 0 => (A.initial a, [])
  | t+1 =>
    let z := play A a act t
    let x := (A.query z.1).2
    let r := act z.2 x
    (A.update z.1 r, (x,r.1) :: z.2)

lemma play_length (A : Server p) (a : A.Seed) (act : List (Event p) → Point p → Reply p)
    (t : ℕ) : (play A a act t).2.length = t := by
  induction t <;> simp_all [play]

def move (g : Point p → Ω → Point p) (c : Scheduler p Ω) (s : ℕ → Ω)
    (h : List (Event p)) (x : Point p) : Reply p :=
  let i := c h.length (h.get,x,prefixes p s h.length)
  let j := pool h x i
  (i,g j.1 (s j.2))

lemma execute_play (A : Server p) (a : A.Seed) (P : ProbabilityMeasure (ℕ → Ω))
    (g : Point p → Ω → Point p) (c : Scheduler p Ω) (s : ℕ → Ω) (B : ℕ) :
    execute (workers P g c) A (fun _ => B) a (prefixes p s) =
      A.output (play A a (move g c s) B).1 := by
  let step := fun z : A.State × List ((Fin 1 × Point p) × Reply p) =>
    let q := A.query z.1
    let r := (workers P g c).answer z.2 q (prefixes p s z.2.length)
    (A.update z.1 r, z.2 ++ [(q,r)])
  let tr := fun z : A.State × List ((Fin 1 × Point p) × Reply p) =>
    (z.1,(z.2.map fun e => (e.1.2,e.2.1)).reverse)
  have he (t : ℕ) : tr (step^[t] (A.initial a,[])) = play A a (move g c s) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', play, ← ih]
      generalize step^[t] (A.initial a,[]) = z
      have hq : A.query z.1 = (0,(A.query z.1).2) := Prod.ext (Subsingleton.elim _ _) rfl
      have hr : (workers P g c).answer z.2 (A.query z.1) (prefixes p s z.2.length) =
          move g c s (tr z).2 (A.query z.1).2 := by
        conv_lhs => rw [hq]
        exact selected_job P g c z.2 _ s
      simp only [step, hr, tr, List.map_append, List.map_cons, List.map_nil,
        List.reverse_append, List.reverse_singleton, List.singleton_append]

  refine (execute_indexed (workers P g c) A B a (prefixes p s)).trans ?_
  exact congrArg (fun z : A.State × List (Event p) => A.output z.1) (he B)

lemma pool_distinct (h : List (Event p)) (x : Point p) :
    Function.Injective fun i => (pool h x i).2 := by
  simp only [← job_identity]
  exact distinct h x

lemma pool_lt (h : List (Event p)) (x : Point p) (i : Worker p) :
    (pool h x i).2 < p.W.val + h.length := by
  rw [← job_identity]
  exact (pending h x i).2.isLt

lemma pool_origin (A : Server p) (a : A.Seed) (act : List (Event p) → Point p → Reply p)
    (t : ℕ) (i : Worker p) :
    let z := play A a act t
    let job := pool z.2 (A.query z.1).2 i
    ∃ j ≤ t, job.1 = (A.query (play A a act j).1).2 ∧
        (j = 0 ∨ job.2 = p.W.val + (j-1)) := by
  induction t with
  | zero => exact ⟨0,le_rfl,rfl,Or.inl rfl⟩
  | succ t ih =>
    simp only [play, pool, Function.update_apply, play_length]
    split
    · exact ⟨t+1,le_rfl,rfl,Or.inr rfl⟩
    · obtain ⟨j,hj,hx,hk⟩ := ih
      exact ⟨j,by omega,hx,hk⟩

end LongTails.Proofs.SampleAsync

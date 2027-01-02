import LongTails.Proofs.SampleAsyncPlay

open OracleTemplate MeasureTheory LongTails.Setups.SampleDependentAsync

noncomputable section

namespace LongTails.Proofs.SampleAsync

variable {p : Params} {H M : ℕ}

def earliest (p : Params) (v : Worker p → ℕ) : Worker p :=
  (Finset.exists_min_image Finset.univ v Finset.univ_nonempty).choose

lemma earliest_le (v : Worker p → ℕ) (i : Worker p) :
    v (earliest p v) ≤ v i :=
  (Finset.exists_min_image Finset.univ v Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ _)


def duration (M : ℕ) (u : Fin H) := 1 + if u.val < M then H else 0

def clock (p : Params) (M : ℕ) (s : ℕ → Fin H) : ℕ → Worker p → ℕ
  | 0 => fun i => duration M (s i.val)
  | t+1 =>
    let v := clock p M s t
    let i := earliest p v
    Function.update v i (v i + duration M (s (p.W.val+t)))

def who (p : Params) (M : ℕ) (s : ℕ → Fin H) (t : ℕ) := earliest p (clock p M s t)

def start (p : Params) (M : ℕ) (s : ℕ → Fin H) : ℕ → ℕ
  | 0 => 0
  | t+1 => clock p M s t (who p M s t)

lemma start_bound (p : Params) (M : ℕ) (s : ℕ → Fin H) (t : ℕ) (i : Worker p) :
    start p M s t ≤ clock p M s t i := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ t =>
    simp only [start, clock, Function.update_apply]
    have := earliest_le (clock p M s t) i
    unfold who
    split <;> omega

lemma start_mono (p : Params) (M : ℕ) (s : ℕ → Fin H) : Monotone (start p M s) :=
  monotone_nat_of_le_succ fun t => start_bound p M s t _

lemma clock_agree (p : Params) (M : ℕ) (s r : ℕ → Fin H) (t : ℕ)
    (h : ∀ j < p.W.val+t, s j = r j) : clock p M s t = clock p M r t := by
  induction t with
  | zero =>
    funext i
    simp only [clock,h _ (show i.val < _ by simp)]
  | succ t ih =>
    rw [clock,clock,ih (fun j hj => h j (by omega)),h _ (by omega)]

def order (p : Params) (H M : ℕ) : Scheduler p (Fin H) :=
  fun t z => who p M (fun j => z.2.2 ⟨j % (p.W.val + t),
    Nat.mod_lt _ (Nat.add_pos_left p.W.property _)⟩) t

lemma order_measurable (p : Params) (H M t : ℕ) : Measurable (order p H M t) := by
  let f := fun u : Fin (p.W.val+t) → Fin H =>
    who p M (fun j => u ⟨j % (p.W.val + t), Nat.mod_lt _ (Nat.add_pos_left p.W.property _)⟩) t
  exact (measurable_of_countable f).comp measurable_snd.snd

lemma order_eq (p : Params) (M : ℕ) (s : ℕ → Fin H) (t : ℕ)
    (h : Fin t → Event p) (x : Point p) :
    order p H M t (h,x,prefixes p s t) = who p M s t := by
  unfold order who
  apply congrArg (earliest p)
  apply clock_agree
  intro j hj
  simp only [prefixes,Nat.mod_eq_of_lt hj]

lemma clock_sum (p : Params) (M : ℕ) (s : ℕ → Fin H) (t : ℕ) :
    ∑ i, clock p M s t i = ∑ j ∈ Finset.range (p.W.val+t), duration M (s j) := by
  induction t with
  | zero =>
    rw [Nat.add_zero, ← Fin.sum_univ_eq_sum_range]
    rfl
  | succ t ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, ← ih]
    let k := who p M s t
    have e (i : Worker p) : clock p M s (t+1) i = clock p M s t i +
        if i = k then duration M (s (p.W.val+t)) else 0 := by
      simp only [clock, Function.update_apply,k,who]
      split <;> simp_all
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

def before (p : Params) (t : ℕ) := if t = 0 then 0 else p.W.val + t - 1

def visits (s : ℕ → Fin H) (i : Fin M) (u : ℕ) :=
  ∑ j ∈ Finset.range u, if (s j).val = i.val then 1 else 0

lemma visits_mono (s : ℕ → Fin H) (i : Fin M) : Monotone (visits s i) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (by intros; omega)

def depth (p : Params) (s : ℕ → Fin H) (i : Fin M) (t : ℕ) :=
  min (start p M s t / (H+1)) (visits s i (before p t))

lemma depth_mono (p : Params) (s : ℕ → Fin H) (i : Fin M) : Monotone (depth p s i) := by
  intro a b hab
  apply min_le_min (Nat.div_le_div_right (start_mono p M s hab))
  apply visits_mono
  unfold before
  split_ifs <;> omega

def played (A : Server p) (a : A.Seed) (M : ℕ) (s : ℕ → Fin H)
    (ans : ℕ → Point p → Fin H → Point p) (t : ℕ) :=
  play A a (fun h x =>
    let i := who p M s h.length
    let job := pool h x i
    (i,ans h.length job.1 (s job.2))) t

lemma played_succ (A : Server p) (a : A.Seed) (M : ℕ) (s : ℕ → Fin H)
    (ans : ℕ → Point p → Fin H → Point p) (t : ℕ) :
    played A a M s ans (t+1) =
      let z := played A a M s ans t
      let x := (A.query z.1).2
      let i := who p M s t
      let job := pool z.2 x i
      (A.update z.1 (i,ans t job.1 (s job.2)),(x,i)::z.2) := by
  simp only [played, play, play_length]

lemma issued (A : Server p) (a : A.Seed) (M : ℕ) (s : ℕ → Fin H)
    (ans : ℕ → Point p → Fin H → Point p) (t : ℕ) (k : Worker p) :
    let z := played A a M s ans t
    let job := pool z.2 (A.query z.1).2 k
    ∃ j ≤ t, job.1 = (A.query (played A a M s ans j).1).2 ∧
        before p j ≤ job.2 ∧ job.2 < p.W.val+t ∧
        clock p M s t k = start p M s j + duration M (s job.2) := by
  induction t with
  | zero => exact ⟨0, le_rfl, rfl, Nat.zero_le _, k.isLt, (Nat.zero_add _).symm⟩
  | succ t ih =>
    have hl : (played A a M s ans t).2.length = t := play_length _ _ _ _
    simp only [played_succ,pool,Function.update_apply,hl,clock,who]
    split
    · refine ⟨t+1,le_rfl,?_,?_,?_,?_⟩
      · rw [played_succ]; rfl
      · simp [before]
      · omega
      · rfl
    · obtain ⟨j,hj,hx,hb,hu,hc⟩ := ih
      exact ⟨j,by omega,hx,hb,by omega,hc⟩

lemma advance (A : Server p) (a : A.Seed) (s : ℕ → Fin H) (i : Fin M)
    (ans : ℕ → Point p → Fin H → Point p) (t : ℕ) :
    let z := played A a M s ans t
    let job := pool z.2 (A.query z.1).2 (who p M s t)
    ∃ j ≤ t, job.1 = (A.query (played A a M s ans j).1).2 ∧
      ((s job.2).val = i.val → depth p s i j + 1 ≤ depth p s i (t+1)) := by
  let k := who p M s t
  let z := played A a M s ans t
  let u := (pool z.2 (A.query z.1).2 k).2
  obtain ⟨j,hj,hx,hb,hu,hc⟩ := issued A a M s ans t k
  refine ⟨j,hj,hx,?_⟩
  intro hi
  have hs : start p M s (t+1) = start p M s j + (H+1) := by
    change clock p M s t k = _
    rw [hc,duration,ite_eq_left (hi.trans_lt i.isLt), Nat.add_comm 1]
  have hv : visits s i (before p j) + 1 ≤ visits s i (before p (t+1)) := by
    have he : visits s i (u+1) = visits s i u + 1 := by
      unfold visits
      rw [Finset.sum_range_succ,ite_eq_left hi]
    have h₁ := visits_mono s i hb
    have h₂ : visits s i (u+1) ≤ visits s i (before p (t+1)) :=
      visits_mono s i (by simp [before]; exact hu)
    rw [he] at h₂
    exact (Nat.add_le_add_right h₁ _).trans h₂
  unfold depth
  rw [hs,Nat.add_div_right _ (by omega)]
  omega

end LongTails.Proofs.SampleAsync

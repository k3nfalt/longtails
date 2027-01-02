import LongTails.Proofs.SampleAsyncPlay
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

open OracleTemplate MeasureTheory LongTails.Setups.SampleDependentAsync
noncomputable section

namespace LongTails.Proofs.SampleAsync

variable {p : Params} {Ω : Type} [MeasurableSpace Ω]

lemma consistent (p : Params) (P : ProbabilityMeasure (ℕ → Ω))
    {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : Z × (ℕ → Ω) => (z.1,prefixes p z.2))
      (ν.prod (P : Measure _)) (ν.prod ((P.map (prefixes p)) : Measure _)) := by
  have hm := tape_measurable (p := p) (Ω := Ω)
  refine ⟨measurable_fst.prodMk (hm.comp measurable_snd),?_⟩
  have he := Measure.map_prod_map ν (P : Measure _) (measurable_id (α := Z)) hm
  rw [Measure.map_id] at he
  exact he.symm

section Measurability

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

inductive History : (X → List Y) → Prop
  | nil : History (fun _ => [])
  | cons {r : X → Y} {h : X → List Y} :
    Measurable r → History h → History (fun x => r x :: h x)

lemma History.append {h k : X → List Y} (hh : History h) (hk : History k) :
    History (fun x => h x ++ k x) := by
  induction hh with
  | nil => exact hk
  | cons hr _ ih => exact History.cons hr ih

lemma History.rev {h : X → List Y} (hh : History h) :
    History (fun x => (h x).reverse) := by
  induction hh with
  | nil => exact .nil
  | cons hr _ ih =>
    simp only [List.reverse_cons]
    exact ih.append (.cons hr .nil)

lemma History.map {h : X → List Y} (hh : History h) {f : Y → Z} (hf : Measurable f) :
    History (fun x => (h x).map f) := by
  induction hh with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (hf.comp hr) ih

lemma History.vector {h : X → List Y} (hh : History h) :
    ∃ (n : ℕ) (u : X → Fin n → Y), Measurable u ∧ ∀ x, h x = List.ofFn (u x) := by
  induction hh with
  | nil => exact ⟨0,fun _ => Fin.elim0,measurable_const,fun _ => by simp⟩
  | @cons r _ hr _ ih =>
    obtain ⟨n,u,hu,e⟩ := ih
    refine ⟨n+1,fun x => Fin.cons (r x) (u x),Measurable.of_eval ?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hr
      | succ i =>
        simp only [Fin.cons_succ]
        exact (measurable_pi_apply i).comp hu
    · intro x
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, e]

lemma random_index {I : Type} [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] {i : X → I} (hi : Measurable i)
    {f : X → I → Y} (hf : ∀ j, Measurable fun x => f x j) :
    Measurable (fun x => f x (i x)) := by
  have hh : Measurable fun z : X × I => f z.1 z.2 :=
    measurable_from_prod_countable_left hf
  exact hh.comp (measurable_id.prodMk hi)

lemma pool_measurable {h : X → List (Event p)} (hh : History h)
    {x : X → Point p} (hx : Measurable x) (i : Worker p) :
    Measurable fun z => pool (h z) (x z) i := by
  induction hh generalizing x with
  | nil => exact hx.prodMk measurable_const
  | @cons r h hr hh ih =>
    obtain ⟨n,u,_,he⟩ := hh.vector
    have hl (z) : (h z).length = n := by simp [he]
    simp only [pool, Function.update_apply, hl]
    exact Measurable.ite (measurableSet_eq_fun measurable_const hr.snd)
      (hx.prodMk measurable_const) (ih hr.fst)

abbrev Tape (p : Params) (Ω : Type) := (n : ℕ) → Fin (p.W.val+n) → Ω

def extend (p : Params) (u : Tape p Ω) (n i : ℕ) :=
  if h : i < p.W.val+n then u n ⟨i,h⟩ else u n ⟨0,Nat.lt_of_lt_of_le p.W.property (Nat.le_add_right _ _)⟩

omit [MeasurableSpace Ω] in
lemma extend_eq (u : Tape p Ω) (n : ℕ) : prefixes p (extend p u n) n = u n := by
  funext j
  simp [prefixes, extend]

lemma value_measurable {u : X → Tape p Ω} (hu : Measurable u)
    {h : X → List (Event p)} (hh : History h) {j : X → ℕ} (hj : Measurable j) :
    Measurable fun z => extend p (u z) (h z).length (j z) := by
  obtain ⟨n,v,_,e⟩ := hh.vector
  have hl (z) : (h z).length = n := by simp [e]
  simp only [hl]
  refine random_index hj ?_
  intro k
  unfold extend
  split <;> exact (measurable_pi_apply _).comp ((measurable_pi_apply n).comp hu)

def selectWorker (c : Scheduler p Ω) (past : List (Event p)) (x : Point p)
    (u : Tape p Ω) :=
  c past.length (past.get, x, u past.length)

lemma select_measurable {c : Scheduler p Ω} (hc : ∀ n, Measurable (c n))
    {h : X → List (Event p)} (hh : History h)
    {x : X → Point p} (hx : Measurable x) {u : X → Tape p Ω} (hu : Measurable u) :
    Measurable fun z => selectWorker c (h z) (x z) (u z) := by
  obtain ⟨n,v,hv,e⟩ := hh.vector
  have he (z) : selectWorker c (h z) (x z) (u z) = c n (v z,x z,u z n) := by
    have key (m : ℕ) (w : Fin m → Event p) (e1 : m = n)
        (e2 : List.ofFn w = List.ofFn (v z)) :
        c m (w,x z,u z m) = c n (v z,x z,u z n) := by
      subst m
      rw [List.ofFn_injective e2]
    exact key _ _ (by simp [e]) (by simp [e])
  simp only [he]
  exact (hc n).comp (hv.prodMk (hx.prodMk ((measurable_pi_apply n).comp hu)))

abbrev Log (p : Params) := List ((Fin 1 × Point p) × Reply p)

def events (l : Log p) := (l.map fun e => (e.1.2,e.2.1)).reverse

lemma single_reply (P : ProbabilityMeasure (ℕ → Ω)) (g : Point p → Ω → Point p)
    (c : Scheduler p Ω) (h : Log p) (x : Point p) (u : Tape p Ω) :
    (workers P g c).answer h (0,x) (u h.length) =
      let past := events h
      let i := selectWorker c past x u
      let job := pool past x i
      (i,g job.1 (extend p u past.length job.2)) := by
  have he : (events h).length = h.length := by simp [events]
  have hr := selected_job P g c h x (extend p u (events h).length)
  have hj : prefixes p (extend p u (events h).length) h.length = u h.length := by
    rw [he, extend_eq]
  rw [hj] at hr
  dsimp only [events, selectWorker] at *
  simp only [extend_eq] at hr
  exact hr

lemma reply_measurable (P : ProbabilityMeasure (ℕ → Ω)) {g : Point p → Ω → Point p}
    (hg : Measurable (Function.uncurry g)) {c : Scheduler p Ω} (hc : ∀ n, Measurable (c n))
    {h : X → Log p} (hh : History h)
    {x : X → Point p} (hx : Measurable x) {u : X → Tape p Ω} (hu : Measurable u) :
    Measurable fun z => (workers P g c).answer (h z) (0,x z) (u z (h z).length) := by
  have he : History (fun z => events (h z)) :=
    (hh.map (measurable_fst.snd.prodMk measurable_snd.fst)).rev
  have hi := select_measurable hc he hx hu
  have hp := random_index hi (f := fun z i => pool (events (h z)) (x z) i)
    (pool_measurable he hx)
  simp only [single_reply]
  exact hi.prodMk (hg.comp (hp.fst.prodMk (value_measurable hu he hp.snd)))

lemma server_measurable (A : Algorithm (Point p) (Reply p) (Point p))
    (ha : measurableServer A) {h : X → Log p} (hh : History h)
    {s : X → A.Seed} (hs : Measurable s) :
    Measurable fun z =>
      let state := ((h z).map Prod.snd).foldl A.update (A.initial (s z))
      ((A.query state).2, A.output state) := by
  obtain ⟨n,v,hv,e⟩ := (hh.map measurable_snd).vector
  simp only [e]
  exact (ha n).comp (hs.prodMk hv)

lemma measured_output (A : Algorithm (Point p) (Reply p) (Point p))
    (ha : measurableServer A) (P : ProbabilityMeasure (ℕ → Ω)) {g : Point p → Ω → Point p}
    (hg : Measurable (Function.uncurry g)) {c : Scheduler p Ω} (hc : ∀ n, Measurable (c n))
    (B : ℕ) :
    Measurable fun z : A.Seed × Tape p Ω =>
      execute (workers P g c) A (fun _ => B) z.1 z.2 := by
  let step := fun (u : Tape p Ω) (r : A.State × Log p) =>
    let q := A.query r.1
    let a := (workers P g c).answer r.2 q (u r.2.length)
    (A.update r.1 a, r.2 ++ [(q,a)])
  let run := fun (n : ℕ) (z : A.Seed × Tape p Ω) =>
    (step z.2)^[n] (A.initial z.1,[])
  have sides (n : ℕ) : History (fun z => (run n z).2) ∧
      ∀ z, (run n z).1 = ((run n z).2.map Prod.snd).foldl A.update (A.initial z.1) := by
    induction n with
    | zero => exact ⟨.nil, fun _ => rfl⟩
    | succ n ih =>
      have hm := server_measurable A ha ih.1 (s := Prod.fst) measurable_fst
      have hq : Measurable fun z => A.query (run n z).1 := by
        have hq (z : A.Seed × Tape p Ω) :
            A.query (run n z).1 = (0,(A.query (run n z).1).2) :=
          Prod.ext (Subsingleton.elim _ _) rfl
        simp_rw [show (fun z => A.query (run n z).1) =
            (fun z => (0,(A.query (run n z).1).2)) from funext hq]
        simp only [ih.2]
        exact measurable_const.prodMk hm.fst
      have hr := reply_measurable P hg hc ih.1 hq.snd (u := Prod.snd) measurable_snd
      have hr' : Measurable fun z =>
          (workers P g c).answer (run n z).2 (A.query (run n z).1)
            (z.2 (run n z).2.length) := by
        convert hr using 1
        funext z
        rw [show (0,(A.query (run n z).1).2) = A.query (run n z).1 from
          Prod.ext (Subsingleton.elim _ _) rfl]
      have he (z) : run (n+1) z = step z.2 (run n z) := Function.iterate_succ_apply' _ _ _
      simp only [he]
      refine ⟨ih.1.append (.cons (hq.prodMk hr') .nil),?_⟩
      intro z
      simp only [step, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
        List.foldl_cons, List.foldl_nil, ih.2]
  have he : (fun z : A.Seed × Tape p Ω =>
      execute (workers P g c) A (fun _ => B) z.1 z.2) = fun z => A.output (run B z).1 :=
    funext fun z => execute_indexed (workers P g c) A B z.1 z.2
  rw [he]
  simp only [(sides B).2]
  exact (server_measurable A ha (sides B).1 (s := Prod.fst) measurable_fst).snd

lemma genuine_accuracy (p : Params) (hp : spec.valid p) (f : Point p → ℝ)
    (O : Oracle (Point p) (Reply p)) (ho : spec.admissible p f O)
    (A : Algorithm (Point p) (Reply p) (Point p)) (ha : spec.allowedAlgorithm p A)
    (B : ℕ) :
    let out := fun z : A.Seed × ((k : ℕ) → O.Seed k) =>
      execute O A (fun _ => B) z.1 z.2
    let P := (A.law : Measure _).prod (O.law : Measure _)
    spec.successful p f out ⟨P, inferInstance⟩ ↔
      (∫ z, ‖gradient f (out z)‖^2 ∂P) ≤ p.ε^2 := by
  obtain ⟨_,hl,_,Ω,m,μ,Q,g,c,_,hg,hG,hc,rfl⟩ := ho
  intro out P
  have hm : Measurable out := measured_output A ha Q hg.measurable hc B
  have hc' : Continuous (gradient f) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨p.L,hp.1.le⟩) (by
      intro x y
      rw [dist_eq_norm, dist_eq_norm]
      exact hl x y)).continuous
  have hb (x : Point p) : ‖gradient f x‖ ≤ p.G := by
    rw [← hg.unbiased x]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ (hG x)) |>.trans
      (by simp)
  have hi : Integrable (fun z => ‖gradient f (out z)‖^2) P := by
    refine (integrable_const (p.G^2) (μ := P)).mono'
      (((hc'.measurable.comp hm).norm.pow_const 2).aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb _) _
  exact ⟨fun h => h.2.2, fun h => ⟨hm,hi,h⟩⟩


end Measurability

end LongTails.Proofs.SampleAsync

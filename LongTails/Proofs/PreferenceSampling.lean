import LongTails.Algorithms.FlatPreferenceSearch
import LongTails.Proofs.HeavyTailedSospDetection
import LongTails.Proofs.SurjectiveConfidenceExecution

open MeasureTheory OracleTemplate
open LongTails.Algorithms.FlatPreferenceSearch

namespace LongTails.Proofs.PreferenceSampling

open SurjectiveConfidenceExecution (sampledEval_shift sampledEval_congr)

variable {Q X Y V U Z Ω : Type} [MeasurableSpace Ω] {g : Q → Ω → Bool}

lemma shuffle {α β γ κ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace κ] (a : Measure α) (b : Measure β) (c : Measure γ) (e : Measure κ)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] [IsProbabilityMeasure e] :
    MeasurePreserving (fun s : (α × β) × (γ × κ) => ((s.1.1,s.2.1),(s.1.2,s.2.2)))
      ((a.prod b).prod (c.prod e)) ((a.prod c).prod (b.prod e)) := by
  have hab := measurePreserving_prodAssoc a b (c.prod e)
  have hbc := (measurePreserving_prodAssoc b c e).symm MeasurableEquiv.prodAssoc
  have hswap := (Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id e)
  have h := (measurePreserving_prodAssoc c b e).comp (hswap.comp hbc)
  have hfinal := (measurePreserving_prodAssoc a c (b.prod e)).symm MeasurableEquiv.prodAssoc
  exact hfinal.comp (((MeasurePreserving.id a).prod h).comp hab)

structure Represents {k : Block Q X Y} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (g : Q → Ω → Bool) {D : Type} [MeasurableSpace D] (μ : Measure D) (value : X → D → Y) where
  read : k.Seed × (ℕ → Ω) → D
  preserving : MeasurePreserving read ((k.law : Measure _).prod (Measure.infinitePi fun _ : ℕ => ν)) μ
  of_prefix : ∀ seed ξ ζ, (∀ j < k.calls, ξ j = ζ j) → read (seed,ξ) = read (seed,ζ)
  run : ∀ x s ξ, QueryPlan.sampledEval g ξ (k.plan x s) 0 = value x (read (s,ξ))

variable {ν : Measure Ω} [IsProbabilityMeasure ν]

noncomputable def drawRepresents {D : Type} [MeasurableSpace D] (P : ProbabilityMeasure D)
    (value : X → D → Y) :
    Represents (k := Block.draw P value) ν g (P : Measure D) value where
  read := Prod.fst
  preserving := measurePreserving_fst
  of_prefix := by intros; rfl
  run := by intros; rfl

noncomputable def askRepresents (query : X → Q) (value : X → Bool → Y) :
    Represents (k := Block.ask query value) ν g ν (fun x z => value x (g (query x) z)) where
  read s := s.2 0
  preserving := (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0).comp measurePreserving_snd
  of_prefix := by intro s ξ ζ h; exact h 0 (by change 0 < 1; decide)
  run := by intros; rfl

variable {D F : Type} [MeasurableSpace D] [MeasurableSpace F]
variable {μ : Measure D} {ρ : Measure F} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
variable {A : Block Q X Y} {B : Block Q U V} {a : X → D → Y} {b : U → F → V}

noncomputable def adaptRepresents (input : U → X) (ha : Represents (k := A) ν g μ a) (out : U → Y → Z) :
    Represents (k := A.adapt input out) ν g μ (fun x v => out x (a (input x) v)) where
  read := ha.read
  preserving := ha.preserving
  of_prefix := ha.of_prefix
  run := by
    intro x seed ξ
    exact (QueryPlan.sampledEval_map g ξ (out x) (A.plan (input x) seed) 0).trans (congrArg (out x) (ha.run (input x) seed ξ))

noncomputable def mapRepresents (ha : Represents (k := A) ν g μ a) (out : X → Y → Z) :
    Represents (k := A.map out) ν g μ (fun x v => out x (a x v)) :=
  adaptRepresents id ha out

noncomputable def combineRepresents (ha : Represents (k := A) ν g μ a)
    (hb : Represents (k := B) ν g ρ b) (input : X → Y → U) (out : X → Y → V → Z) :
    Represents (k := A.combine B input out) ν g (μ.prod ρ)
      (fun x z => let y := a x z.1; out x y (b (input x y) z.2)) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let read := fun s : (A.Seed × B.Seed) × (ℕ → Ω) =>
    (ha.read (s.1.1,s.2),hb.read (s.1.2,fun i => s.2 (A.calls+i)))
  have hr : Measurable read := by
    exact (ha.preserving.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (hb.preserving.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply (A.calls+i)).comp measurable_snd)))
  let splice := fun s : (ℕ → Ω) × (ℕ → Ω) => fun j => if j < A.calls then s.1 j else s.2 (j-A.calls)
  let pack := fun s : (A.Seed × (ℕ → Ω)) × (B.Seed × (ℕ → Ω)) =>
    ((s.1.1,s.2.1),splice (s.1.2,s.2.2))
  have hp : MeasurePreserving pack (((A.law : Measure _).prod P).prod ((B.law : Measure _).prod P))
      (((A.law : Measure _).prod (B.law : Measure _)).prod P) := by
    have hs : MeasurePreserving splice (P.prod P) P :=
      HeavyTailedSospDetection.splice_streams_preserving ν A.calls
    have ht := shuffle (A.law : Measure A.Seed) P (B.law : Measure B.Seed) P
    exact ((MeasurePreserving.id ((A.law : Measure A.Seed).prod (B.law : Measure B.Seed))).prod hs).comp ht
  have he : read ∘ pack = Prod.map ha.read hb.read := by
    funext s
    apply Prod.ext
    · exact ha.of_prefix _ _ _ (fun j hj => by simp [pack, splice, hj])
    · change hb.read (s.2.1, fun i => splice (s.1.2,s.2.2) (A.calls+i)) = hb.read s.2
      have eqtail : (fun i => splice (s.1.2, s.2.2) (A.calls+i)) = s.2.2 := by
        funext i
        simp [splice]
      rw [eqtail]
  refine ⟨read, ⟨hr, ?_⟩, ?_, ?_⟩
  · change (((A.law : Measure _).prod (B.law : Measure _)).prod P).map read = _
    rw [← hp.map_eq, Measure.map_map hr hp.measurable, he, (ha.preserving.prod hb.preserving).map_eq]
  · intro seed ξ ζ h
    apply Prod.ext
    · exact ha.of_prefix _ _ _ (fun j hj => h j (by change j < B.calls + A.calls; omega))
    · exact hb.of_prefix _ _ _ (fun j hj => h (A.calls+j) (by change _ < B.calls + A.calls; omega))
  · intro x s ξ
    change QueryPlan.sampledEval g ξ ((A.plan x s.1).bind _) 0 = _
    rw [QueryPlan.sampledEval_bind, QueryPlan.sampledEval_map, ha.run, Nat.zero_add]
    have hh := hb.run (input x (a x (ha.read (s.1,ξ)))) s.2 (fun j => ξ (A.calls+j))
    rw [sampledEval_shift, Nat.add_zero] at hh
    rw [hh]

noncomputable def reparam (ha : Represents (k := A) ν g μ a) {F : Type} [MeasurableSpace F]
    {ρ : Measure F} (T : D → F) (hT : MeasurePreserving T μ ρ) (v : X → F → Y)
    (hv : ∀ x d, a x d = v x (T d)) : Represents (k := A) ν g ρ v where
  read := T ∘ ha.read
  preserving := hT.comp ha.preserving
  of_prefix := fun s x y h => congrArg T (ha.of_prefix s x y h)
  run := fun x s ξ => (ha.run x s ξ).trans (hv x _)

noncomputable def copiesRepresents (ha : Represents (k := A) ν g μ a) (n : ℕ) :
    Represents (k := A.copies n) ν g (Measure.pi fun _ : Fin n => μ)
      (fun x z i => a x (z i)) := by
  induction n with
  | zero =>
    refine ⟨fun _ => Fin.elim0, ⟨measurable_const, ?_⟩, fun _ _ _ _ => rfl, ?_⟩
    · ext s hs
      by_cases h : Fin.elim0 ∈ s
      · have hu : s = Set.univ := Set.eq_univ_of_forall fun x => Subsingleton.elim Fin.elim0 x ▸ h
        simp [hu]
      · have he : s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x => Subsingleton.elim Fin.elim0 x ▸ h
        simp [he]
    · intro x s ξ
      funext i
      exact Fin.elim0 i
  | succ n ih =>
    let h := combineRepresents ha ih (fun x _ => x) (fun _ y ys => (Fin.cons y ys : Fin (n+1) → Y))
    have hc : MeasurePreserving (fun z : D × (Fin n → D) => Fin.cons z.1 z.2)
        (μ.prod (Measure.pi fun _ : Fin n => μ)) (Measure.pi fun _ : Fin (n+1) => μ) := by
      simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
        Fin.zero_succAbove] using (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    exact reparam h _ hc _ (by intro x z; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp)

structure Model (ν : Measure Ω) [IsProbabilityMeasure ν] (g : Q → Ω → Bool)
    [MeasurableSpace X] [MeasurableSpace Y] (A : Block Q X Y) where
  Draw : Type
  [space : MeasurableSpace Draw]
  law : ProbabilityMeasure Draw
  val : X → Draw → Y
  measurable : Measurable (Function.uncurry val)
  rep : Represents (k := A) ν g (law : Measure Draw) val

attribute [instance] Model.space

namespace Model

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSpace Z]

noncomputable def draw (P : ProbabilityMeasure D) (a : X → D → Y)
    (hm : Measurable (Function.uncurry a)) : Model ν g (Block.draw P a) :=
  ⟨D, P, a, hm, drawRepresents P a⟩

noncomputable def pure (a : X → Y) (hm : Measurable a) : Model ν g (Block.pure a) :=
  draw _ (fun x _ => a x) (hm.comp measurable_fst)

noncomputable def adapt (H : Model ν g A) (input : U → X) (hin : Measurable input)
    (out : U → Y → Z) (hout : Measurable (Function.uncurry out)) :
    Model ν g (A.adapt input out) :=
  ⟨H.Draw, H.law, fun x z => out x (H.val (input x) z),
    hout.comp (measurable_fst.prodMk (H.measurable.comp ((hin.comp measurable_fst).prodMk measurable_snd))),
    adaptRepresents input H.rep out⟩

noncomputable def combine (H : Model ν g A) (J : Model ν g B) (input : X → Y → U)
    (hin : Measurable (Function.uncurry input)) (out : X → Y → V → Z)
    (hout : Measurable (fun t : (X × Y) × V => out t.1.1 t.1.2 t.2)) :
    Model ν g (A.combine B input out) := by
  let y := fun t : X × (H.Draw × J.Draw) => H.val t.1 t.2.1
  have hy : Measurable y := H.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hi := hin.comp (measurable_fst.prodMk hy)
  have hv := J.measurable.comp (hi.prodMk (measurable_snd.comp measurable_snd))
  exact ⟨H.Draw × J.Draw, ⟨(H.law : Measure H.Draw).prod (J.law : Measure J.Draw),inferInstance⟩,
    fun x z => let t := H.val x z.1; out x t (J.val (input x t) z.2),
    hout.comp ((measurable_fst.prodMk hy).prodMk hv),combineRepresents H.rep J.rep input out⟩

noncomputable def copies (H : Model ν g A) (n : ℕ) : Model ν g (A.copies n) :=
  ⟨Fin n → H.Draw, ⟨Measure.pi (fun _ : Fin n => (H.law : Measure H.Draw)),inferInstance⟩,
    fun x z i => H.val x (z i), Measurable.of_eval (fun i =>
      H.measurable.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))),
    copiesRepresents H.rep n⟩

noncomputable def iterate {step : ℕ → Block Q X X} (H : ∀ i, Model ν g (step i)) :
    (n : ℕ) → Model ν g (Block.iterate step n)
  | 0 => pure id measurable_id
  | n+1 => combine (iterate H n) (H n) (fun _ x => x) measurable_snd (fun _ _ y => y) measurable_snd

lemma actual_measurable (H : Model ν g A) (x : X) :
    Measurable (fun s : A.Seed × (ℕ → Ω) => QueryPlan.sampledEval g s.2 (A.plan x s.1) 0) := by
  have he (s : A.Seed × (ℕ → Ω)) : QueryPlan.sampledEval g s.2 (A.plan x s.1) 0 = H.val x (H.rep.read s) :=
    H.rep.run x s.1 s.2
  simp_rw [he]
  exact H.measurable.comp (measurable_const.prodMk H.rep.preserving.measurable)

lemma actual_probability (H : Model ν g A) (x : X) (S : Set Y) (hS : MeasurableSet S) :
    ((A.law : Measure _).prod (Measure.infinitePi fun _ : ℕ => ν)).real
      {s | QueryPlan.sampledEval g s.2 (A.plan x s.1) 0 ∈ S} =
      (H.law : Measure H.Draw).real {z | H.val x z ∈ S} := by
  have he : {s : A.Seed × (ℕ → Ω) | QueryPlan.sampledEval g s.2 (A.plan x s.1) 0 ∈ S} =
      H.rep.read ⁻¹' {z | H.val x z ∈ S} := by
    ext s
    change QueryPlan.sampledEval g s.2 (A.plan x s.1) 0 ∈ S ↔ H.val x (H.rep.read s) ∈ S
    rw [H.rep.run]
  rw [he]
  exact H.rep.preserving.measureReal_preimage
    (hS.preimage (H.measurable.comp ((measurable_const (a := x)).prodMk measurable_id))).nullMeasurableSet

end Model

lemma two_stage_bad {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (P : Measure E) (J : Measure F)
    [IsProbabilityMeasure P] [IsProbabilityMeasure J] {A : Set E} (hA : MeasurableSet A)
    {S : Set (E × F)} (hS : MeasurableSet S) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x ∉ A, J.real (Prod.mk x ⁻¹' S) ≤ δ) :
    (P.prod J).real S ≤ P.real A + δ := by
  let E₁ : Set (E × F) := Prod.fst ⁻¹' A
  have hm₁ : MeasurableSet E₁ := hA.preimage measurable_fst
  have h₂ := HeavyTailedSospDetection.product_event_upper P J (hS.diff hm₁) (ν := δ) (by
    intro x
    by_cases hx : x ∈ A
    · have he : Prod.mk x ⁻¹' (S \ E₁) = ∅ := by ext y; simp [E₁,hx]
      simpa [he] using hδ
    · exact (measureReal_mono (Set.preimage_mono Set.sdiff_subset)).trans (h x hx))
  have h₁ : (P.prod J).real E₁ = P.real A := measurePreserving_fst.measureReal_preimage hA.nullMeasurableSet
  have hs : S ⊆ E₁ ∪ (S \ E₁) := by intro z hz; by_cases h' : z ∈ E₁ <;> simp [h',hz]
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add h₁.le h₂))

set_option maxHeartbeats 1500000 in
lemma iterate_safe [MeasurableSpace X] {step : ℕ → Block Q X X}
    (H : ∀ i, Model ν g (step i)) (S : ℕ → Set X) (hs : ∀ i, MeasurableSet (S i))
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (n : ℕ) (x : X) (hx : x ∈ S 0)
    (hstep : ∀ i < n, ∀ y ∈ S i,
      ((H i).law : Measure (H i).Draw).real {z | (H i).val y z ∉ S (i+1)} ≤ δ i) :
    let M := Model.iterate H n
    (M.law : Measure M.Draw).real {z | M.val x z ∉ S n} ≤ ∑ i ∈ Finset.range n, δ i := by
  induction n with
  | zero =>
    intro M
    have he : {z : M.Draw | M.val x z ∉ S 0} = ∅ := Set.eq_empty_iff_forall_notMem.2 (fun _ => not_not.mpr hx)
    rw [he]; simp
  | succ n ih =>
    intro Mnext
    let M := Model.iterate H n
    let A : Set M.Draw := {z | M.val x z ∉ S n}
    let B : Set (M.Draw × (H n).Draw) := {z | (H n).val (M.val x z.1) z.2 ∉ S (n+1)}
    have hA : MeasurableSet A := (hs n).compl.preimage (M.measurable.of_uncurry_left (x := x))
    have hB : MeasurableSet B := (hs (n+1)).compl.preimage ((H n).measurable.comp
      (((M.measurable.of_uncurry_left (x := x)).comp measurable_fst).prodMk measurable_snd))
    have hp := two_stage_bad (M.law : Measure M.Draw) ((H n).law : Measure (H n).Draw)
      hA hB (hδ n) (fun z hz => hstep n (by omega) (M.val x z) (of_not_not hz))
    change ((M.law : Measure M.Draw).prod ((H n).law : Measure (H n).Draw)).real B ≤ _
    rw [Finset.sum_range_succ]
    exact hp.trans (add_le_add (ih (fun i hi => hstep i (by omega))) (le_refl (δ n)))

end LongTails.Proofs.PreferenceSampling

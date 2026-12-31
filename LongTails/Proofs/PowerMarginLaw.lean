import LongTails.Proofs.PowerMarginTrials
import LongTails.Proofs.DuelingTestingExecution
import LongTails.Proofs.PreferenceSampling

section

open MeasureTheory OracleTemplate LongTails.Algorithms.PowerMarginSearch
open scoped unitInterval

namespace LongTails.Proofs.PowerMarginRun

open Trial PowerMarginTrials DuelingBinaryTesting HeavyTailedProductProcess
variable {Q X Ω : Type} [MeasurableSpace Q]
variable (g : Q → Ω → Bool)

noncomputable def play : Trial Q X → (ℕ → I) → (ℕ → Ω) → X
  | done x, _, _ => x
  | coin t k, s, z => play (k (decide (s 0 ≤ t))) (tail s) z
  | ask q _ k, s, z => play (k (g (q (s 0)) (z 0))) (tail s) (fun i => z (i+1))

noncomputable def step (q₀ : Q) (z : ℕ → Ω) (v : (Trial Q X × (ℕ → I)) × ℕ) :=
  (next v.1 (g (match v.1.1 with
    | ask q _ _ => q (v.1.2 0)
    | _ => q₀) (z v.2)),v.2+1)

lemma steps (q₀ : Q) (x₀ : X) (u : Trial Q X) (s : ℕ → I) (z : ℕ → Ω) (n j : ℕ)
    (h : u.depth ≤ n) :
    output x₀ (((step g q₀ z)^[n]) (u.start s,j)).1 =
      play g u s (fun i => z (i+j)) := by
  induction u generalizing s j n with
  | done x =>
    suffices he : ∀ n j : ℕ, output x₀ (((step g q₀ z)^[n]) (start (done x) s,j)).1 = x from he n j
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply]
      exact ih (i+1)
  | coin t k ih =>
    rw [play,start]
    exact ih _ _ _ _ ((show (k _).depth ≤ (coin t k).depth by
      rw [depth]; cases (decide (s 0 ≤ t)) <;> simp).trans h)
  | ask q hq k ih =>
    cases n with
    | zero => simp [depth] at h
    | succ n =>
      have h₁ : ∀ b, (k b).depth ≤ n := by
        intro b
        simp [depth] at h
        cases b
        exacts [h.2,h.1]
      rw [Function.iterate_succ_apply,play]
      simpa [step,start,next,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (g (q (s 0)) (z j)) (tail s) n (j+1) (h₁ _)

variable [MeasurableSpace Ω]

lemma execute_eq (P : ProbabilityMeasure (ℕ → Ω)) (q₀ : Q) (x₀ : X) (u : Trial Q X)
    (s : ℕ → I) (z : ℕ → Ω) (n : ℕ) (h : u.depth ≤ n) :
    execute ({Seed := fun _ => Ω, law := P, answer := fun _ (_,q) ω => g q ω} : Oracle Q Bool)
      (u.algorithm q₀ x₀) (fun _ => n) s z = play g u s z := by
  refine (execute_indexed_of_answer
    ({Seed := fun _ => Ω, law := P, answer := fun _ (_,q) ω => g q ω} : Oracle Q Bool)
    (u.algorithm q₀ x₀) n s z (fun k q => g q.2 (z k)) (by intros; rfl)).trans ?_
  exact steps g q₀ x₀ u s z n 0 h

variable (hg : Measurable (Function.uncurry g))
include hg in
lemma measurable_play [MeasurableSpace X] (u : Trial Q X) :
    Measurable (fun w : (ℕ → I) × (ℕ → Ω) => play g u w.1 w.2) := by
  have hs : Measurable tail := Measurable.of_eval fun i => measurable_pi_apply _
  induction u with
  | done x => exact measurable_const
  | coin t k ih =>
    let D := fun w : (ℕ → I) × (ℕ → Ω) => (tail w.1, w.2)
    have hD : Measurable D := (hs.comp measurable_fst).prodMk measurable_snd
    convert ((ih true).comp hD).ite
      (measurableSet_le ((measurable_pi_apply 0).comp measurable_fst) (measurable_const (a := t)))
      ((ih false).comp hD) using 1
    funext w
    by_cases h : w.1 0 ≤ t <;> simp [play,D,h]
    all_goals infer_instance
  | ask q hq k ih =>
    let D := fun w : (ℕ → I) × (ℕ → Ω) => (tail w.1, fun i => w.2 (i+1))
    have hD : Measurable D := (hs.comp measurable_fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_snd)
    have hb : Measurable (fun w : (ℕ → I) × (ℕ → Ω) => g (q (w.1 0)) (w.2 0)) :=
      hg.comp (show Measurable (fun w : (ℕ → I) × (ℕ → Ω) => (q (w.1 0), w.2 0)) by fun_prop)
    convert ((ih true).comp hD).ite (hb (measurableSet_singleton true))
      ((ih false).comp hD) using 1
    funext w
    cases h : g (q (w.1 0)) (w.2 0) <;> simp [play,D,h]
    all_goals infer_instance

end LongTails.Proofs.PowerMarginRun

end

section

open MeasureTheory OracleTemplate LongTails.Algorithms.PowerMarginSearch
open scoped unitInterval

namespace LongTails.Proofs.PowerMarginLaw

open Trial PowerMarginTrials PowerMarginRun DuelingBinaryTesting HeavyTailedProductProcess
open DuelingTestingExecution
open LongTails.Setups.StronglyConvexDueling (score)
variable {Q X Ω S A B : Type} [MeasurableSpace Q] [MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]

lemma split_integral {μ : Measure S} {ν : Measure A} {P : Measure B}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    {split : S → A × B} (hs : MeasurePreserving split μ (ν.prod P))
    (b : A → Bool) (hb : Measurable b)
    {t : I} (ht : ∀ x y : ℝ, (∫ a, if b a then x else y ∂ν) = mix t x y)
    (F : Bool → B → ℝ) (hm : ∀ i, Measurable (F i))
    {C : ℝ} (hc : ∀ i z, |F i z| ≤ C) :
    (∫ s, F (b (split s).1) (split s).2 ∂μ) =
      mix t (∫ z, F true z ∂P) (∫ z, F false z ∂P) := by
  let f := fun z : A × B => F (b z.1) z.2
  have hf : Measurable f := by
    convert ((hm true).comp measurable_snd).ite
      ((hb.comp measurable_fst) (measurableSet_singleton true))
      ((hm false).comp measurable_snd) using 1
    funext z
    cases h : b z.1 <;> simp [f,h]
    all_goals infer_instance
  have hi : Integrable f (ν.prod P) := Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hc _ _)
  have he := integral_map (μ := μ) hs.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hs.map_eq] at he
  change (∫ s, f (split s) ∂μ) = _
  rw [← he, integral_prod _ hi, ← ht]
  apply integral_congr_ae
  filter_upwards [] with a
  cases h : b a <;> simp [f,h]

variable (g : Q → Ω → Bool) (ν : Measure Ω) [IsProbabilityMeasure ν]

noncomputable def flip (q : I → Q) (z : I × Ω) := g (q z.1) z.2

lemma flip_measurable (hg : Measurable (Function.uncurry g)) {q : I → Q} (hq : Measurable q) :
    Measurable (flip g q) :=
  hg.comp (show Measurable (fun z : I × Ω => (q z.1,z.2)) by fun_prop)

noncomputable def kernel (_hg : Measurable (Function.uncurry g)) : Kernel Q :=
  fun q => ⟨((volume : Measure I).prod ν).real {z | flip g q z},measureReal_nonneg,
    measureReal_le_one⟩

lemma branch (hg : Measurable (Function.uncurry g)) {q : I → Q} (hq : Measurable q) (x y : ℝ) :
    (∫ z, if flip g q z then x else y ∂(volume.prod ν)) = mix (kernel g ν hg q) x y := by
  let U := {z | flip g q z}
  let μ := (volume : Measure I).prod ν
  have hm : MeasurableSet U := flip_measurable g hg hq (measurableSet_singleton true)
  change (∫ z, U.piecewise (fun _ => x) (fun _ => y) z ∂μ) = _
  rw [integral_piecewise hm (integrableOn_const (by simp)) (integrableOn_const (by simp)),
    setIntegral_const,setIntegral_const,probReal_compl_eq_one_sub hm]
  rfl

lemma score_kernel (hg : Measurable (Function.uncurry g)) {q : I → Q} (hq : Measurable q) :
    2 * (kernel g ν hg q : ℝ) - 1 = ∫ s : I, ∫ z, score (g (q s) z) ∂ν := by
  have hi : Integrable (fun z => score (flip g q z)) (volume.prod ν) := by
    apply Integrable.of_bound (Measurable.aestronglyMeasurable
      ((measurable_of_finite score).comp (flip_measurable g hg hq))) 1
    filter_upwards [] with z
    cases h : flip g q z <;> simp [score,h]
  have he := branch g ν hg hq 1 (-1)
  change (∫ z, score (flip g q z) ∂(volume.prod ν)) = _ at he
  rw [integral_prod _ hi] at he
  unfold mix at he
  unfold flip at he
  linarith only [he]

noncomputable abbrev streams :=
  (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))).prod
    (Measure.infinitePi (fun _ : ℕ => ν))

lemma play_integral [MeasurableSpace X] (hg : Measurable (Function.uncurry g)) (u : Trial Q X)
    (F : X → ℝ) (hm : Measurable F) {C : ℝ} (hc : ∀ x, |F x| ≤ C) :
    (∫ z, F (play g u z.1 z.2) ∂streams ν) = bill (kernel g ν hg) 0 F u := by
  let D := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
  let E := Measure.infinitePi (fun _ : ℕ => ν)
  have hh := head_tail_preserving (volume : Measure I)
  induction u with
  | done x => simp [play,bill,streams]
  | coin t k ih =>
    have hs : MeasurePreserving (fun z : (ℕ → I) × (ℕ → Ω) => (z.1 0,tail z.1,z.2))
        (streams ν) ((volume : Measure I).prod (streams ν)) :=
      (measurePreserving_prodAssoc _ D E).comp (hh.prod (MeasurePreserving.id E))
    rw [bill,← ih true,← ih false]
    exact split_integral hs (bit t) (by
      apply measurable_to_bool
      simp only [Set.preimage,Set.mem_singleton_iff,bit,decide_eq_true_eq]
      exact measurableSet_Iic)
      (integral_bit t) (fun i z => F (play g (k i) z.1 z.2))
      (fun i => hm.comp (measurable_play g hg _)) (fun _ _ => hc _)
  | ask q hq k ih =>
    have hs : MeasurePreserving
        (fun z : (ℕ → I) × (ℕ → Ω) => ((z.1 0,z.2 0),tail z.1,fun i => z.2 (i+1)))
        (streams ν) (((volume : Measure I).prod ν).prod (streams ν)) :=
      (PreferenceSampling.shuffle _ D ν E).comp (hh.prod (head_tail_preserving ν))
    rw [bill,zero_add,← ih true,← ih false]
    exact split_integral hs (flip g q) (flip_measurable g hg hq) (branch g ν hg hq)
      (fun i z => F (play g (k i) z.1 z.2))
      (fun i => hm.comp (measurable_play g hg _)) (fun _ _ => hc _)

end LongTails.Proofs.PowerMarginLaw

end

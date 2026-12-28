import LongTails.Proofs.StrongGrowthProcess
import LongTails.Proofs.StrongGrowthSections

open MeasureTheory OracleTemplate

noncomputable section

namespace LongTails.Proofs.StrongGrowthStream

open LongTails.Algorithms.StrongGrowthConfidence StrongGrowthExecution StrongGrowthProcess
open HighProbabilityExecution HighProbabilityUpperAssembly StrongGrowthSections

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Type}

def pre (s : Schedule) (h : 0 < s.train * s.rounds) (a : Fin (s.train * s.rounds) → Ω) :
    Train s Ω := fun t i => a ⟨(t * s.train + i.val) % _, Nat.mod_lt _ h⟩

lemma past (s : Schedule) (g : E → Ω → E) (x : E) (h : 0 < s.train * s.rounds)
    (a : ℕ → Ω) (τ : s.Seed) :
    pool s g x (pre s h (fun i => a i)) τ = pool s g x (blocks s.train a) τ := by
  have hz (t : ℕ) (ht : t < s.rounds) :
      pre s h (fun i => a i) t = blocks s.train a t := by
    funext i
    have hlt : t * s.train + i.val < s.train * s.rounds := by
      have := Nat.mul_le_mul_left s.train (show t + 1 ≤ s.rounds from ht)
      nlinarith [i.isLt]
    simp only [pre, blocks, Nat.mod_eq_of_lt hlt]
  have hx (i : Fin s.rounds) :
      point s g x (pre s h (fun j => a j)) i = point s g x (blocks s.train a) i :=
    traj_congr _ _ fun t ht => hz t (lt_trans ht i.isLt)
  have hf : flags s g x (pre s h (fun i => a i)) = flags s g x (blocks s.train a) := by
    funext i
    simp only [flags, value, hx i, hz i i.isLt]
    congr 1
  unfold pool
  rw [hf, show (fun i : Fin s.rounds => point s g x (pre s h (fun j => a j)) i) =
    fun i : Fin s.rounds => point s g x (blocks s.train a) i from funext hx]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [MeasurableSpace Ω]

def miss (s : Schedule) (G : E → E) : Set (Fin s.width → E) :=
  {y | ¬ ∃ i, ‖G (y i)‖ ≤ s.ε / 2}

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] [CompleteSpace E] in
lemma miss_meas (s : Schedule) {G : E → E} (hG : Measurable G) : MeasurableSet (miss s G) := by
  unfold miss
  apply MeasurableSet.compl (s := {y : Fin s.width → E | ∃ i, ‖G (y i)‖ ≤ s.ε / 2})
  rw [Set.ofPred_exists]
  exact (MeasurableSet.iUnion fun i =>
    measurableSet_le (hG.comp (measurable_pi_apply i)).norm measurable_const)

lemma split (s : Schedule) (h : 0 < s.train * s.rounds)
    {g : E → Ω → E} (hg : Measurable (Function.uncurry g)) (x : E)
    {G : E → E} (hG : Measurable G)
    {p : Measure Ω} [IsProbabilityMeasure p] {P : Measure (ℕ → Ω)} [IsProbabilityMeasure P]
    (hiid : LongTails.Setups.StochasticGeneralizedSmoothAndConvex.IID
      (fun k (ξ : ℕ → Ω) => ξ k) p P) {a b : ℝ} (hb : 0 ≤ b)
    (ha : ((Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin s.train => p).prod
      (s.law : Measure s.Seed)).real {w | pool s g x w.1 w.2 ∈ miss s G} ≤ a)
    (hc : ∀ y ∉ miss s G, (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin s.test => p).real
      {v | ¬ ‖G (exam s g y v)‖ ≤ s.ε} ≤ b) :
    let R := fun w : s.Seed × (ℕ → Ω) => exam s g (pool s g x (blocks s.train w.2) w.1) (tail s w.2)
    Measurable R ∧ ((s.law : Measure s.Seed).prod P).real {w | ¬ ‖G (R w)‖ ≤ s.ε} ≤ a + b := by
  intro R
  let N := s.train * s.rounds
  let ν := (s.law : Measure s.Seed)
  let μ := Measure.pi fun _ : Fin N => p
  let ρ := Measure.infinitePi fun _ : ℕ => p
  let F := fun u : s.Seed × (Fin N → Ω) => pool s g x (pre s h u.2) u.1
  have hm : Measurable (@pre Ω s h) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  have hF : Measurable F := (pool_meas s hg x).comp (measurable_fst.prodMk (hm.comp measurable_snd))
  let Ψ := fun u : s.Seed × (ℕ → Ω) => ((u.1, fun i : Fin N => u.2 i), fun i => u.2 (N + i))
  have hΨ : MeasurePreserving Ψ (ν.prod P) ((ν.prod μ).prod ρ) :=
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc ν μ ρ)).comp
      ((MeasurePreserving.id ν).prod (hiid.prefix_tail_law N))
  have h₁ : (ν.prod μ).real (F ⁻¹' miss s G) ≤ a := by
    have hh := (measurePreserving_fst (μ := ν.prod μ) (ν := ρ)).comp hΨ
    have hd := Measure.measurePreserving_swap.comp ((MeasurePreserving.id ν).prod
      (FiniteVariance.infinite_block_law p P hiid.independent hiid.marginal s.train))
    have hA : MeasurableSet {w : Train s Ω × s.Seed | pool s g x w.1 w.2 ∈ miss s G} :=
      (miss_meas s hG).preimage ((pool_meas s hg x).comp measurable_swap)
    rw [measureReal_def, ← hh.measure_preimage ((miss_meas s hG).preimage hF).nullMeasurableSet]
    rw [measureReal_def, ← hd.measure_preimage hA.nullMeasurableSet] at ha
    have he : Prod.fst ∘ Ψ ⁻¹' (F ⁻¹' miss s G) =
        {u | pool s g x (blocks s.train u.2) u.1 ∈ miss s G} := by
      ext u
      exact (congrArg (fun y => y ∈ miss s G) (past s g x h u.2 u.1)).to_iff
    rw [he]
    exact ha
  have hi := StochasticGeneralized.infinitePi_iid p
  have ht := FiniteVariance.infinite_block_law p ρ hi.independent hi.marginal s.test
  let Y := fun u : (s.Seed × (Fin N → Ω)) × (ℕ → Ω) =>
    exam s g (F u.1) (blocks s.test u.2)
  have hY : Measurable Y :=
    (exam_meas s hg).comp ((hF.comp measurable_fst).prodMk (ht.measurable.comp measurable_snd))
  have he : R = Y ∘ Ψ := by
    funext u
    exact congrArg (fun y => exam s g y (tail s u.2)) (past s g x h u.2 u.1).symm
  rw [he]
  refine ⟨hY.comp hΨ.measurable, ?_⟩
  have hD : MeasurableSet {u | ¬ ‖G (Y u)‖ ≤ s.ε} :=
    (measurableSet_le (hG.comp hY).norm measurable_const).compl
  change (ν.prod P).real (Ψ ⁻¹' {u | ¬ ‖G (Y u)‖ ≤ s.ε}) ≤ _
  rw [measureReal_def, hΨ.measure_preimage hD.nullMeasurableSet, ← measureReal_def]
  apply combine hD h₁ hb
  intro u hu
  have hB : MeasurableSet {v | ¬ ‖G (exam s g (F u) v)‖ ≤ s.ε} :=
    (measurableSet_le (hG.comp ((exam_meas s hg).comp (measurable_const.prodMk measurable_id))).norm
      measurable_const).compl
  have hh := hc (F u) hu
  rw [measureReal_def, ← ht.measure_preimage hB.nullMeasurableSet] at hh
  exact hh

end LongTails.Proofs.StrongGrowthStream

import LongTails.Proofs.PreferenceSampling
import LongTails.Proofs.PreferenceLinkSecants
import LongTails.Proofs.DuelingReferenceSampling
import LongTails.Proofs.LocalPopulationSmoothing
import LongTails.Proofs.FiniteVarianceBatch

open MeasureTheory OracleTemplate Metric
open scoped RealInnerProductSpace
open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Setups.StronglyConvexDueling (Point Ball score)
open LongTails.Algorithms.DuelingReferenceDescent (Direction)
open LongTails.Proofs.PreferenceSampling LongTails.Proofs.PreferenceLinkSecants

namespace LongTails.Proofs.PreferenceProbeSampling

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
section

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω]
local notation "S" => Direction d
local notation "Q" => (ZerothOrder.sphereLaw (Point d) : Measure S)
local notation "B" => (PMF.toMeasure (PMF.uniformOfFintype Bool))

omit [NeZero d] in
lemma measurable_reference : Measurable (fun z : References d × (Bool × Indices) =>
    reference z.1 z.2.1 z.2.2) := by
  have hi : Measurable (fun z : Indices × ℕ => (z.1 z.2).val) :=
    measurable_from_prod_countable_left fun i => (measurable_of_finite (fun j : Fin (i+1) => j.val)).comp (measurable_pi_apply i)
  have he : Measurable (fun z : (ℕ → Ball d) × ℕ => z.1 z.2) :=
    measurable_from_prod_countable_left measurable_pi_apply
  apply Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const) measurable_const
  exact he.comp ((measurable_snd.comp measurable_fst).prodMk
    (hi.comp ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))))

omit [NeZero d] in
lemma measurable_probeQuery : Measurable (Function.uncurry (probeQuery (d := d))) := by
  apply Measurable.prodMk
  · apply DuelingReferenceSampling.measurable_retract.comp
    change Measurable (fun z : Probe d × ProbeDraw d => z.1.1 + z.1.2.1 • (z.2.1 : Point d))
    fun_prop
  · exact measurable_reference.comp (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))

noncomputable def sample (g : Pair d → Ω → Bool) (x : Probe d) (z : ProbeDraw d × Ω) : Point d :=
  probeVector x z.1 (g (probeQuery x z.1) z.2)

omit [NeZero d] in
lemma measurable_sample {g : Pair d → Ω → Bool} (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry (sample g)) := by
  have hq := measurable_probeQuery (d := d)
  have hb := (measurable_of_finite score).comp (hg.comp ((hq.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)))
  unfold Function.uncurry sample probeVector
  exact (Measurable.smul
    ( (measurable_const.div ((measurable_fst.comp measurable_snd).comp measurable_fst)).mul hb)
    (measurable_subtype_coe.comp ((measurable_fst.comp measurable_fst).comp measurable_snd)))

noncomputable def model (ν : Measure Ω) [IsProbabilityMeasure ν] {g : Pair d → Ω → Bool}
    (hg : Measurable (Function.uncurry g)) : Model ν g (directionSample (d := d)) where
  Draw := ProbeDraw d × Ω
  law := ⟨(drawLaw d : Measure (ProbeDraw d)).prod ν, inferInstance⟩
  val := sample g
  measurable := measurable_sample hg
  rep := combineRepresents (drawRepresents (drawLaw d) (fun (_ : Probe d) v => v))
    (askRepresents (ν := ν) (g := g) id (fun _ b => b)) probeQuery probeVector

omit [NeZero d] [MeasurableSpace Ω] in
lemma norm_sample (g : Pair d → Ω → Bool) (x : Probe d) (z : ProbeDraw d × Ω) :
    ‖sample g x z‖ = |(d:ℝ)/x.2.1| := by
  have h := mem_sphere_zero_iff_norm.mp z.1.1.property
  unfold sample probeVector
  rw [norm_smul,Real.norm_eq_abs,abs_mul,h,mul_one]
  cases g (probeQuery x z.1) z.2 <;> simp [score]

omit [NeZero d] in
lemma reference_integral (v : Ball d → ℝ) (a : References d) :
    (∫ z : Bool × Indices, v (reference a z.1 z.2) ∂(B).prod (indexLaw : Measure Indices)) =
      (v (center d) + (∑ i : Fin (a.1+1), v (a.2 i.val))/(a.1+1 : ℝ))/2 := by
  let f := fun i : Fin (a.1+1) => v (a.2 i.val)
  have hi := measurePreserving_eval_infinitePi (fun n : ℕ => (PMF.uniformOfFintype (Fin (n+1))).toMeasure) a.1
  have hmeas : Measurable (fun z : Bool × Indices => v (reference a z.1 z.2)) := by
    apply measurable_from_prod_countable_right
    intro b; cases b with
    | false => exact (measurable_of_finite f).comp (measurable_pi_apply a.1)
    | true => exact measurable_const (a := v (center d))
  have hfin : Integrable f (PMF.uniformOfFintype (Fin (a.1+1))).toMeasure := Integrable.of_finite
  have hcomp : Integrable (fun z : Indices => f (z a.1)) (indexLaw : Measure Indices) :=
    hi.integrable_comp_of_integrable hfin
  have hint : (∫ z : Indices, f (z a.1) ∂(indexLaw : Measure Indices)) =
      (∫ i, f i ∂(PMF.uniformOfFintype (Fin (a.1+1))).toMeasure) := by
    change (∫ z : Indices, f (z a.1) ∂(Measure.infinitePi (fun n : ℕ => (PMF.uniformOfFintype (Fin (n+1))).toMeasure))) = _
    rw [← integral_map hi.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable,hi.map_eq]
  have hi' := ZerothOrder.finite_prod_integrable hmeas.aestronglyMeasurable (μ := B)
    (ν := (indexLaw : Measure Indices)) (fun b => by cases b; exact hcomp; exact integrable_const (μ := (indexLaw : Measure Indices)) (v (center d)))
  rw [integral_prod _ hi', ZerothOrder.uniform_integral_explicit, Fintype.sum_bool]
  simp only [reference,ite_true,Bool.false_eq_true,ite_false,integral_const,Measure.real,measure_univ,
    ENNReal.toReal_one,one_mul,Fintype.card_bool,Nat.cast_ofNat,smul_eq_mul]
  change (2:ℝ)⁻¹ * (v (center d) + ∫ z : Indices, f (z a.1) ∂(indexLaw : Measure Indices)) = _
  rw [hint,ZerothOrder.uniform_integral_explicit]
  simp [f,div_eq_mul_inv,mul_comm]

lemma sample_mean (ν : Measure Ω) [IsProbabilityMeasure ν] {g : Pair d → Ω → Bool}
    (hg : Measurable (Function.uncurry g)) (f : Point d → ℝ) (ψ : ℝ → ℝ)
    (hmean : ∀ x, (∫ z, score (g x z) ∂ν) = ψ (f x.1.val-f x.2.val))
    (x : Probe d) :
    (∫ z, sample g x z ∂(drawLaw d : Measure (ProbeDraw d)).prod ν) =
      ∫ u : S, ((d / x.2.1) * population ψ (f (center d).val)
        (fun i : Fin (x.2.2.1+1) => f (x.2.2.2 i.val).val)
        (f (LongTails.Algorithms.DuelingReferenceDescent.retract (x.1+x.2.1 • (u : Point d))).val)) •
          (u : Point d) ∂Q := by
  let v := fun (u : S) (a : Ball d) =>
    ψ (f (LongTails.Algorithms.DuelingReferenceDescent.retract (x.1+x.2.1 • (u : Point d))).val-f a.val)
  let W := fun z : ProbeDraw d => ((d:ℝ)/x.2.1*v z.1 (reference x.2.2 z.2.1 z.2.2)) • (z.1 : Point d)
  have hinner (z : ProbeDraw d) : (∫ t, sample g x (z,t) ∂ν) = W z := by
    unfold sample probeVector W v
    dsimp only
    rw [integral_smul_const,integral_const_mul,hmean]
    rfl
  have hi : Integrable (fun z => sample g x z) ((drawLaw d : Measure (ProbeDraw d)).prod ν) :=
    Integrable.of_bound ((measurable_sample hg).of_uncurry_left (x := x)).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun z => (norm_sample g x z).le)
  rw [integral_prod _ hi]
  simp_rw [hinner]
  have hW : Integrable W (drawLaw d : Measure (ProbeDraw d)) := by
    simpa only [hinner] using hi.integral_prod_left
  change (∫ z : S × Bool × Indices, W z ∂(Q).prod ((B).prod (indexLaw : Measure Indices))) = _
  rw [integral_prod _ hW]
  apply integral_congr_ae
  filter_upwards [] with u
  change (∫ t : Bool × Indices, ((d:ℝ)/x.2.1*v u (reference x.2.2 t.1 t.2)) • (u:Point d)
    ∂(B).prod (indexLaw : Measure Indices)) = _
  rw [integral_smul_const,integral_const_mul, reference_integral]
  congr 2
  unfold population mixed
  simp only [← Finset.sum_div, Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one,nsmul_eq_mul]
  dsimp only [v]
  field_simp

lemma projection_second_moment (ν : Measure Ω) [IsProbabilityMeasure ν] (g : Pair d → Ω → Bool)
    (x : Probe d) (w : Point d) :
    (∫ z, ⟪w,sample g x z⟫^2 ∂(drawLaw d : Measure (ProbeDraw d)).prod ν) =
      ((d:ℝ)/x.2.1)^2 * (‖w‖^2 / d) := by
  let F := fun u : S => ((d:ℝ)/x.2.1)^2 * ⟪w,(u:Point d)⟫^2
  have hh (z : ProbeDraw d × Ω) : ⟪w,sample g x z⟫^2 = F z.1.1 := by
    unfold sample probeVector F
    rw [real_inner_smul_right]
    cases g (probeQuery x z.1) z.2 <;> simp [score,mul_pow]
  simp_rw [hh]
  have hF : Measurable F := by dsimp [F]; fun_prop
  let M := (B).prod (indexLaw : Measure Indices)
  have hp : MeasurePreserving (fun z : ProbeDraw d × Ω => z.1.1) ((drawLaw d : Measure _).prod ν) Q :=
    by
      change MeasurePreserving (fun z : ProbeDraw d × Ω => z.1.1) (((Q).prod M).prod ν) Q
      exact (measurePreserving_fst (μ := Q) (ν := M)).comp
        (measurePreserving_fst (μ := (Q).prod M) (ν := ν))
  rw [← integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable, hp.map_eq]
  exact (integral_const_mul _ _).trans (congrArg _ (ZerothOrder.sphere_projection_second_moment w))

end

end LongTails.Proofs.PreferenceProbeSampling

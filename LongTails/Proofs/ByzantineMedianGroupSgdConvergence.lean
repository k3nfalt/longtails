import LongTails.Proofs.ByzantineMedianGroupSgdExecution
import LongTails.Proofs.ByzantineMedianGroupSgdCore
import LongTails.Proofs.SgdConvex
import LongTails.Proofs.ProxLinearDualSensitivity
import LongTails.Proofs.AdaptiveEntropicMeasurable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace BigOperators OracleTemplate.AdaptiveList

namespace LongTails.Proofs.ByzantineMedianGroupSgdConvergence

open DistributedTemplate
open LongTails.Setups.ByzantineDistributedConvex
open LongTails.Algorithms.ByzantineMedianGroupSgd

variable {p : Params}

lemma groups_pos (p : Params) : 0 < groups p := by
  dsimp [groups]
  omega

lemma groupSize_pos (hp : 3 * p.f < (p.n : ℕ)) : 0 < groupSize p := by
  have hg : groups p ≤ p.n := by
    dsimp [groups]
    omega
  exact Nat.div_pos hg (by dsimp [groups]; omega)

lemma groupWorker_injective (q : Fin (groups p)) :
    Function.Injective (groupWorker p q) := by
  intro r1 r2 h
  have hval : q.val * groupSize p + r1.val = q.val * groupSize p + r2.val := by
    simpa only [groupWorker] using congrArg Fin.val h
  omega

lemma groupWorker_group_eq (hp : 3 * p.f < (p.n : ℕ))
    {q1 q2 : Fin (groups p)} {r1 r2 : Fin (groupSize p)}
    (h : groupWorker p q1 r1 = groupWorker p q2 r2) : q1 = q2 := by
  have hs : 0 < groupSize p := groupSize_pos hp
  have hval : q1.val * groupSize p + r1.val = q2.val * groupSize p + r2.val := by
    simpa only [groupWorker] using congrArg Fin.val h
  have hdiv := congrArg (fun t : ℕ => t / groupSize p) hval
  rw [Nat.mul_comm q1.val (groupSize p), Nat.mul_comm q2.val (groupSize p)] at hdiv
  rw [Nat.add_comm (groupSize p * q1.val) r1.val,
    Nat.add_comm (groupSize p * q2.val) r2.val] at hdiv
  rw [Nat.add_mul_div_left r1.val q1.val hs, Nat.add_mul_div_left r2.val q2.val hs] at hdiv
  have heq : q1.val = q2.val := by
    simpa [Nat.div_eq_of_lt r1.isLt, Nat.div_eq_of_lt r2.isLt] using hdiv
  exact Fin.ext heq

noncomputable def goodGroups (p : Params) (S : Finset (Fin p.n)) :
    Finset (Fin (groups p)) :=
  Finset.univ.filter fun q => ∀ r : Fin (groupSize p), groupWorker p q r ∉ S

lemma goodGroups_card (S : Finset (Fin p.n))
    (hp : 3 * p.f < (p.n : ℕ)) (hS : S.card ≤ p.f) :
    3 * (goodGroups p S).card > 2 * groups p := by
  classical
  let bad : Finset (Fin (groups p)) := Finset.univ \ goodGroups p S
  have hbad_card : bad.card ≤ S.card := by
    let f : {q // q ∈ bad} → {i // i ∈ S} := fun q =>
      ⟨groupWorker p q.val (Classical.choose (by
        have hq : q.val ∉ goodGroups p S := by
          have hm : q.val ∈ Finset.univ \ goodGroups p S := by
            simpa only [bad] using q.property
          exact (Finset.mem_sdiff.mp hm).2
        simp only [goodGroups, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        push Not at hq
        exact hq)), by
        have hq : q.val ∉ goodGroups p S := by
          have hm : q.val ∈ Finset.univ \ goodGroups p S := by
            simpa only [bad] using q.property
          exact (Finset.mem_sdiff.mp hm).2
        simp only [goodGroups, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        push Not at hq
        exact Classical.choose_spec hq⟩
    have hf : Function.Injective f := by
      intro q1 q2 h
      apply Subtype.ext
      have heq := congrArg (fun i : {i // i ∈ S} => (i.val : ℕ)) h
      dsimp only [f] at heq
      have hq := groupWorker_group_eq (p := p) hp (q1 := q1.val) (q2 := q2.val)
        (r1 := Classical.choose (by
          have hq : q1.val ∉ goodGroups p S := by
            have hm : q1.val ∈ Finset.univ \ goodGroups p S := by
              simpa only [bad] using q1.property
            exact (Finset.mem_sdiff.mp hm).2
          simp only [goodGroups, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          push Not at hq
          exact hq))
        (r2 := Classical.choose (by
          have hq : q2.val ∉ goodGroups p S := by
            have hm : q2.val ∈ Finset.univ \ goodGroups p S := by
              simpa only [bad] using q2.property
            exact (Finset.mem_sdiff.mp hm).2
          simp only [goodGroups, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          push Not at hq
          exact hq)) (by exact Fin.ext heq)
      exact hq
    calc
      bad.card = Fintype.card {q // q ∈ bad} := (Fintype.card_coe _).symm
      _ ≤ Fintype.card {i // i ∈ S} := Fintype.card_le_of_injective f hf
      _ = S.card := Fintype.card_coe _
  have hbad_eq : bad.card = groups p - (goodGroups p S).card := by
    simp [bad, Finset.card_sdiff]
  have hgood_le : (goodGroups p S).card ≤ groups p := by
    simpa [groups] using Finset.card_le_univ (goodGroups p S)
  dsimp [groups] at hbad_eq hgood_le ⊢
  omega

lemma proj_cont (p : Params) (hR : 0 ≤ p.R) : Continuous (proj p) := by
  unfold proj projectBallE
  exact continuous_const.add
    ((LongTails.Proofs.ProxLinearDualSensitivity.continuous_clipping (E := Point p) hR).comp
      (continuous_id.sub continuous_const))

lemma proj_mem (p : Params) {hR : 0 ≤ p.R} (x : Point p) :
    ‖proj p x - p.x0‖ ≤ p.R := by
  simpa [proj, projectBallE, sub_eq_add_neg, add_assoc] using
    OracleTemplate.norm_clip_le hR (x - p.x0)

lemma proj_distance (p : Params) {hR : 0 ≤ p.R} {y x : Point p}
    (hy : ‖y - p.x0‖ ≤ p.R) :
    ‖proj p x - y‖ ≤ ‖x - y‖ := by
  have he : proj p x - y = OracleTemplate.clip p.R (x - p.x0) - (y - p.x0) := by
    dsimp [proj, projectBallE]
    abel
  rw [he]
  have hh := OracleTemplate.norm_clip_sub_le hR hy (x - p.x0)
  simpa only [sub_sub_sub_cancel_right] using hh

noncomputable def gdTrajectory (p : Params) (cfg : Config p) (f : Point p → ℝ) :
    ℕ → Point p
  | 0 => p.x0
  | k + 1 => proj p (gdTrajectory p cfg f k - cfg.η • gradient f (gdTrajectory p cfg f k))

lemma groupMean_eq_gradient (S : Finset (Fin p.n))
    (g : Fin p.n → Point p → p.Ω → Point p) (f : Point p → ℝ)
    (hgood : ∀ i, i ∉ S → ∀ x ω, g i x ω = gradient f x)
    (q : Fin (groups p)) (hq : q ∈ goodGroups p S) (x : Point p) (ω : GroupSample p)
    (hp : 3 * p.f < (p.n : ℕ)) :
    roundMeans p g x ω q = gradient f x := by
  have hsize : (0 : ℝ) < (groupSize p : ℝ) := by
    exact_mod_cast groupSize_pos (p := p) hp
  have hq' := (Finset.mem_filter.mp hq).2
  unfold roundMeans
  rw [Finset.sum_congr rfl (fun r _ => hgood (groupWorker p q r) (hq' r) x (ω q r))]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hsize.ne', one_smul]

lemma estimate_eq_gradient (hp : 3 * p.f < (p.n : ℕ)) (S : Finset (Fin p.n))
    (g : Fin p.n → Point p → p.Ω → Point p) (f : Point p → ℝ)
    (hgood : ∀ i, i ∉ S → ∀ x ω, g i x ω = gradient f x)
    (hS : S.card ≤ p.f) (x : Point p) (ω : GroupSample p) :
    estimate p (roundMeans p g x ω) = gradient f x := by
  classical
  let G := goodGroups p S
  have hGcard : 3 * G.card > 2 * groups p := goodGroups_card (p := p) S hp hS
  have hmed := LongTails.Proofs.ByzantineMedianGroupSgdCore.medianCenter_second_moment
    (v := fun q : Fin (groups p) => roundMeans p g x ω q) G (gradient f x) hGcard
  have hsum0 : (∑ q ∈ G, ‖roundMeans p g x ω q - gradient f x‖ ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    rw [groupMean_eq_gradient S g f hgood q hq x ω hp]
    simp
  have hle : ‖estimate p (roundMeans p g x ω) - gradient f x‖ ^ 2 ≤ 0 := by
    have h := hmed
    rw [hsum0] at h
    simpa only [estimate, mul_zero, zero_div] using h
  have hzero : ‖estimate p (roundMeans p g x ω) - gradient f x‖ ^ 2 = 0 :=
    le_antisymm hle (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hzero))

lemma trajectory_eq_gdTrajectory (hp : 3 * p.f < (p.n : ℕ)) (cfg : Config p)
    (S : Finset (Fin p.n)) (g : Fin p.n → Point p → p.Ω → Point p) (f : Point p → ℝ)
    (hgood : ∀ i, i ∉ S → ∀ x ω, g i x ω = gradient f x)
    (hS : S.card ≤ p.f) (samples : Samples p) (k : ℕ) :
    trajectory p cfg g samples k = gdTrajectory p cfg f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [trajectory, gdTrajectory, ih]
      have hest := estimate_eq_gradient hp S g f hgood hS
        (gdTrajectory p cfg f k) (samples k)
      rw [hest]

lemma gd_descent (cfg : Config p) (f : Point p → ℝ) {xstar : Point p}
    (hL : 0 < p.L) (hη : 0 < cfg.η) (hηL : cfg.η * p.L ≤ 1 / 2)
    (hconv : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖)
    (hmin : IsMinOn f Set.univ xstar) (hR : 0 ≤ p.R)
    (hxstar : ‖xstar - p.x0‖ ≤ p.R) (x : Point p) :
    ‖proj p (x - cfg.η • gradient f x) - xstar‖ ^ 2 +
        cfg.η * (f x - f xstar) ≤ ‖x - xstar‖ ^ 2 := by
  have hdet := OracleTemplate.StochasticGradient.deterministic_step
    hL hη.le hηL hconv hgrad hlip hmin x
  have hproj := proj_distance p (hR := hR) (y := xstar) hxstar
    (x := x - cfg.η • gradient f x)
  have hsq := mul_self_le_mul_self (norm_nonneg _) hproj
  nlinarith

lemma gd_sum_bound (cfg : Config p) (f : Point p → ℝ) {xstar : Point p}
    (hL : 0 < p.L) (hη : 0 < cfg.η) (hηL : cfg.η * p.L ≤ 1 / 2)
    (hconv : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖)
    (hmin : IsMinOn f Set.univ xstar) (hR : 0 ≤ p.R)
    (hxstar : ‖xstar - p.x0‖ ≤ p.R) (K : ℕ) :
    cfg.η * (∑ k ∈ Finset.range K, (f (gdTrajectory p cfg f k) - f xstar)) +
        ‖gdTrajectory p cfg f K - xstar‖ ^ 2 ≤ ‖p.x0 - xstar‖ ^ 2 := by
  induction K with
  | zero => simp [gdTrajectory]
  | succ K ih =>
      have hstep := gd_descent cfg f hL hη hηL hconv hgrad hlip hmin hR hxstar
        (gdTrajectory p cfg f K)
      have hstep' : ‖gdTrajectory p cfg f (K + 1) - xstar‖ ^ 2 +
          cfg.η * (f (gdTrajectory p cfg f K) - f xstar) ≤
          ‖gdTrajectory p cfg f K - xstar‖ ^ 2 := by
        simpa only [gdTrajectory] using hstep
      rw [Finset.sum_range_succ]
      nlinarith [ih, hstep']

lemma gd_average_bound (cfg : Config p) (f : Point p → ℝ) {xstar : Point p}
    (hL : 0 < p.L) (hη : 0 < cfg.η) (hηL : cfg.η * p.L ≤ 1 / 2)
    (hconv : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖)
    (hmin : IsMinOn f Set.univ xstar) (hR : 0 ≤ p.R)
    (hxstar : ‖xstar - p.x0‖ ≤ p.R) (K : ℕ) :
    (∑ k ∈ Finset.range K, (f (gdTrajectory p cfg f k) - f xstar)) ≤
      ‖p.x0 - xstar‖ ^ 2 / cfg.η := by
  have h := gd_sum_bound cfg f hL hη hηL hconv hgrad hlip hmin hR hxstar K
  have hnon := sq_nonneg ‖gdTrajectory p cfg f K - xstar‖
  have h' : cfg.η * (∑ k ∈ Finset.range K, (f (gdTrajectory p cfg f k) - f xstar)) ≤
      ‖p.x0 - xstar‖ ^ 2 := by nlinarith
  exact (le_div_iff₀ hη).mpr (by simpa [mul_comm] using h')


lemma output_eq_gdTrajectory (hp : 3 * p.f < (p.n : ℕ)) (cfg : Config p)
    (S : Finset (Fin p.n)) (g : Fin p.n → Point p → p.Ω → Point p) (f : Point p → ℝ)
    (hgood : ∀ i, i ∉ S → ∀ x ω, g i x ω = gradient f x)
    (hS : S.card ≤ p.f) (seed : Fin cfg.iterations × Samples p) :
    output p cfg g seed = gdTrajectory p cfg f seed.1.val :=
  trajectory_eq_gdTrajectory hp cfg S g f hgood hS seed.2 seed.1.val

lemma measurable_output_gd (cfg : Config p) (f : Point p → ℝ) :
    Measurable (fun seed : Fin cfg.iterations × Samples p =>
      gdTrajectory p cfg f seed.1.val) :=
  measurable_from_prod_countable_right (fun i : Fin cfg.iterations =>
    (measurable_const : Measurable (fun _ : Samples p => gdTrajectory p cfg f i.val)))

lemma measurable_output (hp : 3 * p.f < (p.n : ℕ)) (cfg : Config p)
    (S : Finset (Fin p.n)) (g : Fin p.n → Point p → p.Ω → Point p) (f : Point p → ℝ)
    (hgood : ∀ i, i ∉ S → ∀ x ω, g i x ω = gradient f x)
    (hS : S.card ≤ p.f) :
    Measurable (output p cfg g) := by
  have h : output p cfg g = fun seed : Fin cfg.iterations × Samples p =>
      gdTrajectory p cfg f seed.1.val := by
    funext seed
    exact output_eq_gdTrajectory hp cfg S g f hgood hS seed
  rw [h]
  exact measurable_output_gd cfg f

lemma output_integral_eq (hp : 3 * p.f < (p.n : ℕ)) (cfg : Config p)
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    (S : Finset (Fin p.n)) (f : Point p → ℝ)
    (hgood : ∀ i, i ∉ S → ∀ x ω, g i x ω = gradient f x)
    (hS : S.card ≤ p.f) {xstar : Point p} :
    (∫ seed : Fin cfg.iterations × Samples p,
        f (output p cfg g seed) - f xstar
        ∂(((algorithm p cfg).law).toMeasure.prod ((system p g P).law).toMeasure)) =
      (1 / (cfg.iterations : ℝ)) *
        ∑ k ∈ Finset.range (cfg.iterations : ℕ),
          (f (gdTrajectory p cfg f k) - f xstar) := by
  classical
  let K : ℕ := cfg.iterations
  let gF : Fin cfg.iterations → ℝ := fun i =>
    f (gdTrajectory p cfg f i.val) - f xstar
  have hfun : (fun seed : Fin cfg.iterations × Samples p =>
      f (output p cfg g seed) - f xstar) =
      (fun seed : Fin cfg.iterations × Samples p => gF seed.1) := by
    funext seed
    rw [output_eq_gdTrajectory hp cfg S g f hgood hS seed]
  rw [hfun]
  have hlaw : (((algorithm p cfg).law).toMeasure.prod
      ((system p g P).law).toMeasure) =
      (PMF.uniformOfFintype (Fin cfg.iterations)).toMeasure.prod (P.toMeasure) := by
    simp [system, algorithm]
  rw [hlaw]
  have hg_int : Integrable gF ((PMF.uniformOfFintype (Fin cfg.iterations)).toMeasure :
      Measure (Fin cfg.iterations)) := Integrable.of_finite
  have hmap : Measure.map Prod.fst
      (((PMF.uniformOfFintype (Fin cfg.iterations)).toMeasure).prod (P.toMeasure)) =
      (PMF.uniformOfFintype (Fin cfg.iterations)).toMeasure := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hprod_int : Integrable (fun z : Fin cfg.iterations × Samples p => gF z.1)
      (((PMF.uniformOfFintype (Fin cfg.iterations)).toMeasure).prod (P.toMeasure)) := by
    have hg' : Integrable gF (Measure.map Prod.fst
        (((PMF.uniformOfFintype (Fin cfg.iterations)).toMeasure).prod (P.toMeasure))) := by
      rwa [hmap]
    simpa only [Function.comp_def] using hg'.comp_measurable measurable_fst
  rw [integral_prod _ hprod_int]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_fintype hg_int]
  have hmass (i : Fin cfg.iterations) :
      ((PMF.uniformOfFintype (Fin cfg.iterations)).toMeasure).real {i} =
        1 / (cfg.iterations : ℝ) := by
    simp [measureReal_def,
      PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton _)]
  simp only [hmass, smul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k => f (gdTrajectory p cfg f k) - f xstar) _


lemma integrable_output_gap (hp : 3 * p.f < (p.n : ℕ)) (cfg : Config p)
    {g : Fin p.n → Point p → p.Ω → Point p} {P : ProbabilityMeasure (Samples p)}
    (S : Finset (Fin p.n)) (f : Point p → ℝ)
    (hgood : ∀ i, i ∉ S → ∀ x ω, g i x ω = gradient f x)
    (hS : S.card ≤ p.f) {xstar : Point p} :
    Integrable (fun seed : Fin cfg.iterations × Samples p =>
      f (output p cfg g seed) - f xstar)
      (((algorithm p cfg).law).toMeasure.prod ((system p g P).law).toMeasure) := by
  classical
  let gF : Fin cfg.iterations → ℝ := fun i => f (gdTrajectory p cfg f i.val) - f xstar
  have hfun : (fun seed : Fin cfg.iterations × Samples p =>
      f (output p cfg g seed) - f xstar) = fun seed => gF seed.1 := by
    funext seed
    rw [output_eq_gdTrajectory hp cfg S g f hgood hS seed]
  rw [hfun]
  have hg_int : Integrable gF ((PMF.uniformOfFintype (Fin cfg.iterations)).toMeasure :
      Measure (Fin cfg.iterations)) := Integrable.of_finite
  have hmap : Measure.map Prod.fst
      (((PMF.uniformOfFintype (Fin cfg.iterations)).toMeasure).prod ((P : Measure (Samples p)))) =
      (PMF.uniformOfFintype (Fin cfg.iterations)).toMeasure := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hprod_int : Integrable (fun z : Fin cfg.iterations × Samples p => gF z.1)
      (((PMF.uniformOfFintype (Fin cfg.iterations)).toMeasure).prod ((P : Measure (Samples p)))) := by
    have hg' : Integrable gF (Measure.map Prod.fst
        (((PMF.uniformOfFintype (Fin cfg.iterations)).toMeasure).prod ((P : Measure (Samples p))))) := by
      rwa [hmap]
    simpa only [Function.comp_def] using hg'.comp_measurable measurable_fst
  simpa [algorithm, system] using hprod_int

end LongTails.Proofs.ByzantineMedianGroupSgdConvergence

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import LongTails.Proofs.SymmetricReverseFisherGaussian
import LongTails.Proofs.GaussianFacts
import Mathlib.MeasureTheory.Integral.Pi
import LongTails.Proofs.SubGaussianNetProbability
import LongTails.Proofs.CovarianceAcceleratedGaussian

section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginWindows
open SymmetricReverseFisherGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def redraw (u : E) (p : E × E) :=
  p.1 + (⟪u,p.2⟫ - ⟪u,p.1⟫) • u

lemma redraw_map (u : E) (hu : ‖u‖ = 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (redraw u) = stdGaussian E := by
  apply Measure.ext_of_charFun
  ext t
  let a := ⟪u,t⟫ • u
  have he (p : E × E) : ⟪redraw u p,t⟫ = ⟪p.1,t - a⟫ + ⟪p.2,a⟫ := by
    simp only [redraw, a, inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm p.1 u, real_inner_comm p.2 u]
    ring
  have hn : ‖t - a‖^2 + ‖a‖^2 = ‖t‖^2 := by
    rw [norm_sub_sq_real]
    simp only [a, real_inner_smul_right, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_comm t u]
    ring
  rw [charFun_apply, integral_map (by unfold redraw; fun_prop) (by fun_prop)]
  simp_rw [he, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun z => Complex.exp (⟪z,t-a⟫ * Complex.I))
    (fun z => Complex.exp (⟪z,a⟫ * Complex.I))]
  change charFun (stdGaussian E) (t-a) * charFun (stdGaussian E) a = _
  rw [charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  have he' := congrArg (fun x : ℝ => (x : ℂ)) hn
  push_cast at he'
  congr 1
  linear_combination -he' / 2

noncomputable def weight (t : ℝ) := Real.exp (-t^2)

lemma weight_interval (x : ℝ) : weight x ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))⟩

lemma weight_mean {a b : ℝ} (hb : 16 ≤ b) :
    (∫ t, weight (a+b*t) ∂gaussianReal 0 1) ≤ 1/4 := by
  let S := {t : ℝ | |a/b+t| < 1/8}
  have hm : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have h₁ : Integrable (fun t => weight (a+b*t)) (gaussianReal 0 1) := by
    refine Integrable.of_bound (by unfold weight; fun_prop) 1 (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (weight_interval _).1]
    exact (weight_interval _).2
  have h₂ : Integrable (S.indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const _).indicator hm
  have ht (t : ℝ) : weight (a+b*t) ≤ S.indicator (fun _ => (1:ℝ)) t + 1/8 := by
    by_cases h : t ∈ S
    · rw [Set.indicator_of_mem h]
      linarith only [(weight_interval (a+b*t)).2]
    rw [Set.indicator_of_notMem h, zero_add, weight, Real.exp_neg, inv_eq_one_div]
    have ha : 1/8 ≤ |a/b+t| := not_lt.mp h
    have hp : 0 < b := by linarith
    have hl : 2 ≤ |a+b*t| := by
      have he := mul_le_mul_of_nonneg_left ha hp.le
      rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_add, mul_div_cancel₀ _ hp.ne'] at he
      linarith
    apply one_div_le_one_div_of_le (by norm_num)
    have hsq : (3:ℝ) ≤ (a+b*t)^2 := by nlinarith [sq_abs (a+b*t)]
    refine le_trans ?_ (Real.exp_le_exp.mpr hsq)
    rw [show (3:ℝ) = ↑(3:ℕ)*1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3)
  have hi := integral_mono h₁ (h₂.add (integrable_const (1/8:ℝ))) ht
  simp only [Pi.add_apply] at hi
  rw [integral_add h₂ (integrable_const _), integral_indicator_one hm,
    integral_const, probReal_univ, one_smul] at hi
  have hs : (gaussianReal 0 1).real S ≤ 1/10 := by
    convert GaussianFacts.small_ball 1 one_ne_zero (a/b) (1/8) (by norm_num) using 1; norm_num
  linarith only [hi, hs]

variable {Y : Type*}

def separated (r : ℝ) : List (E × Y) → Prop
  | [] => True
  | (x, _) :: l => separated r l ∧ ∃ u, ‖u‖ = 1 ∧ 16*r ≤ ⟪u,x⟫ ∧ ∀ z ∈ l, ⟪u,z.1⟫ = 0

noncomputable def row (r : ℝ) (y : Y → ℝ) (l : List (E × Y)) (g : E) :=
  (l.map fun z => weight ((⟪g,z.1⟫ - y z.2) / r)).prod

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma row_cons (r : ℝ) (y : Y → ℝ) (z : E × Y) (l : List (E × Y)) (g : E) :
    row r y (z :: l) g = weight ((⟪g,z.1⟫ - y z.2) / r) * row r y l g := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma row_bound (r : ℝ) (y : Y → ℝ) (l : List (E × Y)) (g : E) :
    row r y l g ∈ Set.Ioc (0:ℝ) 1 := by
  induction l with
  | nil => exact ⟨zero_lt_one,le_rfl⟩
  | cons z l ih =>
    rw [row_cons]
    exact ⟨mul_pos (weight_interval _).1 ih.1,
      (mul_le_of_le_one_right (weight_interval _).1.le ih.2).trans (weight_interval _).2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma row_cont (r : ℝ) (y : Y → ℝ) (l : List (E × Y)) : Continuous (row r y l) := by
  induction l with
  | nil => exact continuous_const
  | cons z l ih =>
    change Continuous (fun g => weight ((⟪g,z.1⟫ - y z.2) / r) * row r y l g)
    unfold weight
    fun_prop

lemma row_average {r : ℝ} (hr : 0 < r) (y : Y → ℝ) (l : List (E × Y)) (h : separated r l) :
    (∫ g, row r y l g ∂stdGaussian E) ≤ (1/4:ℝ)^l.length := by
  induction l with
  | nil => simp [row]
  | cons z l ih =>
    obtain ⟨hl,u,hu,hs,ho⟩ := h
    have hi : Integrable (row r y l) (stdGaussian E) := by
      refine Integrable.of_bound (row_cont r y l).aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (row_bound _ _ _ _).1]
      exact (row_bound _ _ _ _).2
    let F (p : E × E) := row r y (z :: l) (redraw u p)
    have hm : Measurable F :=
      (row_cont _ _ _).measurable.comp (by unfold redraw; fun_prop)
    have hF : Integrable F ((stdGaussian E).prod (stdGaussian E)) := by
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
      unfold F
      rw [Real.norm_eq_abs, abs_of_pos (row_bound _ _ _ _).1]
      exact (row_bound _ _ _ _).2
    have he := integral_map (μ := (stdGaussian E).prod (stdGaussian E)) (f := row r y (z :: l))
      (show AEMeasurable (redraw u) _ from by unfold redraw; fun_prop)
      (row_cont _ _ _).aestronglyMeasurable
    rw [redraw_map u hu] at he
    rw [he, integral_prod _ hF, List.length_cons, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih hl) (by norm_num : (0:ℝ) ≤ 1/4))
    rw [← integral_mul_const]
    apply integral_mono hF.integral_prod_left (hi.mul_const _)
    intro g
    let a := (⟪g,z.1⟫ - ⟪u,g⟫ * ⟪u,z.1⟫ - y z.2) / r
    let b := ⟪u,z.1⟫ / r
    have hh (v : E) : F (g,v) = row r y l g * weight (a+b*⟪u,v⟫) := by
      have hl' : row r y l (redraw u (g,v)) = row r y l g := by
        unfold row
        congr 1
        refine List.map_congr_left ?_
        intro w hw
        simp [redraw, inner_add_left, real_inner_smul_left, ho w hw]
      unfold F
      rw [row_cons, hl', mul_comm]
      congr 2
      simp only [a,b,redraw,inner_add_left,real_inner_smul_left]
      ring
    change (∫ v, F (g,v) ∂stdGaussian E) ≤ row r y l g * (1/4)
    simp_rw [hh]
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (row_bound _ _ _ _).1.le
    have hmap := gaussian_projection u
    rw [hu, one_pow, Real.toNNReal_one] at hmap
    have hw := integral_map (μ := stdGaussian E) (f := fun t => weight (a+b*t))
      (show AEMeasurable (fun v => ⟪u,v⟫) _ by fun_prop)
      (by unfold weight; fun_prop)
    rw [hmap] at hw
    exact hw.ge.trans (weight_mean ((le_div_iff₀ hr).mpr hs))

variable {n : ℕ}

noncomputable def screen (r : ℝ) (y : Y → Fin n → ℝ) (l : List (E × Y)) (g : Fin n → E) :=
  (∏ i, row r (fun z => y z i) l (g i)) * Real.exp (n * (l.length:ℝ) / 4)

lemma screen_integral {r : ℝ} (hr : 0 < r) (y : Y → Fin n → ℝ) (l : List (E × Y))
    (h : separated r l) :
    (∫ g, screen r y l g ∂Measure.pi (fun _ : Fin n => stdGaussian E)) ≤
      Real.exp (-(n:ℝ) * l.length / 2) := by
  unfold screen
  rw [integral_mul_const, integral_fintype_prod_eq_prod
    (fun i => row r (fun z => y z i) l)]
  have hq : (1/4:ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith only [Real.exp_one_lt_d9])
  refine (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (g := fun _ => Real.exp (-1) ^ l.length)
    ?_ ?_) (Real.exp_pos _).le).trans ?_
  · exact fun i _ => integral_nonneg (fun g => (row_bound _ _ _ _).1.le)
  · exact fun i _ => (row_average hr _ l h).trans (pow_le_pow_left₀ (by norm_num) hq _)
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, Real.exp_le_exp]
    nlinarith only [show 0 ≤ (n:ℝ) * l.length by positivity]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma screen_nonneg (r : ℝ) (y : Y → Fin n → ℝ) (l : List (E × Y)) (g : Fin n → E) :
    0 ≤ screen r y l g :=
  mul_nonneg (Finset.prod_nonneg (fun _ _ => (row_bound _ _ _ _).1.le)) (Real.exp_pos _).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma screen_hit (r : ℝ) (y : Y → Fin n → ℝ) (l : List (E × Y)) (g : Fin n → E)
    (h : ∀ z ∈ l, ∑ i, ((⟪g i,z.1⟫ - y z.2 i) / r)^2 ≤ (n:ℝ) / 4) :
    1 ≤ screen r y l g := by
  induction l with
  | nil => simp [screen, row]
  | cons z l ih =>
    have hz := h z List.mem_cons_self
    have hl := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    let a (i : Fin n) := ((⟪g i,z.1⟫ - y z.2 i) / r)^2
    change (∑ i, a i) ≤ (n:ℝ) / 4 at hz
    have ha : 1 ≤ Real.exp (∑ i, -a i) * Real.exp (n/4:ℝ) := by
      rw [← Real.exp_add, Real.one_le_exp_iff, Finset.sum_neg_distrib]
      linarith
    refine (one_le_mul_of_one_le_of_one_le hl ha).trans_eq ?_
    unfold screen
    simp only [row_cons, weight, Finset.prod_mul_distrib, ← Real.exp_sum,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [show (n:ℝ) * (l.length+1:ℝ) / 4 = n * (l.length:ℝ)/4 + n/4 by ring, Real.exp_add]
    unfold a
    ring

end LongTails.Proofs.PowerMarginWindows

end

section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace LongTails.Proofs.PowerMarginMatrix
open EuclideanGridNet SubGaussianNetProbability CovarianceAcceleratedGaussian

variable {n : ℕ}

noncomputable def rows (n : ℕ) := Measure.pi (fun _ : Fin n => stdGaussian (Point n))

instance (n : ℕ) : IsProbabilityMeasure (rows n) := by unfold rows; infer_instance

lemma scalar_tail {u v : Point n} (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) :
    HasSubgaussianMGF (fun g : Fin n → Point n => ⟪columnOperator g u, v⟫) 16 (rows n) := by
  let L (i : Fin n) := innerSL ℝ (u i • v)
  let c (i : Fin n) : ℝ≥0 := (‖u i • v‖ ^ 2).toNNReal
  have hg (i : Fin n) : HasSubgaussianMGF (L i) (c i) (stdGaussian (Point n)) := by
    apply gaussian_dual_subgaussian
    unfold L c
    rw [innerSL_apply_norm, Real.coe_toNNReal _ (sq_nonneg _)]
  have hi := iIndepFun_pi (μ := fun _ : Fin n => stdGaussian (Point n))
    (X := fun i => L i) (fun i => (L i).continuous.measurable.aemeasurable)
  have hm (i : Fin n) : HasSubgaussianMGF (fun g => L i (g i)) (c i) (rows n) := by
    have heval := measurePreserving_eval (fun _ : Fin n => stdGaussian (Point n)) i
    have h := hg i
    rw [← heval.map_eq] at h
    exact HasSubgaussianMGF.of_map heval.measurable.aemeasurable h
  have hs := HasSubgaussianMGF.sum_of_iIndepFun hi (s := Finset.univ) (c := c) (fun i _ => hm i)
  have he (g : Fin n → Point n) : ⟪columnOperator g u,v⟫ = ∑ i, L i (g i) := by
    rw [columnOperator_apply, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [L, innerSL_apply_apply, real_inner_smul_left, real_inner_comm (g i) v]
  simp_rw [he]
  have hc : ((∑ i, c i : ℝ≥0) : ℝ) ≤ ((16:ℝ≥0):ℝ) := by
    simp only [c, NNReal.coe_sum, Real.coe_toNNReal _ (sq_nonneg _)]
    simp only [norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, ← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2)
      (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨hs.integrable_exp_mul, fun t => (hs.mgf_le t).trans ?_⟩
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg t)) (by norm_num))

lemma packing (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ S : Finset (E), S.card ≤ 5^(Module.finrank ℝ E) ∧ (∀ v ∈ S, ‖v‖ ≤ 2) ∧
      ∀ y : E, ‖y‖ ≤ 2 → ∃ v ∈ S, ‖y - v‖ ≤ 1 := by
  classical
  let P (m : ℕ) := ∃ S : Finset (E), S.card = m ∧ (∀ v ∈ S, ‖v‖ ≤ 2) ∧
    ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 1 ≤ ‖v - w‖
  have h (m) (hP : P m) : m ≤ 5^(Module.finrank ℝ E) := by
    obtain ⟨S,rfl,h₁,h₂⟩ := hP
    exact Besicovitch.card_le_of_separated S h₁ h₂
  have h₀ : P 0 := ⟨∅,by simp⟩
  obtain ⟨S,hs,h₁,h₂⟩ := Nat.findGreatest_spec (h 0 h₀) h₀
  refine ⟨S,h _ ⟨S,rfl,h₁,h₂⟩,h₁,?_⟩
  intro y hy
  by_contra! hf
  have hn : y ∉ S := fun he => by have := hf y he; simp at this; linarith
  have hm : P (S.card+1) := by
    refine ⟨insert y S, Finset.card_insert_of_notMem hn, ?_, ?_⟩
    · simpa only [Finset.forall_mem_insert] using And.intro hy h₁
    · simp only [Finset.forall_mem_insert]
      exact ⟨⟨fun he => (he rfl).elim, fun v hv _ => (hf v hv).le⟩,
        fun v hv => ⟨fun _ => by rw [norm_sub_rev]; exact (hf v hv).le, h₂ v hv⟩⟩
  exact Nat.not_succ_le_self _ ((Nat.le_findGreatest (h _ hm) hm).trans hs.ge)

lemma packing_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset (E)} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ y : E, ‖y‖ ≤ 2 → ∃ v ∈ S, ‖y - v‖ ≤ 1)
    (z : E) (h : ∀ u ∈ S, |⟪z,u⟫| ≤ B) : ‖z‖ ≤ B := by
  by_cases hz : z = 0
  · simpa [hz] using hB
  have hp := norm_pos_iff.mpr hz
  let y := (2 / ‖z‖) • z
  have hy : ‖y‖ = 2 := by
    unfold y
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / ‖z‖)]
    field_simp
  have he : ⟪z,y⟫ = 2 * ‖z‖ := by
    simp only [y, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  obtain ⟨v,hv,hr⟩ := hc y hy.le
  have hh := (real_inner_le_norm z (y - v)).trans (mul_le_mul_of_nonneg_left hr hp.le)
  rw [inner_sub_right, he] at hh
  linarith [(le_abs_self _).trans (h v hv)]

noncomputable def scale (n : ℕ) := 32 * Real.sqrt n

lemma scale_pos (hn : 1 ≤ n) : 0 < scale n := by
  unfold scale
  positivity

lemma operator_tail (hn : 1 ≤ n) :
    (rows n).real {g | scale n < ‖columnOperator g‖} ≤ 1 / 4 := by
  classical
  obtain ⟨S,hS,hb,hc⟩ := packing (Point n)
  rw [finrank_euclideanSpace_fin] at hS
  let ι := {u : Point n // u ∈ S} × {v : Point n // v ∈ S}
  have hh := finite_abs_tail (fun i : ι => scalar_tail (hb _ i.1.property) (hb _ i.2.property))
    (scale n) (scale_pos hn).le
  refine le_trans (measureReal_mono ?_) (hh.trans ?_)
  · intro g hg
    by_contra hf
    change scale n < ‖columnOperator g‖ at hg
    apply not_le.mpr hg
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (scale_pos hn).le
    intro x hx
    apply packing_bound (scale_pos hn).le hc
    intro v hv
    have hd : ‖ContinuousLinearMap.adjoint (columnOperator g) v‖ ≤ scale n := by
      apply packing_bound (scale_pos hn).le hc
      intro u hu
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      exact le_of_not_gt fun h => hf ⟨(⟨u,hu⟩,⟨v,hv⟩),h⟩
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hx,one_mul]; exact hd)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hg : (Fintype.card ι:ℝ) ≤ Real.exp (4*n) := by
    simp only [ι,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
    rw [show 4*(n:ℝ) = n * 2 + n * 2 by ring,Real.exp_add,Real.exp_nat_mul]
    have h5 : (5:ℝ) ≤ Real.exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    gcongr <;> exact (show (S.card:ℝ) ≤ 5^n by exact_mod_cast hS).trans
      (pow_le_pow_left₀ (by norm_num) h5 n)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2))
    (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add, scale, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))]
  norm_num
  have he : Real.exp (-6) ≤ 1/8 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (6:ℝ) = ↑(6:ℕ)*1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6)
  exact (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by linarith)).trans he)
    (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

lemma discretize {Ω V : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
    (F : Ω → V) (hm : Measurable F) {R r : ℝ} (hr : 0 < r)
    (hp : P.real {ω | R < ‖F ω‖} ≤ 1/4) :
    ∃ (k : ℕ) (a : Fin k → V) (w : Fin k → ℝ), (∀ i, ‖a i‖ ≤ R) ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) ∈ Set.Icc (3/4:ℝ) 1 ∧
      ∀ (t : Fin k → ℝ) (g : Ω → ℝ), Integrable g P → (∀ ω, 0 ≤ g ω) →
        (∀ i ω, ‖F ω - a i‖ < r → t i ≤ g ω) → (∑ i, w i * t i) ≤ ∫ ω, g ω ∂P := by
  classical
  obtain ⟨S, hb, hf, hc⟩ := (isCompact_closedBall (0 : V) R).finite_cover_balls hr
  let := hf.fintype
  let k := Fintype.card S
  let e : Fin k ≃ S := (Fintype.equivFin S).symm
  let a (i : Fin k) : V := (e i).val
  let U (i : Fin k) := F ⁻¹' Metric.ball (a i) r
  have hu (i) : MeasurableSet (U i) := hm measurableSet_ball
  let D := disjointed U
  have hd (i) : MeasurableSet (D i) := by
    rw [show D = disjointed U from rfl, disjointed_apply, Finset.sup_eq_iSup]
    exact (hu i).diff (MeasurableSet.biUnion ((Finset.finite_toSet _).countable) (fun j _ => hu j))
  have hn : P.real (⋃ i, D i) = ∑ i, P.real (D i) :=
    measureReal_iUnion_fintype (disjoint_disjointed U) hd
  refine ⟨k, a, fun i => P.real (D i), fun i => mem_closedBall_zero_iff.mp (hb (e i).property),
    fun _ => measureReal_nonneg, ?_, ?_⟩
  · rw [← hn, show D = disjointed U from rfl, iUnion_disjointed]
    refine ⟨?_, (measureReal_mono (Set.subset_univ _)).trans (probReal_univ (μ := P)).le⟩
    have hcov : {ω | R < ‖F ω‖}ᶜ ⊆ ⋃ i, U i := by
      intro ω hw
      have hw' : F ω ∈ Metric.closedBall (0 : V) R :=
        mem_closedBall_zero_iff.mpr (not_lt.mp hw)
      obtain ⟨z,hz,hb'⟩ := Set.mem_iUnion₂.mp (hc hw')
      obtain ⟨i, hi⟩ := e.surjective ⟨z,hz⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change F ω ∈ Metric.ball (e i).val r
      rw [hi]
      exact hb'
    refine le_trans ?_ (measureReal_mono hcov)
    rw [measureReal_compl (measurableSet_lt measurable_const hm.norm), probReal_univ]
    linarith only [hp]
  · intro t g hg hg₀ h
    let f (i : Fin k) := (D i).indicator (fun _ => t i)
    have hi (i : Fin k) : Integrable (f i) P := (integrable_const _).indicator (hd i)
    have he (i) : P.real (D i) * t i = ∫ ω, f i ω ∂P := by
      unfold f
      rw [integral_indicator (hd i), setIntegral_const, smul_eq_mul]
    simp_rw [he]
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    apply integral_mono (integrable_finsetSum _ (fun i _ => hi i)) hg
    intro ω
    change (∑ i, f i ω) ≤ g ω
    by_cases hw : ∃ i, ω ∈ D i
    · obtain ⟨i, hi'⟩ := hw
      rw [Finset.sum_eq_single i]
      · rw [show f i ω = t i from Set.indicator_of_mem hi' _]
        exact h i ω (by simpa only [Metric.mem_ball, dist_eq_norm] using
          (show F ω ∈ Metric.ball (a i) r from disjointed_le U i hi'))
      · intro j _ hj
        exact Set.indicator_of_notMem (fun hj' => Set.disjoint_left.mp
          (disjoint_disjointed U hj) hj' hi') _
      · simp
    · have he' (i) : f i ω = 0 := Set.indicator_of_notMem (fun hi' => hw ⟨i,hi'⟩) _
      simpa only [he', Finset.sum_const_zero] using hg₀ ω

open PowerMarginWindows

lemma column_measurable : Measurable (columnOperator (m := n) (T := n)) := by
  apply Continuous.measurable
  unfold columnOperator
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact (ContinuousLinearMap.smulRightL ℝ (Point n) (Point n)
    (EuclideanSpace.proj i)).continuous.comp (continuous_apply i)

lemma dual_entry (g : Fin n → Point n) (u : Point n) (i : Fin n) :
    ContinuousLinearMap.adjoint (columnOperator g) u i = ⟪g i,u⟫ := by
  have he : columnOperator g (EuclideanSpace.single i 1) = g i := by
    rw [columnOperator_apply, Finset.sum_eq_single i]
    · simp
    · exact fun j _ hj => by simp [hj]
    · simp
  have hh := ContinuousLinearMap.adjoint_inner_right (columnOperator g)
    (EuclideanSpace.single i 1) u
  rw [he, EuclideanSpace.inner_single_left] at hh
  simpa using hh

lemma screen_integrable (r : ℝ) (l : List (Point n × Point n)) :
    Integrable (screen r (fun z : Point n => z.ofLp) l) (rows n) := by
  have hc : Continuous (screen r (fun z : Point n => z.ofLp) l) := by
    unfold screen
    refine Continuous.mul (continuous_finsetProd _ (fun i _ => ?_)) continuous_const
    exact (row_cont _ _ _).comp (continuous_apply _)
  refine Integrable.of_bound hc.aestronglyMeasurable (Real.exp (n * (l.length:ℝ) / 4))
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (screen_nonneg _ _ _ _)]
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  exact Finset.prod_le_one₀ (fun _ _ => (row_bound _ _ _ _).1.le) (fun _ _ => (row_bound _ _ _ _).2)

lemma screen_close {r : ℝ} (hr : 0 < r) (l : List (Point n × Point n))
    (A : Point n →L[ℝ] Point n) (g : Fin n → Point n)
    (hg : ‖columnOperator g - A‖ < r * Real.sqrt n / 4)
    (ht : ∀ z ∈ l, ‖z.1‖ ≤ 1 ∧ ‖ContinuousLinearMap.adjoint A z.1 - z.2‖ ≤ r * Real.sqrt n / 4) :
    1 ≤ screen r (fun z : Point n => z.ofLp) l g := by
  apply screen_hit
  intro z hz
  obtain ⟨hx,hy⟩ := ht z hz
  have he : ‖ContinuousLinearMap.adjoint (columnOperator g) z.1 - z.2‖ ≤ r * Real.sqrt n / 2 := by
    have hu := (ContinuousLinearMap.adjoint (columnOperator g - A)).le_opNorm z.1
    rw [ContinuousLinearMap.adjoint.norm_map, map_sub, sub_apply] at hu
    have hn := hu.trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hg.le)
    linarith only [norm_sub_le_norm_sub_add_norm_sub
      (ContinuousLinearMap.adjoint (columnOperator g) z.1) (ContinuousLinearMap.adjoint A z.1) z.2,
      hn, hy]
  have hf := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [EuclideanSpace.real_norm_sq_eq, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hf
  simp only [PiLp.sub_apply, dual_entry] at hf
  simp only [div_pow, ← Finset.sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
  linarith only [hf]

lemma prior (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (W : Fin k → Point n →L[ℝ] Point n) (w : Fin k → ℝ),
      (∀ i, ‖W i‖ ≤ scale n) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ∈ Set.Icc (3/4:ℝ) 1 ∧
      ∀ (l : List (Point n × Point n)), separated r l → ∀ (t : Fin k → Bool),
      (∀ i, t i → ∀ z ∈ l, ‖z.1‖ ≤ 1 ∧ ‖W i z.1 - z.2‖ ≤ r * Real.sqrt n / 4) →
      (∑ i, if t i then w i else 0) ≤ Real.exp (-(n:ℝ) * l.length / 2) := by
  have hn' : 0 < n := hn
  obtain ⟨k,A,w,hA,hw,hs,h⟩ := discretize columnOperator column_measurable
    (by positivity : 0 < r * Real.sqrt n / 4) (operator_tail hn)
  refine ⟨k, fun i => ContinuousLinearMap.adjoint (A i), w,
    fun i => by rw [ContinuousLinearMap.adjoint.norm_map]; exact hA i, hw, hs, ?_⟩
  intro l hl t ht
  have hbound := h (fun i => if t i then 1 else 0) _ (screen_integrable r l)
    (screen_nonneg _ _ _) (fun i g hg => by
      split
      next hi => exact screen_close hr l _ _ hg (ht i hi)
      next => exact screen_nonneg _ _ _ _)
  simp only [mul_ite, mul_one, mul_zero] at hbound
  exact hbound.trans (screen_integral hr _ _ hl)

end LongTails.Proofs.PowerMarginMatrix

end

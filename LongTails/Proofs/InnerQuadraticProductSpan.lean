import LongTails.Proofs.OracleLowerBounds
import LongTails.Algorithms.InnerQuadraticProductSpan
import LongTails.Proofs.Execution
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace LongTails.Proofs.InnerQuadraticProductSpan

open OracleTemplate LongTails.Setups.InnerQuadraticProductSpan
open LongTails.Algorithms.InnerQuadraticProductSpan

def extendRight {d : ℕ} (v : Vec d) : Vec (d+1) := Fin.lastCases 0 v

def extendLeft {d : ℕ} (v : Vec d) : Vec (d+1) := Fin.cases 0 v

def difference {d : ℕ} (v : Vec d) : Vec (d+1) := extendRight v - extendLeft v

def adjDifference {d : ℕ} (w : Vec (d+1)) : Vec d := fun i ↦ w i.castSucc - w i.succ

def normal {d : ℕ} (v : Vec d) : Vec d := adjDifference (difference v) + (1/2 : ℝ) • v

def residual {d : ℕ} (v : Vec d) : Vec (d+1) := difference v - rhs (d+1)

def objective {d : ℕ} (v : Vec d) : ℝ := (1/2 : ℝ)*sqNorm (residual v)+(1/4 : ℝ)*sqNorm v

lemma adjoint_identity {d : ℕ} (v : Vec d) (w : Vec (d+1)) :
    (∑ j, difference v j * w j) = ∑ i, v i * adjDifference w i := by
  simp only [difference, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun j ↦ extendRight v j * w j),
    Fin.sum_univ_succ (fun j ↦ extendLeft v j * w j)]
  simp [extendRight, extendLeft, adjDifference, mul_sub, Finset.sum_sub_distrib]

lemma difference_add {d : ℕ} (u v : Vec d) : difference (u+v) = difference u+difference v := by
  ext i
  simp only [difference, Pi.sub_apply, Pi.add_apply]
  have hr : extendRight (u+v) i = extendRight u i + extendRight v i := by
    induction i using Fin.lastCases <;> simp [extendRight]
  have hl : extendLeft (u+v) i = extendLeft u i + extendLeft v i := by
    induction i using Fin.cases <;> simp [extendLeft]
  rw [hr, hl]
  ring

lemma difference_sub {d : ℕ} (u v : Vec d) : difference (u-v) = difference u-difference v := by
  ext i
  simp only [difference, Pi.sub_apply]
  have hr : extendRight (u-v) i = extendRight u i - extendRight v i := by
    induction i using Fin.lastCases <;> simp [extendRight]
  have hl : extendLeft (u-v) i = extendLeft u i - extendLeft v i := by
    induction i using Fin.cases <;> simp [extendLeft]
  rw [hr, hl]
  ring

lemma adj_rhs (d : ℕ) : adjDifference (rhs (d+1)) = rhs d := by
  ext i
  simp [adjDifference, rhs]

def seq (d k : ℕ) : ℝ := ((4:ℝ)^(d+1)/(2:ℝ)^k-(2:ℝ)^k)/((4:ℝ)^(d+1)-1)

def solution (d : ℕ) : Vec d := fun i ↦ seq d (i.val+1)

lemma denom_pos (d : ℕ) : 0 < (4:ℝ)^(d+1)-1 := by
  have h := one_lt_pow₀ (by norm_num : (1:ℝ)<4) (by omega : d+1≠0)
  linarith
lemma seq_zero (d : ℕ) : seq d 0 = 1 := by
  unfold seq
  simp [ne_of_gt (denom_pos d)]
lemma seq_end (d : ℕ) : seq d (d+1) = 0 := by
  have hp : (4:ℝ)^(d+1) = ((2:ℝ)^(d+1))^2 := by rw [sq, ← mul_pow]; norm_num
  rw [seq, hp]
  field_simp
  ring
lemma seq_recurrence (d k : ℕ) :
    (5/2 : ℝ)*seq d (k+1)-seq d k-seq d (k+2)=0 := by
  unfold seq
  rw [show k+2=k+1+1 by omega]
  simp only [pow_succ]
  field_simp
  ring

lemma extendRight_solution {d : ℕ} (j : Fin (d+1)) :
    extendRight (solution d) j = seq d (j.val+1) := by
  induction j using Fin.lastCases with
  | last => simp [extendRight, seq_end]
  | cast i => simp [extendRight, solution]

lemma extendLeft_solution {d : ℕ} (j : Fin (d+1)) :
    extendLeft (solution d) j = seq d j.val-rhs (d+1) j := by
  induction j using Fin.cases with
  | zero => simp [extendLeft, rhs, seq_zero]
  | succ i => simp [extendLeft, solution, rhs]

lemma normal_solution (d : ℕ) : normal (solution d) = rhs d := by
  ext i
  simp only [normal, adjDifference, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    difference, Pi.sub_apply, extendRight_solution, extendLeft_solution,
    Fin.val_castSucc, Fin.val_succ, solution]
  have h := seq_recurrence d i.val
  simp only [rhs, Fin.val_succ, Fin.val_castSucc, Nat.add_eq_zero_iff, Nat.one_ne_zero,
    and_false, ite_false]
  linarith

lemma seq_bounds (d k : ℕ) (hkd : k ≤ d) :
    (3/4 : ℝ)/(2:ℝ)^k ≤ seq d k ∧ seq d k ≤ 1/(2:ℝ)^k := by
  have ht : 0 < (2:ℝ)^k := by positivity
  have ht1 : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hp : ((2:ℝ)^k)^2 = (4:ℝ)^k := by rw [sq, ← mul_pow]; norm_num
  have hC : 4*((2:ℝ)^k)^2 ≤ (4:ℝ)^(d+1) := by
    rw [hp, pow_succ]
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) hkd
    nlinarith
  constructor
  · unfold seq
    rw [le_div_iff₀ (denom_pos d)]
    apply (mul_le_mul_iff_left₀ ht).mp
    field_simp
    nlinarith
  · unfold seq
    rw [div_le_iff₀ (denom_pos d)]
    apply (mul_le_mul_iff_left₀ ht).mp
    field_simp
    nlinarith

lemma inv_power_sq (k : ℕ) : ((1:ℝ)/(2:ℝ)^k)^2 = (1/4:ℝ)^k := by
  rw [div_pow, div_pow]
  simp only [one_pow]
  congr 1
  rw [sq, ← mul_pow]
  norm_num

lemma solution_sqNorm_le_one (d : ℕ) : sqNorm (solution d) ≤ 1 := by
  have hpoint (i : Fin d) : (solution d i)^2 ≤ ((1:ℝ)/(2:ℝ)^(i.val+1))^2 := by
    obtain ⟨hl, hu⟩ := seq_bounds d (i.val+1) (by omega)
    have hp : 0 < (3/4:ℝ)/(2:ℝ)^(i.val+1) := by positivity
    unfold solution
    nlinarith
  calc
    sqNorm (solution d) ≤ ∑ i : Fin d, ((1:ℝ)/(2:ℝ)^(i.val+1))^2 :=
      Finset.sum_le_sum (fun i _ ↦ hpoint i)
    _ = (1/4:ℝ)*(∑ i ∈ Finset.range d, (1/4:ℝ)^i) := by
      simp_rw [inv_power_sq, pow_succ]
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
      ring
    _ ≤ 1 := by
      have h := geom_sum_mul_neg (1/4:ℝ) d
      have hpos : 0 ≤ (1/4:ℝ)^d := by positivity
      nlinarith

def supported (d k : ℕ) : Submodule ℝ (Vec d) where
  carrier := {v | ∀ i, k ≤ i.val → v i = 0}
  zero_mem' := by simp
  add_mem' := by intro u v hu hv i hi; simp [hu i hi, hv i hi]
  smul_mem' := by intro c v hv i hi; simp [hv i hi]

lemma supported_mono {d k l : ℕ} (h : k ≤ l) : supported d k ≤ supported d l :=
  fun _ hv i hi ↦ hv i (h.trans hi)

lemma extendRight_zero {d k : ℕ} {v : Vec d} (hv : v ∈ supported d k)
    (j : Fin (d+1)) (hj : k ≤ j.val) : extendRight v j = 0 := by
  induction j using Fin.lastCases with
  | last => simp [extendRight]
  | cast i => simpa [extendRight] using hv i hj

lemma extendLeft_zero {d k : ℕ} {v : Vec d} (hv : v ∈ supported d k)
    (j : Fin (d+1)) (hj : k+1 ≤ j.val) : extendLeft v j = 0 := by
  induction j using Fin.cases with
  | zero => simp [extendLeft]
  | succ i => simpa [extendLeft] using hv i (by simpa using hj)

lemma difference_support {d k : ℕ} {v : Vec d} (hv : v ∈ supported d k) :
    difference v ∈ supported (d+1) (k+1) := by
  intro j hj
  exact sub_eq_zero.mpr ((extendRight_zero hv j (by omega)).trans
    (extendLeft_zero hv j hj).symm)

lemma normal_support {d k : ℕ} {v : Vec d} (hv : v ∈ supported d k) :
    normal v ∈ supported d (k+1) := by
  intro i hi
  have hd := difference_support hv
  have h1 := hd i.castSucc hi
  have h2 := hd i.succ (by simpa using Nat.le_succ_of_le hi)
  have h0 := hv i (by omega)
  simp [normal, adjDifference, h1, h2, h0]

lemma sqNorm_nonneg {d : ℕ} (v : Vec d) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

lemma sqNorm_add {d : ℕ} (u v : Vec d) :
    sqNorm (u+v) = sqNorm u+2*(∑ i, u i*v i)+sqNorm v := by
  simp [sqNorm, add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

lemma residual_add {d : ℕ} (u v : Vec d) : residual (u+v) = residual u+difference v := by
  rw [residual, difference_add]
  ext i
  simp only [residual, Pi.add_apply, Pi.sub_apply]
  ring

lemma cross_identity {d : ℕ} (u v : Vec d) :
    (∑ i, v i*(normal u i-rhs d i)) =
      (∑ j, residual u j*difference v j)+(1/2 : ℝ)*(∑ i, u i*v i) := by
  have ha := adjoint_identity v (residual u)
  have hg (i : Fin d) : adjDifference (residual u) i+(1/2:ℝ)*u i =
      normal u i-rhs d i := by
    have h := congrFun (adj_rhs d) i
    simp only [adjDifference] at h
    simp only [adjDifference, residual, Pi.sub_apply, normal, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith
  simp_rw [mul_comm (residual u _) (difference v _)]
  rw [ha, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hg]
  ring

lemma objective_add {d : ℕ} (u v : Vec d) :
    objective (u+v)-objective u = (∑ i, v i*(normal u i-rhs d i))+
      (1/2:ℝ)*sqNorm (difference v)+(1/4:ℝ)*sqNorm v := by
  rw [cross_identity]
  simp only [objective, residual_add, sqNorm_add]
  ring

lemma objective_gap (d : ℕ) (v : Vec d) :
    objective v-objective (solution d) =
      (1/2:ℝ)*sqNorm (difference (v-solution d))+(1/4:ℝ)*sqNorm (v-solution d) := by
  have h := objective_add (solution d) (v-solution d)
  rw [normal_solution] at h
  simp only [sub_self, mul_zero, Finset.sum_const_zero, zero_add] at h
  have hv : solution d+(v-solution d) = v := by ext i; simp
  rwa [hv] at h

lemma solution_minimizes (d : ℕ) (v : Vec d) : objective (solution d) ≤ objective v := by
  have h := objective_gap d v
  linarith [sqNorm_nonneg (difference (v-solution d)), sqNorm_nonneg (v-solution d)]

lemma objective_gap_lower (d : ℕ) (v : Vec d) :
    (1/4:ℝ)*sqNorm (v-solution d) ≤ objective v-objective (solution d) := by
  rw [objective_gap]
  linarith [sqNorm_nonneg (difference (v-solution d))]

lemma sqNorm_extendRight {d : ℕ} (v : Vec d) : sqNorm (extendRight v) = sqNorm v := by
  rw [sqNorm, Fin.sum_univ_castSucc]
  simp [extendRight, sqNorm]

lemma sqNorm_extendLeft {d : ℕ} (v : Vec d) : sqNorm (extendLeft v) = sqNorm v := by
  rw [sqNorm, Fin.sum_univ_succ]
  simp [extendLeft, sqNorm]

lemma difference_sqNorm_bound {d : ℕ} (v : Vec d) : sqNorm (difference v) ≤ 4*sqNorm v := by
  calc
    sqNorm (difference v) ≤ ∑ j, (2*(extendRight v j)^2+2*(extendLeft v j)^2) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [difference, Pi.sub_apply]
      nlinarith [sq_nonneg (extendRight v j+extendLeft v j)]
    _ = 4*sqNorm v := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      change 2*sqNorm (extendRight v)+2*sqNorm (extendLeft v) = 4*sqNorm v
      rw [sqNorm_extendRight, sqNorm_extendLeft]
      ring

lemma difference_smul {d : ℕ} (c : ℝ) (v : Vec d) :
    difference (c • v) = c • difference v := by
  ext i
  simp only [difference, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hr : extendRight (c • v) i = c*extendRight v i := by
    induction i using Fin.lastCases <;> simp [extendRight]
  have hl : extendLeft (c • v) i = c*extendLeft v i := by
    induction i using Fin.cases <;> simp [extendLeft]
  rw [hr, hl]
  ring

def differenceLinear (d : ℕ) : Vec d →ₗ[ℝ] Vec (d+1) where
  toFun := difference
  map_add' := difference_add
  map_smul' := difference_smul

def adjDifferenceLinear (d : ℕ) : Vec (d+1) →ₗ[ℝ] Vec d where
  toFun := adjDifference
  map_add' := by intro u v; ext i; simp [adjDifference]; ring
  map_smul' := by intro c v; ext i; simp [adjDifference]; ring

def hardInstance (d : ℕ) : Instance d where
  forward := differenceLinear d
  adjoint := adjDifferenceLinear d
  residual := -rhs (d+1)
  solution := solution d

def hardOracle (d : ℕ) : Oracle (Vec d) (Vec d) where
  answer _ query _ := normal query.2

lemma hard_admissible (p : Params) : spec.admissible p (hardInstance p.dimension)
    (hardOracle p.dimension) := by
  refine ⟨adjoint_identity, ?_, normal_solution p.dimension, difference_sqNorm_bound, ?_⟩
  · change (adjDifferenceLinear p.dimension) (-rhs (p.dimension+1)) = -rhs p.dimension
    rw [map_neg]
    exact congrArg Neg.neg (adj_rhs p.dimension)
  · intro k x seed
    rfl

lemma hard_model_matches (d : ℕ) (v : Vec d) :
    modelObjective (hardInstance d) v = objective v := by
  have h : -rhs (d+1)+difference v = residual v := by
    ext i
    simp [residual]
    ring
  change (1/2:ℝ)*sqNorm (-rhs (d+1)+difference v)+(1/4:ℝ)*sqNorm v = _
  rw [h]
  rfl

lemma hard_residual_sqNorm (d : ℕ) : sqNorm (hardInstance d).residual = 1 := by
  change (∑ i : Fin (d+1), (-rhs (d+1) i)^2) = 1
  simp [rhs]

lemma hard_model_minimizes (d : ℕ) (v : Vec d) :
    modelObjective (hardInstance d) (solution d) ≤ modelObjective (hardInstance d) v := by
  simpa only [hard_model_matches] using solution_minimizes d v

lemma powerMethod_allowed (d : ℕ) : SpanAlgorithm d (powerMethod d) := by
  refine ⟨fun v ↦ Submodule.span ℝ {v}, fun _ ↦ le_rfl, ?_, ?_, ?_⟩
  · intro v
    exact Submodule.subset_span (Set.mem_singleton v)
  · intro v
    exact Submodule.subset_span (Set.mem_singleton v)
  · intro state reply
    exact le_sup_right

lemma rhs_supported (d : ℕ) : rhs d ∈ supported d 1 := by
  intro i hi
  simp only [rhs]
  have h : i.val ≠ 0 := by omega
  simp [h]

lemma span_rhs_supported (d : ℕ) : Submodule.span ℝ {rhs d} ≤ supported d 1 := by
  apply Submodule.span_le.mpr
  intro v hv
  rw [Set.mem_singleton_iff] at hv
  subst v
  exact rhs_supported d

lemma execute_supported (d : ℕ) (A : Algorithm (Vec d) (Vec d) (Vec d))
    (hA : SpanAlgorithm d A) (K : ℕ) (seed : A.Seed)
    (oracleSeed : (k : ℕ) → (hardOracle d).Seed k) :
    execute (hardOracle d) A (fun _ ↦ K) seed oracleSeed ∈ supported d (K+1) := by
  rcases hA with ⟨memory, hinitial, hquery, houtput, hupdate⟩
  erw [execute_indexed_of_answer _ _ _ _ _ (fun _ q ↦ (hardOracle d).answer [] q ()) (by intros; rfl)]
  let step := fun sc : A.State × ℕ ↦
    (A.update sc.1 ((hardOracle d).answer [] (A.query sc.1) (oracleSeed sc.2)), sc.2+1)
  have hm : ∀ n, memory ((step^[n]) (A.initial seed, 0)).1 ≤ supported d (n+1) := by
    intro n
    induction n with
    | zero => exact (hinitial seed).trans (span_rhs_supported d)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      apply (hupdate _ _).trans
      apply sup_le
      · exact ih.trans (supported_mono (by omega))
      · apply Submodule.span_le.mpr
        intro v hv
        rw [Set.mem_singleton_iff] at hv
        subst v
        exact normal_support (ih (hquery _))
  exact hm K (houtput _)

lemma coordinate_sq_le_sqNorm {d : ℕ} (v : Vec d) (i : Fin d) : v i^2 ≤ sqNorm v :=
  Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

lemma finite_product_error (d K : ℕ) (hD : K+2 ≤ d) (v : Vec d)
    (hv : v ∈ supported d (K+1)) :
    ((3/4:ℝ)/(2:ℝ)^(K+2))^2 ≤ sqNorm (v-solution d) := by
  let i : Fin d := ⟨K+1, by omega⟩
  have hv0 : v i = 0 := hv i (by simp [i])
  have hs := (seq_bounds d (K+2) hD).1
  have hp : 0 < (3/4:ℝ)/(2:ℝ)^(K+2) := by positivity
  have he := coordinate_sq_le_sqNorm (v-solution d) i
  simp only [Pi.sub_apply, hv0, zero_sub, neg_sq, solution] at he
  change seq d (K+2)^2 ≤ sqNorm (v-solution d) at he
  nlinarith

lemma sqNorm_euclidean {d : ℕ} (v : Vec d) :
    sqNorm v = ‖WithLp.toLp 2 v‖^2 :=
  (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)).symm

lemma normal_energy {d : ℕ} (v : Vec d) :
    (∑ i, v i*normal v i) = sqNorm (difference v)+(1/2:ℝ)*sqNorm v := by
  have h := adjoint_identity v (difference v)
  simp only [← sq] at h
  simp only [normal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  rw [← h]
  unfold sqNorm
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma normal_energy_bounds {d : ℕ} (v : Vec d) :
    (1/2:ℝ)*sqNorm v ≤ (∑ i, v i*normal v i) ∧
    (∑ i, v i*normal v i) ≤ (9/2:ℝ)*sqNorm v := by
  rw [normal_energy]
  constructor
  · linarith [sqNorm_nonneg (difference v)]
  · linarith [difference_sqNorm_bound v]

lemma solution_unique (d : ℕ) (v : Vec d) (hv : objective v ≤ objective (solution d)) :
    v = solution d := by
  have hl := objective_gap_lower d v
  have hn := sqNorm_nonneg (v-solution d)
  have hz : sqNorm (v-solution d) = 0 := by linarith
  ext i
  have hi := coordinate_sq_le_sqNorm (v-solution d) i
  simp only [Pi.sub_apply, hz] at hi
  nlinarith [sq_nonneg (v i-solution d i)]

lemma hard_model_unique (d : ℕ) (v : Vec d)
    (hv : modelObjective (hardInstance d) v ≤ modelObjective (hardInstance d) (solution d)) :
    v = solution d := by
  apply solution_unique d v
  simpa only [hard_model_matches] using hv

lemma small_budget_failure (p : Params) (hp : spec.valid p) (K : ℕ)
    (hD : K+2 ≤ p.dimension) (hε : p.accuracy < (3/4:ℝ)/(2:ℝ)^(K+2))
    (A : Algorithm (Vec p.dimension) (Vec p.dimension) (Vec p.dimension))
    (ha : spec.allowedAlgorithm p A) :
    ¬ spec.successful p (hardInstance p.dimension)
      (fun seed : A.Seed × ((k : ℕ) → (hardOracle p.dimension).Seed k) ↦
        execute (hardOracle p.dimension) A (fun _ ↦ K) seed.1 seed.2)
      ⟨(A.law : Measure _).prod ((hardOracle p.dimension).law : Measure _), inferInstance⟩ := by
  intro hs
  change ∀ᵐ ω ∂((A.law : Measure _).prod ((hardOracle p.dimension).law : Measure _)),
    sqNorm (execute (hardOracle p.dimension) A (fun _ ↦ K) ω.1 ω.2-solution p.dimension) ≤
      p.accuracy^2*sqNorm (solution p.dimension) at hs
  obtain ⟨ω, hω⟩ := hs.exists
  have he := finite_product_error p.dimension K hD _
    (execute_supported p.dimension A ha K ω.1 ω.2)
  have hnorm := solution_sqNorm_le_one p.dimension
  have htol := hp.2.1
  have hbound := mul_le_mul_of_nonneg_left hnorm (sq_nonneg p.accuracy)
  have hpositive : 0 < (3/4:ℝ)/(2:ℝ)^(K+2) := by positivity
  nlinarith

lemma fixed_no_small_budget (p : Params) (hp : spec.valid p) (K : ℕ)
    (hD : K+2 ≤ p.dimension) (hε : p.accuracy < (3/4:ℝ)/(2:ℝ)^(K+2)) :
    LowerBound (fixedSpec p) (fun _ _ ↦ K) := by
  rintro ⟨make, correct, allowed⟩
  exact small_budget_failure p hp K hD hε (make p) (allowed () hp)
    (correct () hp (hardInstance p.dimension) (hardOracle p.dimension) (hard_admissible p))

lemma fixed_complexity_lower (p : Params) (hp : spec.valid p) (K : ℕ)
    (hD : K+2 ≤ p.dimension) (hε : p.accuracy < (3/4:ℝ)/(2:ℝ)^(K+2)) :
    ((K+1:ℕ):ℕ∞) ≤ Complexity (fixedSpec p) := by
  apply complexity_ge
  intro n hn
  apply fixed_no_small_budget p hp n (by omega)
  have hpow : (2:ℝ)^(n+2) ≤ (2:ℝ)^(K+2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hfrac : (3/4:ℝ)/(2:ℝ)^(K+2) ≤ (3/4:ℝ)/(2:ℝ)^(n+2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
  exact hε.trans_le hfrac

end LongTails.Proofs.InnerQuadraticProductSpan

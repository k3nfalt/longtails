import LongTails.Proofs.OracleLowerBounds
import LongTails.Setups.InnerQuadraticProductSpanConditioned
import LongTails.Proofs.InnerQuadraticProductSpan
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace LongTails.Proofs.InnerQuadraticProductSpanConditioned

open OracleTemplate
open LongTails.Setups.InnerQuadraticProductSpan (Vec Instance SpanAlgorithm sqNorm rhs)
open LongTails.Setups.InnerQuadraticProductSpanConditioned
open LongTails.Proofs.InnerQuadraticProductSpan

def normalQ {d : ℕ} (q : ℝ) (v : Vec d) : Vec d :=
  adjDifference (difference v)+damping q • v

def seqQ (d : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  (q^k-q^(2*(d+1))/q^k)/(1-q^(2*(d+1)))

def solutionQ (d : ℕ) (q : ℝ) : Vec d := fun i ↦ seqQ d q (i.val+1)

lemma damping_pos {q : ℝ} (hq : 0 < q ∧ q < 1) : 0 < damping q := by
  unfold damping
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hq.2)) hq.1

lemma damping_identity {q : ℝ} (hq : q ≠ 0) : 2+damping q = q+1/q := by
  unfold damping
  field_simp
  ring

lemma denominator_pos (d : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1) :
    0 < 1-q^(2*(d+1)) := by
  have h := pow_lt_one₀ hq.1.le hq.2 (by omega : 2*(d+1) ≠ 0)
  linarith

lemma seqQ_zero (d : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1) : seqQ d q 0 = 1 := by
  simp [seqQ, ne_of_gt (denominator_pos d hq)]

lemma seqQ_end (d : ℕ) (q : ℝ) : seqQ d q (d+1) = 0 := by
  have h : q^(2*(d+1)) = (q^(d+1))^2 := by rw [← pow_mul]; congr 1; omega
  rw [seqQ, h]
  field_simp
  ring

lemma seqQ_recurrence (d k : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1) :
    (2+damping q)*seqQ d q (k+1)-seqQ d q k-seqQ d q (k+2) = 0 := by
  rw [damping_identity (ne_of_gt hq.1)]
  unfold seqQ
  rw [show k+2=k+1+1 by omega]
  simp only [pow_succ]
  field_simp [ne_of_gt hq.1, pow_ne_zero k (ne_of_gt hq.1),
    ne_of_gt (denominator_pos d hq)]
  ring

lemma extendRight_solutionQ {d : ℕ} {q : ℝ}
    (j : Fin (d+1)) : extendRight (solutionQ d q) j = seqQ d q (j.val+1) := by
  induction j using Fin.lastCases with
  | last => simp [extendRight, seqQ_end d q]
  | cast i => simp [extendRight, solutionQ]

lemma extendLeft_solutionQ {d : ℕ} {q : ℝ} (hq : 0 < q ∧ q < 1)
    (j : Fin (d+1)) : extendLeft (solutionQ d q) j = seqQ d q j.val-rhs (d+1) j := by
  induction j using Fin.cases with
  | zero => simp [extendLeft, rhs, seqQ_zero d hq]
  | succ i => simp [extendLeft, solutionQ, rhs]

lemma normalQ_solution (d : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1) :
    normalQ q (solutionQ d q) = rhs d := by
  ext i
  simp only [normalQ, adjDifference, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    difference, Pi.sub_apply, extendRight_solutionQ, extendLeft_solutionQ hq,
    Fin.val_castSucc, Fin.val_succ, solutionQ]
  have h := seqQ_recurrence d i.val hq
  simp only [rhs, Fin.val_succ, Fin.val_castSucc, Nat.add_eq_zero_iff, Nat.one_ne_zero,
    and_false, ite_false]
  nlinarith

lemma seqQ_nonneg (d k : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1) (hk : k ≤ d+1) :
    0 ≤ seqQ d q k := by
  have hqk : 0 < q^k := pow_pos hq.1 k
  have hpow : q^(2*(d+1)) ≤ (q^k)^2 := by
    rw [← pow_mul]
    apply pow_le_pow_of_le_one hq.1.le hq.2.le
    omega
  apply div_nonneg _ (denominator_pos d hq).le
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hqk).mpr
  nlinarith

lemma seqQ_upper (d k : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1) :
    seqQ d q k ≤ q^k := by
  have hqk : 0 < q^k := pow_pos hq.1 k
  have hk1 : q^k ≤ 1 := pow_le_one₀ hq.1.le hq.2.le
  have hC : 0 ≤ q^(2*(d+1)) := pow_nonneg hq.1.le _
  apply (div_le_iff₀ (denominator_pos d hq)).mpr
  apply (mul_le_mul_iff_right₀ hqk).mp
  field_simp
  nlinarith [mul_nonneg hC (show 0 ≤ 1-(q^k)^2 by nlinarith)]

lemma seqQ_lower (d k T : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1)
    (hk : k+T ≤ d+1) (hT : q^(2*T) ≤ 1/2) :
    (1/2:ℝ)*q^k ≤ seqQ d q k := by
  have hqk : 0 < q^k := pow_pos hq.1 k
  have hC : 0 ≤ q^(2*(d+1)) := pow_nonneg hq.1.le _
  have hpow : q^(2*(d+1)) ≤ (q^k)^2*q^(2*T) := by
    rw [← pow_mul, ← pow_add]
    apply pow_le_pow_of_le_one hq.1.le hq.2.le
    omega
  have hhalf : q^(2*(d+1)) ≤ (q^k)^2/2 := by
    have := mul_le_mul_of_nonneg_left hT (sq_nonneg (q^k))
    nlinarith
  apply (le_div_iff₀ (denominator_pos d hq)).mpr
  apply (mul_le_mul_iff_right₀ hqk).mp
  field_simp
  nlinarith [mul_nonneg hC (sq_nonneg (q^k))]

lemma one_sub_sq_pos {q : ℝ} (hq : 0 < q ∧ q < 1) : 0 < 1-q^2 := by
  nlinarith

lemma pow_sq_comm (q : ℝ) (k : ℕ) : (q^k)^2 = (q^2)^k := by
  rw [← pow_mul, ← pow_mul]
  congr 1
  omega

lemma solutionQ_sqNorm_bound (d : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1) :
    sqNorm (solutionQ d q) ≤ q^2/(1-q^2) := by
  have hpoint (i : Fin d) : (solutionQ d q i)^2 ≤ (q^(i.val+1))^2 := by
    have hl := seqQ_nonneg d (i.val+1) hq (by omega)
    have hu := seqQ_upper d (i.val+1) hq
    have hpow := pow_nonneg hq.1.le (i.val+1)
    unfold solutionQ
    nlinarith
  calc
    sqNorm (solutionQ d q) ≤ ∑ i : Fin d, (q^(i.val+1))^2 :=
      Finset.sum_le_sum (fun i _ ↦ hpoint i)
    _ = q^2*(∑ i ∈ Finset.range d, (q^2)^i) := by
      simp_rw [pow_sq_comm, pow_succ]
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
      ring
    _ ≤ q^2/(1-q^2) := by
      apply (le_div_iff₀ (one_sub_sq_pos hq)).mpr
      rw [mul_assoc, geom_sum_mul_neg]
      nlinarith [mul_nonneg (sq_nonneg q) (pow_nonneg (sq_nonneg q) d)]

lemma block_error (d K T : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1)
    (hD : K+1+2*T ≤ d) (hT : q^(2*T) ≤ 1/2) (v : Vec d)
    (hv : v ∈ supported d (K+1)) :
    (∑ j : Fin T, ((1/2:ℝ)*q^(K+2+j.val))^2) ≤ sqNorm (v-solutionQ d q) := by
  let e : Fin T → Fin d := fun j ↦ ⟨K+1+j.val, by omega⟩
  apply Finset.sum_le_sum_of_injOn e
  · intro i _ j _ hij
    apply Fin.ext
    have := congrArg Fin.val hij
    simp only [e] at this
    omega
  · exact Finset.subset_univ _
  · intro j _
    have hv0 : v (e j) = 0 := hv (e j) (by simp [e])
    have hs := seqQ_lower d (K+2+j.val) T hq (by omega) hT
    have hp : 0 ≤ (1/2:ℝ)*q^(K+2+j.val) :=
      mul_nonneg (by norm_num) (pow_nonneg hq.1.le _)
    simp only [Pi.sub_apply, hv0, zero_sub, neg_sq, solutionQ]
    change ((1/2:ℝ)*q^(K+2+j.val))^2 ≤ seqQ d q (K+1+j.val+1)^2
    rw [show K+1+j.val+1=K+2+j.val by omega]
    nlinarith
  · intro i _ _
    exact sq_nonneg _

lemma block_sum (K T : ℕ) (q : ℝ) :
    (∑ j : Fin T, ((1/2:ℝ)*q^(K+2+j.val))^2) =
      (1/4:ℝ)*(q^(K+2))^2*(∑ j ∈ Finset.range T, (q^2)^j) := by
  simp_rw [pow_add, mul_pow, pow_sq_comm]
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma tail_error (d K T : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1)
    (hD : K+1+2*T ≤ d) (hT : q^(2*T) ≤ 1/2) (v : Vec d)
    (hv : v ∈ supported d (K+1)) :
    (q^(K+2))^2/(8*(1-q^2)) ≤ sqNorm (v-solutionQ d q) := by
  have hb := block_error d K T hq hD hT v hv
  rw [block_sum] at hb
  have hgeom := geom_sum_mul_neg (q^2) T
  have ht : (q^2)^T ≤ 1/2 := by simpa only [← pow_mul] using hT
  have hden := one_sub_sq_pos hq
  apply (div_le_iff₀ (by positivity : 0 < 8*(1-q^2))).mpr
  have hprod := mul_le_mul_of_nonneg_right hb hden.le
  have hS : 1/2 ≤ (∑ j ∈ Finset.range T, (q^2)^j)*(1-q^2) := by linarith
  have := mul_le_mul_of_nonneg_left hS (sq_nonneg (q^(K+2)))
  nlinarith

def objectiveQ {d : ℕ} (q : ℝ) (v : Vec d) : ℝ :=
  (1/2:ℝ)*sqNorm (residual v)+(damping q/2)*sqNorm v

lemma cross_identityQ {d : ℕ} (q : ℝ) (u v : Vec d) :
    (∑ i, v i*(normalQ q u i-rhs d i)) =
      (∑ j, residual u j*difference v j)+damping q*(∑ i, u i*v i) := by
  have ha := adjoint_identity v (residual u)
  have hg (i : Fin d) : adjDifference (residual u) i+damping q*u i =
      normalQ q u i-rhs d i := by
    have h := congrFun (adj_rhs d) i
    simp only [adjDifference] at h
    simp only [adjDifference, LongTails.Proofs.InnerQuadraticProductSpan.residual,
      Pi.sub_apply, normalQ, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith
  simp_rw [mul_comm (residual u _) (difference v _)]
  rw [ha, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hg]
  ring

lemma objectiveQ_add {d : ℕ} (q : ℝ) (u v : Vec d) :
    objectiveQ q (u+v)-objectiveQ q u = (∑ i, v i*(normalQ q u i-rhs d i))+
      (1/2:ℝ)*sqNorm (difference v)+(damping q/2)*sqNorm v := by
  rw [cross_identityQ]
  simp only [objectiveQ, residual_add, sqNorm_add]
  ring

lemma objectiveQ_gap (d : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1) (v : Vec d) :
    objectiveQ q v-objectiveQ q (solutionQ d q) =
      (1/2:ℝ)*sqNorm (difference (v-solutionQ d q))+
        (damping q/2)*sqNorm (v-solutionQ d q) := by
  have h := objectiveQ_add q (solutionQ d q) (v-solutionQ d q)
  rw [normalQ_solution d hq] at h
  simp only [sub_self, mul_zero, Finset.sum_const_zero, zero_add] at h
  have hv : solutionQ d q+(v-solutionQ d q) = v := by ext i; simp
  rwa [hv] at h

lemma solutionQ_minimizes (d : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1) (v : Vec d) :
    objectiveQ q (solutionQ d q) ≤ objectiveQ q v := by
  have h := objectiveQ_gap d hq v
  have hp := mul_nonneg (div_nonneg (damping_pos hq).le (by norm_num : (0:ℝ) ≤ 2))
    (sqNorm_nonneg (v-solutionQ d q))
  linarith [sqNorm_nonneg (difference (v-solutionQ d q))]

lemma solutionQ_unique (d : ℕ) {q : ℝ} (hq : 0 < q ∧ q < 1) (v : Vec d)
    (hv : objectiveQ q v ≤ objectiveQ q (solutionQ d q)) : v = solutionQ d q := by
  have hl := objectiveQ_gap d hq v
  have hn := sqNorm_nonneg (v-solutionQ d q)
  have hp := damping_pos hq
  have hz : sqNorm (v-solutionQ d q) = 0 := by
    have ha := sqNorm_nonneg (difference (v-solutionQ d q))
    nlinarith
  ext i
  have hi := coordinate_sq_le_sqNorm (v-solutionQ d q) i
  simp only [Pi.sub_apply, hz] at hi
  nlinarith [sq_nonneg (v i-solutionQ d q i)]

lemma normalQ_support {d k : ℕ} (q : ℝ) {v : Vec d} (hv : v ∈ supported d k) :
    normalQ q v ∈ supported d (k+1) := by
  intro i hi
  have hd := difference_support hv
  have h1 := hd i.castSucc hi
  have h2 := hd i.succ (by simpa using Nat.le_succ_of_le hi)
  have h0 := hv i (by omega)
  simp [normalQ, adjDifference, h1, h2, h0]

def hardInstanceQ (d : ℕ) (q : ℝ) : Instance d where
  forward := differenceLinear d
  adjoint := adjDifferenceLinear d
  residual := -rhs (d+1)
  solution := solutionQ d q

def hardOracleQ (d : ℕ) (q : ℝ) : Oracle (Vec d) (Vec d) where
  answer _ query _ := normalQ q query.2

lemma hard_admissibleQ (p : Params) (hp : spec.valid p) :
    spec.admissible p (hardInstanceQ p.dimension p.q) (hardOracleQ p.dimension p.q) := by
  refine ⟨adjoint_identity, ?_, normalQ_solution p.dimension hp.2.2.2,
    difference_sqNorm_bound, ?_⟩
  · change (adjDifferenceLinear p.dimension) (-rhs (p.dimension+1)) = -rhs p.dimension
    rw [map_neg]
    exact congrArg Neg.neg (adj_rhs p.dimension)
  · intro k x seed
    rfl

lemma hard_model_matchesQ (d : ℕ) (q : ℝ) (v : Vec d) :
    modelObjective q (hardInstanceQ d q) v = objectiveQ q v := by
  have h : -rhs (d+1)+difference v = residual v := by
    ext i
    simp [LongTails.Proofs.InnerQuadraticProductSpan.residual]
    ring
  change (1/2:ℝ)*sqNorm (-rhs (d+1)+difference v)+(damping q/2)*sqNorm v = _
  rw [h]
  rfl

lemma execute_supportedQ (d : ℕ) (q : ℝ) (A : Algorithm (Vec d) (Vec d) (Vec d))
    (hA : SpanAlgorithm d A) (K : ℕ) (seed : A.Seed)
    (oracleSeed : (k : ℕ) → (hardOracleQ d q).Seed k) :
    execute (hardOracleQ d q) A (fun _ ↦ K) seed oracleSeed ∈ supported d (K+1) := by
  rcases hA with ⟨memory, hinitial, hquery, houtput, hupdate⟩
  erw [execute_indexed_of_answer _ _ _ _ _
    (fun _ query ↦ (hardOracleQ d q).answer [] query ()) (by intros; rfl)]
  let step := fun sc : A.State × ℕ ↦
    (A.update sc.1 ((hardOracleQ d q).answer [] (A.query sc.1) (oracleSeed sc.2)), sc.2+1)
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
        exact normalQ_support q (ih (hquery _))
  exact hm K (houtput _)

lemma small_budget_failureQ (p : Params) (hp : spec.valid p) (K T : ℕ)
    (hD : K+1+2*T ≤ p.dimension) (hT : p.q^(2*T) ≤ 1/2)
    (hε : p.accuracy < p.q^(K+1)/4)
    (A : Algorithm (Vec p.dimension) (Vec p.dimension) (Vec p.dimension))
    (ha : spec.allowedAlgorithm p A) :
    ¬ spec.successful p (hardInstanceQ p.dimension p.q)
      (fun seed : A.Seed × ((k : ℕ) → (hardOracleQ p.dimension p.q).Seed k) ↦
        execute (hardOracleQ p.dimension p.q) A (fun _ ↦ K) seed.1 seed.2)
      ⟨(A.law : Measure _).prod ((hardOracleQ p.dimension p.q).law : Measure _), inferInstance⟩ := by
  intro hs
  change ∀ᵐ ω ∂((A.law : Measure _).prod ((hardOracleQ p.dimension p.q).law : Measure _)),
    sqNorm (execute (hardOracleQ p.dimension p.q) A (fun _ ↦ K) ω.1 ω.2-
      solutionQ p.dimension p.q) ≤ p.accuracy^2*sqNorm (solutionQ p.dimension p.q) at hs
  obtain ⟨ω, hω⟩ := hs.exists
  have hq := hp.2.2.2
  have he := tail_error p.dimension K T hq hD hT _
    (execute_supportedQ p.dimension p.q A ha K ω.1 ω.2)
  have hnorm := solutionQ_sqNorm_bound p.dimension hq
  have htol := hp.2.1
  have hbound := mul_le_mul_of_nonneg_left hnorm (sq_nonneg p.accuracy)
  have ht := he.trans (hω.trans hbound)
  have hden := one_sub_sq_pos hq
  have hq2 : 0 < p.q^2 := sq_pos_of_pos hq.1
  have hpow : 0 < p.q^(K+1) := pow_pos hq.1 _
  have hpowsucc : p.q^(K+2) = p.q^(K+1)*p.q := by
    rw [show K+2=K+1+1 by omega, pow_succ p.q (K+1)]
  rw [hpowsucc] at ht
  have hscaled := (div_le_iff₀ (show 0 < 8*(1-p.q^2) by positivity)).mp ht
  have hcancel : p.accuracy^2*(p.q^2/(1-p.q^2))*(8*(1-p.q^2)) =
      8*p.accuracy^2*p.q^2 := by field_simp
  rw [hcancel] at hscaled
  have hsq : (p.q^(K+1))^2 ≤ 8*p.accuracy^2 := by
    apply (mul_le_mul_iff_right₀ hq2).mp
    nlinarith [hscaled]
  nlinarith

lemma fixed_no_small_budgetQ (p : Params) (hp : spec.valid p) (K T : ℕ)
    (hD : K+1+2*T ≤ p.dimension) (hT : p.q^(2*T) ≤ 1/2)
    (hε : p.accuracy < p.q^(K+1)/4) :
    LowerBound (fixedSpec p) (fun _ _ ↦ K) := by
  rintro ⟨make, correct, allowed⟩
  exact small_budget_failureQ p hp K T hD hT hε (make p) (allowed () hp)
    (correct () hp (hardInstanceQ p.dimension p.q) (hardOracleQ p.dimension p.q) (hard_admissibleQ p hp))

lemma fixed_complexity_lowerQ (p : Params) (hp : spec.valid p) (K T : ℕ)
    (hD : K+1+2*T ≤ p.dimension) (hT : p.q^(2*T) ≤ 1/2)
    (hε : p.accuracy < p.q^(K+1)/4) :
    ((K+1:ℕ):ℕ∞) ≤ Complexity (fixedSpec p) := by
  apply complexity_ge
  intro n hn
  apply fixed_no_small_budgetQ p hp n T (by omega) hT
  have hpow : p.q^(K+1) ≤ p.q^(n+1) :=
    pow_le_pow_of_le_one hp.2.2.2.1.le hp.2.2.2.2.le (by omega)
  exact hε.trans_le (div_le_div_of_nonneg_right hpow (by norm_num))

lemma spectralRoot_pos {q : ℝ} (hq : 0 < q ∧ q < 1) : 0 < spectralRoot q := by
  exact div_pos (by linarith) (by linarith)

lemma spectralRatio_eq {q : ℝ} (hq : 0 < q ∧ q < 1) :
    spectralRatio q = (spectralRoot q)^2 := by
  unfold spectralRatio spectralRoot damping
  field_simp [ne_of_gt hq.1, ne_of_gt (show 0 < 1-q by linarith)]
  ring

lemma sqrt_spectralRatio {q : ℝ} (hq : 0 < q ∧ q < 1) :
    Real.sqrt (spectralRatio q) = spectralRoot q := by
  rw [spectralRatio_eq hq, Real.sqrt_sq_eq_abs, abs_of_pos (spectralRoot_pos hq)]

lemma normalQ_energy {d : ℕ} (q : ℝ) (v : Vec d) :
    (∑ i, v i*normalQ q v i) = sqNorm (difference v)+damping q*sqNorm v := by
  have h := adjoint_identity v (difference v)
  simp only [← sq] at h
  simp only [normalQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  rw [← h]
  unfold sqNorm
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma normalQ_energy_bounds {d : ℕ} (q : ℝ) (v : Vec d) :
    damping q*sqNorm v ≤ (∑ i, v i*normalQ q v i) ∧
    (∑ i, v i*normalQ q v i) ≤ (4+damping q)*sqNorm v := by
  rw [normalQ_energy]
  constructor
  · linarith [sqNorm_nonneg (difference v)]
  · nlinarith [difference_sqNorm_bound v]

lemma log_rate_bound {q : ℝ} (hq : 0 < q ∧ q < 1) (hthird : 1/3 ≤ q) :
    -Real.log q ≤ 4/spectralRoot q := by
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hq.1)
  rw [Real.log_inv] at hlog
  have hs := spectralRoot_pos hq
  apply (le_div_iff₀ hs).mpr
  have hm := mul_le_mul_of_nonneg_right hlog hs.le
  have hid : (q⁻¹-1)*spectralRoot q = (1+q)/q := by
    unfold spectralRoot
    field_simp [ne_of_gt hq.1, ne_of_gt (show 0 < 1-q by linarith)]
  rw [hid] at hm
  have hr : (1+q)/q ≤ 4 := by
    apply (div_le_iff₀ hq.1).mpr
    linarith
  exact hm.trans hr

lemma power_accuracy_of_log_budget {q η : ℝ} (hq : 0 < q ∧ q < 1)
    (hthird : 1/3 ≤ q) (hη : 0 < η) (K : ℕ)
    (hK : (K+1:ℝ) < Real.sqrt (spectralRatio q)/4*Real.log (1/(4*η))) :
    η < q^(K+1)/4 := by
  rw [sqrt_spectralRatio hq, one_div, Real.log_inv] at hK
  have hs := spectralRoot_pos hq
  have hb := log_rate_bound hq hthird
  have hn : 0 ≤ (K+1:ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hb hn
  have hlog : Real.log (4*η) < (K+1:ℝ)*Real.log q := by
    have hscaled : (K+1:ℝ)*4/spectralRoot q < -Real.log (4*η) := by
      apply (div_lt_iff₀ hs).mpr
      nlinarith [hK]
    simp only [div_eq_mul_inv] at hm hscaled
    nlinarith [hm]
  have hp : 4*η < q^(K+1) := by
    apply (Real.log_lt_log_iff (by positivity) (pow_pos hq.1 _)).mp
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using hlog
  linarith

lemma block_length_exists {q : ℝ} (hq : 0 < q ∧ q < 1) :
    ∃ T : ℕ, q^(2*T) ≤ 1/2 := by
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2)
    (show q^2 < 1 by nlinarith)
  exact ⟨T, by simpa only [← pow_mul] using hT.le⟩

lemma powerMethod_allowedQ (p : Params) :
    spec.allowedAlgorithm p
      (LongTails.Algorithms.InnerQuadraticProductSpan.powerMethod p.dimension) :=
  powerMethod_allowed p.dimension

lemma fixed_sqrt_complexity_lowerQ (p : Params) (hp : spec.valid p) (K T : ℕ)
    (hD : K+1+2*T ≤ p.dimension) (hT : p.q^(2*T) ≤ 1/2) (hthird : 1/3 ≤ p.q)
    (hK : (K+1:ℝ) < Real.sqrt (spectralRatio p.q)/4*Real.log (1/(4*p.accuracy))) :
    ((K+1:ℕ):ℕ∞) ≤ Complexity (fixedSpec p) := by
  apply fixed_complexity_lowerQ p hp K T hD hT
  exact power_accuracy_of_log_budget hp.2.2.2 hthird hp.2.1 K hK

lemma exists_dimension_lowerQ {q η : ℝ} (hq : 0 < q ∧ q < 1)
    (hthird : 1/3 ≤ q) (hη : 0 < η ∧ η < 1) (K : ℕ)
    (hK : (K+1:ℝ) < Real.sqrt (spectralRatio q)/4*Real.log (1/(4*η))) :
    ∃ d : ℕ, spec.valid ⟨d, η, q⟩ ∧
      ((K+1:ℕ):ℕ∞) ≤ Complexity (fixedSpec ⟨d, η, q⟩) := by
  obtain ⟨T, hT⟩ := block_length_exists hq
  have hp : spec.valid ⟨K+1+2*T, η, q⟩ :=
    ⟨by change 0 < K+1+2*T; omega, hη.1, hη.2, hq⟩
  exact ⟨K+1+2*T, hp, fixed_sqrt_complexity_lowerQ _ hp K T le_rfl hT hthird hK⟩

lemma qFromCondition_valid {κ : ℝ} (hκ : 4 ≤ κ) :
    (0 < qFromCondition κ ∧ qFromCondition κ < 1) ∧ 1/3 ≤ qFromCondition κ := by
  have hk0 : 0 ≤ κ := by linarith
  have hs := Real.sq_sqrt hk0
  have hn := Real.sqrt_nonneg κ
  have hr : 2 ≤ Real.sqrt κ := by nlinarith
  have hp : 0 < Real.sqrt κ+1 := by positivity
  unfold qFromCondition
  refine ⟨⟨div_pos (by linarith) hp, ?_⟩, ?_⟩
  · apply (div_lt_one hp).mpr
    linarith
  · apply (le_div_iff₀ hp).mpr
    linarith

lemma spectralRatio_qFromCondition {κ : ℝ} (hκ : 4 ≤ κ) :
    spectralRatio (qFromCondition κ) = κ := by
  have hq := (qFromCondition_valid hκ).1
  rw [spectralRatio_eq hq]
  have hr : spectralRoot (qFromCondition κ) = Real.sqrt κ := by
    unfold spectralRoot qFromCondition
    have hp : Real.sqrt κ+1 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hp]
    ring
  rw [hr, Real.sq_sqrt (by linarith)]

lemma conditioned_dimension_lower {κ η : ℝ} (hκ : 4 ≤ κ) (hη : 0 < η ∧ η < 1)
    (K : ℕ) (hK : (K+1:ℝ) < Real.sqrt κ/4*Real.log (1/(4*η))) :
    ∃ d : ℕ, spec.valid ⟨d, η, qFromCondition κ⟩ ∧
      spectralRatio (qFromCondition κ) = κ ∧
      ((K+1:ℕ):ℕ∞) ≤ Complexity (fixedSpec ⟨d, η, qFromCondition κ⟩) := by
  have hq := qFromCondition_valid hκ
  have hs := spectralRatio_qFromCondition hκ
  obtain ⟨d, hd, hc⟩ := exists_dimension_lowerQ hq.1 hq.2 hη K (by rwa [hs])
  exact ⟨d, hd, hs, hc⟩

end LongTails.Proofs.InnerQuadraticProductSpanConditioned

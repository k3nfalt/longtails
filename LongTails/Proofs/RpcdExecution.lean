import LongTails.Setups.PermutationCoordinateDescent
import LongTails.Proofs.Execution
import Mathlib.MeasureTheory.Integral.Prod
import LongTails.Proofs.RpcdTransfer

noncomputable section

open MeasureTheory OracleTemplate LongTails.Setups.PermutationCoordinateDescent
open scoped ENNReal

namespace LongTails.Proofs.Rpcd

def iterate (p : Problem) (A : Hessian p.n) (π : Orders p.n) : ℕ → Point p.n
  | 0 => p.x0
  | t + 1 =>
    let x := iterate p A π t
    let i := coordinate π t
    Function.update x i (x i - A.mulVec x i)

def meanSquare (p : Problem) (A : Hessian p.n) (K : ℕ) : ℝ :=
  ∫ π, squaredDistance (iterate p A π (K * p.n)) ∂(orderLaw p.n : Measure _)

lemma order_prob (n : ℕ) (s : Finset ℕ) (π : Orders n) :
    (orderLaw n : Measure _) (Set.pi (↑s : Set ℕ) (fun k => {π k})) =
      ((Fintype.card (Order n) : ℝ≥0∞)⁻¹) ^ s.card := by
  change Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype (Order n)).toMeasure)
    (Set.pi (↑s : Set ℕ) (fun k => {π k})) = _
  rw [Measure.infinitePi_pi _ (fun k _ => measurableSet_singleton (π k))]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]

lemma exact_iterate (p : Problem) (A : Hessian p.n)
    (O : Oracle (Fin p.n × Point p.n) ℝ 1)
    (ho : ∀ history i x seed, O.answer history (0, (i, x)) seed = A.mulVec x i)
    (t : ℕ) (π : Orders p.n) (ξ : (k : ℕ) → O.Seed k) :
    execute O (rpcd p.x0) (fun _ => t) π ξ = iterate p A π t := by
  let reply := fun q : Fin p.n × Point p.n => A.mulVec q.2 q.1
  let step := fun s : (rpcd p.x0).State =>
    (rpcd p.x0).update s (reply ((rpcd p.x0).query s).2)
  have he : execute O (rpcd p.x0) (fun _ => t) π ξ =
      (rpcd p.x0).output (step^[t] ((rpcd p.x0).initial π)) :=
    (execute_eq_of_answer_eq O reply (fun k q seed => ho k q.1 q.2 seed)
      (rpcd p.x0) t π ξ).trans (execute_iterate reply (rpcd p.x0) t π)
  have hi : step^[t] ((rpcd p.x0).initial π) = (π, t, iterate p A π t) := by
    clear he
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, iterate]
      rfl
  rw [he, hi]
  rfl

lemma prefix_eq (p : Problem) (A : Hessian p.n) (π τ : Orders p.n)
    (K : ℕ) (h : ∀ k < K, π k = τ k) (t : ℕ) (ht : t ≤ K * p.n) :
    iterate p A π t = iterate p A τ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : t / p.n < K := (Nat.div_lt_iff_lt_mul (NeZero.pos p.n)).mpr ht
    have hc : coordinate π t = coordinate τ t := by
      unfold coordinate
      rw [h _ hn]
    simp only [iterate, ih (by omega), hc]

lemma integrable_error (p : Problem) (A : Hessian p.n) (K : ℕ) :
    Integrable (fun π => squaredDistance (iterate p A π (K * p.n))) (orderLaw p.n : Measure _) := by
  let takeK := fun π : Orders p.n => fun i : Fin K => π i.val
  let extend := fun ρ : Fin K → Order p.n => fun i : ℕ =>
    if h : i < K then ρ ⟨i, h⟩ else (Equiv.refl (Fin p.n) : Order p.n)
  let f := fun ρ : Fin K → Order p.n => squaredDistance (iterate p A (extend ρ) (K * p.n))
  have hm : Measurable takeK := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hf : Integrable f ((orderLaw p.n : Measure _).map takeK) := Integrable.of_finite
  have he : (fun π => squaredDistance (iterate p A π (K * p.n))) = f ∘ takeK := by
    funext π
    exact congrArg squaredDistance (prefix_eq p A π (extend (takeK π)) K
      (fun i hi => by simp [extend, takeK, hi]) _ le_rfl)
  rw [he]
  exact hf.comp_measurable hm

lemma ignore_seed {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [IsProbabilityMeasure ν] (f : X → ℝ) :
    (∫ z, f z.1 ∂μ.prod ν) = ∫ x, f x ∂μ := by
  rw [integral_fun_fst]
  simp

lemma success_iff (p : Problem) (A : Hessian p.n) (ε : ℝ)
    (O : Oracle (Fin p.n × Point p.n) ℝ 1)
    (ho : spec.admissible ⟨p, ε⟩ A O) (K : ℕ) :
    spec.successful ⟨p, ε⟩ A
      (fun z : Orders p.n × ((k : ℕ) → O.Seed k) =>
        execute O (rpcd p.x0) (fun _ => K * p.n) z.1 z.2)
      ⟨(orderLaw p.n : Measure _).prod (O.law : Measure ((k : ℕ) → O.Seed k)), inferInstance⟩ ↔
      meanSquare p A K ≤ ε * squaredDistance p.x0 := by
  let μ := (orderLaw p.n).toMeasure.prod O.law.toMeasure
  let err := fun z : Orders p.n × ((k : ℕ) → O.Seed k) =>
    squaredDistance (execute O (rpcd p.x0) (fun _ => K * p.n) z.1 z.2)
  change (Integrable err μ ∧ (∫ z, err z ∂μ) ≤ ε * squaredDistance p.x0) ↔ _
  have he : err = fun z => squaredDistance (iterate p A z.1 (K * p.n)) := by
    funext z
    exact congrArg squaredDistance (exact_iterate p A O ho.2 _ _ _)
  rw [he, and_iff_right ((integrable_error p A K).comp_fst (O.law : Measure ((k : ℕ) → O.Seed k)))]
  exact iff_of_eq (congrArg (fun r : ℝ => r ≤ ε * squaredDistance p.x0)
    (ignore_seed (orderLaw p.n).toMeasure O.law.toMeasure
      (fun π => squaredDistance (iterate p A π (K * p.n)))))

def canonical (p : Problem) (A : Hessian p.n) : Oracle (Fin p.n × Point p.n) ℝ 1 where
  answer _ q _ := A.mulVec q.2.2 q.2.1

def passes (q : Params) (A : Hessian q.n) (K : ℕ)
    (alg : Algorithm (Fin q.n × Point q.n) ℝ (Point q.n)) : Prop :=
  let O := canonical q.toProblem A
  spec.successful q A
    (fun z : alg.Seed × ((k : ℕ) → O.Seed k) =>
      execute O alg (fun _ => K * q.n) z.1 z.2)
    ⟨alg.law.toMeasure.prod O.law.toMeasure, inferInstance⟩

lemma upper_iff (epochs : Params → ℕ) :
    Convergence spec (fun q _ => epochs q * q.n) ↔
      ∀ q : Params, q.Valid → 0 < q.ε → ∀ A : Hessian q.n, q.accepts A →
        meanSquare q.toProblem A (epochs q) ≤ q.ε * squaredDistance q.x0 := by
  constructor
  · rintro ⟨make, h, ha⟩ q hq hε A hA
    have hc : spec.admissible q A (canonical q.toProblem A) :=
      ⟨hA, fun _ _ _ _ => rfl⟩
    have hrun := h q ⟨hq, hε⟩ A (canonical q.toProblem A) hc
    have he : make (spec.publicInput q) = rpcd q.x0 := ha q ⟨hq, hε⟩
    change passes q A (epochs q) (make (spec.publicInput q)) at hrun
    rw [he] at hrun
    exact (success_iff q.toProblem A q.ε _ hc (epochs q)).mp hrun
  · intro h
    refine ⟨fun p => rpcd p.x0, ?_, fun _ _ => rfl⟩
    intro q hq A O ho
    exact (success_iff q.toProblem A q.ε O ho (epochs q)).mpr (h q hq.1 hq.2 A ho.1)

end LongTails.Proofs.Rpcd

end

noncomputable section

open MeasureTheory Matrix Finset LongTails.Setups.PermutationCoordinateDescent
open scoped ENNReal BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ}

def asPerm (π : Order n) : Equiv.Perm (Fin n) := π

def listing (π : Order n) : List (Fin n) :=
  (List.ofFn (asPerm π)).reverse

lemma listing_inj : Function.Injective (listing (n := n)) := by
  intro π τ he
  unfold listing at he
  exact Equiv.ext (congrFun (List.ofFn_injective (List.reverse_injective he)))

lemma listing_mem (π : Order n) : listing π ∈ words univ := by
  rw [listing, words_mem]
  refine ⟨List.nodup_reverse.mpr (List.nodup_ofFn_ofInjective (asPerm π).injective), ?_⟩
  intro j
  simp only [List.mem_reverse, List.mem_ofFn, mem_univ, iff_true]
  exact (asPerm π).surjective j

lemma listing_sum (f : List (Fin n) → ℝ) :
    (∑ π : Order n, f (listing π)) / (Fintype.card (Order n) : ℝ) = av univ f := by
  have hc : (words (univ : Finset (Fin n))).card = Fintype.card (Order n) := by
    rw [words_card, card_univ]
    exact Fintype.card_perm.symm
  have he : (univ : Finset (Order n)).image listing = words univ := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun π _ => listing_mem π
    · rw [card_image_of_injective _ listing_inj, card_univ, hc]
  rw [av, expect_eq_sum_div_card, hc, ← he, sum_image listing_inj.injOn]

lemma iter_segment (p : Problem) (A : Hessian p.n) (π : Orders p.n) (b t : ℕ) :
    iterate p A π (b+t) =
      sweep A (iterate p A π b) (List.ofFn (fun j : Fin t => coordinate π (b+j.val))).reverse := by
  induction t with
  | zero => simp [sweep]
  | succ t ih =>
    rw [← Nat.add_assoc, iterate, ih, List.ofFn_succ', List.concat_eq_append,
      List.reverse_append, List.reverse_singleton, List.singleton_append, sweep]
    simp only [Fin.val_last, Fin.val_castSucc]
    ext i
    by_cases h : i = coordinate π (b+t)
    · subst i
      rw [Function.update_self, move_at]
    · rw [Function.update_of_ne h, move_away _ h]

lemma iter_epoch (p : Problem) (A : Hessian p.n) (π : Orders p.n) (K : ℕ) :
    iterate p A π ((K+1)*p.n) = sweep A (iterate p A π (K*p.n)) (listing (π K)) := by
  rw [Nat.succ_mul, iter_segment]
  have hh (j : Fin p.n) :
      coordinate π (K*p.n+j.val) = asPerm (π K) j := by
    unfold coordinate asPerm
    rw [Nat.mul_comm K, Nat.mul_add_div (NeZero.pos _), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    ext
    simp [Nat.mod_eq_of_lt j.isLt]
  simp only [hh, listing]

def extend {K : ℕ} (ρ : Fin K → Order n) : Orders n :=
  fun i => if h : i < K then ρ ⟨i,h⟩ else (Equiv.refl _ : Order n)

def atEpoch (p : Problem) (A : Hessian p.n) (K : ℕ) (ρ : Fin K → Order p.n) :=
  iterate p A (extend ρ) (K*p.n)

lemma prefix_sum (p : Problem) (A : Hessian p.n) (K : ℕ) (f : Point p.n → ℝ) :
    (∫ π, f (iterate p A π (K*p.n)) ∂(orderLaw p.n : Measure _)) =
      (Fintype.card (Order p.n) : ℝ)⁻¹ ^ K * ∑ ρ, f (atEpoch p A K ρ) := by
  let takeK := fun π : Orders p.n => fun i : Fin K => π i.val
  let μ := (orderLaw p.n).toMeasure
  have hm : Measurable takeK := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hf : Integrable (fun ρ => f (atEpoch p A K ρ)) (μ.map takeK) := Integrable.of_finite
  have he (π : Orders p.n) : iterate p A π (K*p.n) = atEpoch p A K (takeK π) :=
    prefix_eq p A π (extend (takeK π)) K (fun i hi => by simp [extend, takeK, hi]) _ le_rfl
  simp_rw [he]
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, integral_fintype hf, mul_sum]
  apply sum_congr rfl
  intro ρ _
  have hs : takeK ⁻¹' {ρ} =
      Set.pi (↑(range K) : Set ℕ) (fun k => {extend ρ k}) := by
    ext π
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, mem_coe, mem_range]
    constructor
    · intro hh i hi
      simpa [takeK, extend, hi] using congrFun hh ⟨i,hi⟩
    · intro hh
      ext i
      simpa [takeK, extend, i.isLt] using hh i.val i.isLt
  simp only [Measure.real, Measure.map_apply hm (measurableSet_singleton _), hs, μ,
    order_prob, card_range, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]

lemma next_prefix (p : Problem) (A : Hessian p.n) (K : ℕ)
    (ρ : Fin K → Order p.n) (τ : Order p.n) :
    atEpoch p A (K+1) (Fin.snocEquiv (fun _ => Order p.n) (τ, ρ)) =
      sweep A (atEpoch p A K ρ) (listing τ) := by
  let σ := Fin.snocEquiv (n := K) (fun _ => Order p.n) (τ,ρ)
  have he (i : ℕ) (hi : i < K) : extend σ i = extend ρ i := by
    have hh : σ (Fin.castSucc ⟨i,hi⟩) = ρ ⟨i,hi⟩ :=
      Fin.snoc_castSucc (α := fun _ => Order p.n) τ ρ ⟨i,hi⟩
    simpa [extend, hi, show i < K+1 by omega] using hh
  have hh : extend σ K = τ := by
    have he' : σ (Fin.last K) = τ := Fin.snoc_last (α := fun _ => Order p.n) τ ρ
    simpa [extend, Fin.last] using he'
  change iterate p A (extend σ) ((K+1)*p.n) = _
  rw [iter_epoch, hh, prefix_eq p A (extend σ) (extend ρ) K he _ le_rfl]
  rfl

def repeats (A : Hessian n) : ℕ → (Point n → ℝ) → Point n → ℝ
  | 0, f => f
  | k+1, f => repeats A k (epoch A f)

lemma repeats_integral (p : Problem) (A : Hessian p.n) (K : ℕ) (f : Point p.n → ℝ) :
    (∫ π, f (iterate p A π (K*p.n)) ∂(orderLaw p.n : Measure _)) =
      repeats A K f p.x0 := by
  induction K generalizing f with
  | zero => simp [iterate, repeats]
  | succ K ih =>
    rw [repeats, ← ih, prefix_sum, prefix_sum,
      ← Equiv.sum_comp (Fin.snocEquiv (n := K) (fun _ => Order p.n)),
      Fintype.sum_prod_type, sum_comm]
    simp only [next_prefix, pow_succ, mul_assoc]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro ρ _
    rw [← div_eq_inv_mul]
    exact listing_sum (fun l => f (sweep A (atEpoch p A K ρ) l))

lemma mean_eq (p : Problem) (A : Hessian p.n) (K : ℕ) :
    meanSquare p A K = repeats A K squaredDistance p.x0 :=
  repeats_integral p A K squaredDistance

lemma repeats_mono {f g : Point n → ℝ} (h : ∀ x, f x ≤ g x)
    (A : Hessian n) (k : ℕ) (x : Point n) :
    repeats A k f x ≤ repeats A k g x := by
  induction k generalizing f g with
  | zero => exact h x
  | succ k ih => exact ih (epoch_mono h A)

lemma repeats_mul (A : Hessian n) (k : ℕ) (c : ℝ) (f : Point n → ℝ) (x : Point n) :
    repeats A k (fun y => c * f y) x = c * repeats A k f x := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have he : epoch A (fun y => c * f y) = fun z => c * epoch A f z := by
      ext z
      simp only [epoch, av, ← mul_expect]
    rw [repeats, he, ih, repeats]

lemma propagate {A : Hessian n} {q : ℝ} (hq : 0 ≤ q) {f : Point n → ℝ}
    (h : ∀ x, epoch A f x ≤ q * f x) (k : ℕ) (x : Point n) :
    repeats A k f x ≤ q^k * f x := by
  induction k with
  | zero => simp [repeats]
  | succ k ih =>
    rw [repeats]
    refine (repeats_mono h A k x).trans ?_
    rw [repeats_mul, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih hq

lemma repeat_first (A : Hessian n) (k : ℕ) (f : Point n → ℝ) :
    repeats A (k+1) f = epoch A (repeats A k f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih (epoch A f)

end LongTails.Proofs.Rpcd

end

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ} {A : Hessian n} {s : ℝ}

lemma Model.sweep_bound (h : Model A s) (hs : 9/10 ≤ s) (hl : s < 1)
    (k : ℕ) (x : Point n) :
    repeats A (k+2) squaredDistance x ≤
      factor (1-s)^k * (1+10*n*(1-s)^2) * squaredDistance x := by
  have hq := (factor_mem (sub_nonneg.mpr h.le) (by linarith)).1.le
  rw [repeats]
  refine (repeats_mono (h.finish hs hl) A _ x).trans ?_
  rw [repeat_first]
  refine (epoch_mono (propagate hq (h.rate hs hl) k) A x).trans ?_
  have he : epoch A (fun z => factor (1-s)^k * potential A s z) x =
      factor (1-s)^k * epoch A (potential A s) x := by simp only [epoch, av, ← mul_expect]
  rw [he, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.start hs hl x) (pow_nonneg hq _)

lemma model_of_accepts (p : Problem) (hv : p.Valid) (A : Hessian p.n) (h : p.accepts A) :
    Model A p.σ := ⟨hv.1, hv.2.1, h.1, h.2.1⟩

end LongTails.Proofs.Rpcd

end

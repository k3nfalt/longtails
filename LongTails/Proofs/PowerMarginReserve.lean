import LongTails.Proofs.PowerMarginTrim
import LongTails.Proofs.PowerMarginDrift

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginReserve

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginTrim

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} (F : Forest n E)

omit [BorelSpace E] [FiniteDimensional ℝ V] in
lemma linear (D : V →L[ℝ] V) {f : E → V} (hf : MemLp f 2 (stdGaussian E)) :
    MemLp (fun x => D (f x)) 2 (stdGaussian E) := by
  refine (hf.norm.const_smul ‖D‖).mono
    (D.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by simpa using D.le_opNorm (f x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma present (k : ℕ) (_hk : k ≤ n) (t : Tape n) (x : E) :
    0 < F.likelihood k t x := by
  unfold Forest.likelihood Trial.mass
  refine prod_pos fun i _ => ?_
  split
  · exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4)
      (PowerMarginLogit.possible (polar _) _).1
  norm_num

noncomputable def weight (k : ℕ) (t : Tape n) :=
  ∫ x, F.likelihood k t x ∂stdGaussian E

lemma alive (k : ℕ) (hk : k ≤ n) (t : Tape n) : 0 < weight F k t := by
  have hi : Integrable (F.likelihood k t) (stdGaussian E) := (F.post k hk t).int
  apply (integral_pos_iff_support_of_nonneg (fun x => (present F k hk t x).le) hi).mpr
  rw [show Function.support (F.likelihood k t) = Set.univ from
    Set.eq_univ_of_forall (fun x => (present F k hk t x).ne'),measure_univ]
  norm_num

lemma mass_one (k : ℕ) (hk : k ≤ n) : ∑ t, weight F k t = 1 := by
  unfold weight
  rw [← integral_finsetSum _ (fun t _ =>
    show Integrable (F.likelihood k t) (stdGaussian E) from (F.post k hk t).int)]
  have he (x : E) : ∑ t, F.likelihood k t x = 1 := (F.trial x).total k hk
  simp [he]

lemma signal_nice (k : ℕ) : Nice (F.signal k) := by
  intro t
  unfold Forest.signal
  refine memLp_finsetSum _ (fun i _ => ?_)
  by_cases h : i.val < k
  · simp only [ite_eq_left h]
    exact shock_nice F i (F.v i) t
  simp only [ite_eq_right h]
  exact MemLp.zero

structure Shelf (F : Forest n E) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  J : V →ₗᵢ[ℝ] E
  a : Fin n → Tape n → V
  w : Fin n → Tape n → V
  ha : ∀ i t v, ⟪a i t,v⟫ = ⟪F.v i t,J v⟫
  now : ∀ i : Fin n, Past i (a i)
  seen : ∀ i : Fin n, Past i (w i)

namespace Shelf

variable {F} (S : Shelf F V)

noncomputable def row (k : ℕ) (t : Tape n) (x : E) :=
  ∑ i : Fin n, if i.val < k then F.mark i t x • S.a i t else 0

omit [FiniteDimensional ℝ V] in
lemma nice (k : ℕ) : Nice (S.row k) := by
  intro t
  unfold row
  refine memLp_finsetSum _ (fun i _ => ?_)
  by_cases h : i.val < k
  · simp only [ite_eq_left h]
    exact shock_nice F i (S.a i) t
  simp only [ite_eq_right h]
  exact MemLp.zero

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma compress (k : ℕ) (t : Tape n) (x : E) (v : V) :
    ⟪S.row k t x,v⟫ = ⟪F.signal k t x,S.J v⟫ := by
  rw [row,Forest.signal,sum_inner,sum_inner]
  exact sum_congr rfl fun i _ => by split <;> simp only [real_inner_smul_left,S.ha,inner_zero_left]

noncomputable def field (k : ℕ) (t : Tape n) (x : E) :=
  √(F.likelihood k t x) • S.row k t x

omit [FiniteDimensional ℝ V] in
lemma smooth (k : ℕ) (hk : k ≤ n) (t : Tape n) :
    MemLp (S.field k t) 2 (stdGaussian E) := by
  have hc := continuous_iff_continuousAt.mpr fun x => (F.derivative k hk t x).continuousAt
  refine (S.nice k t).mono (hc.sqrt.aestronglyMeasurable.smul (S.nice k t).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [field,norm_smul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  have h : ‖F.likelihood k t x‖ ≤ 1 := (F.post k hk t).hb x
  rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  exact sqrt_le_iff.mpr ⟨zero_le_one,by simpa only [one_pow] using (le_abs_self _).trans h⟩

noncomputable def known (k : ℕ) (t : Tape n) :=
  Submodule.span ℝ {x | ∃ i : Fin n, i.val < k ∧ (x = S.a i t ∨ x = S.w i t)}

noncomputable def token (k : ℕ) (t : Tape n) (i : Fin n) :=
  if i.val < k then √(weight F k t) • S.w i t else 0

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma field_seen (k : ℕ) (t : Tape n) (x : E) : S.field k t x ∈ S.known k t := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i _ => ?_))
  split
  · next hi =>
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,Or.inl rfl⟩)
  exact Submodule.zero_mem _

omit [FiniteDimensional ℝ V] [BorelSpace E] in
lemma token_seen (k : ℕ) (t : Tape n) (i : Fin n) : S.token k t i ∈ S.known k t := by
  unfold token
  split
  · next hi => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,Or.inr rfl⟩)
  exact Submodule.zero_mem _

noncomputable def meter (k : ℕ) (hk : k ≤ n) (t : Tape n) : Energy (S.known k t) :=
  (Energy.random (S.smooth k hk t) (S.field_seen k t)).pair
    (Energy.list univ (S.token k t) (fun i _ => S.token_seen k t i))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
lemma more {k l : ℕ} (h : k ≤ l) (t : Tape n) : S.known k t ≤ S.known l t := by
  apply Submodule.span_mono
  rintro x ⟨i,hi,he⟩
  exact ⟨i,hi.trans_le h,he⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
lemma seen_known (k : ℕ) : Past k (S.known k) := by
  intro t u h
  apply congrArg (Submodule.span ℝ)
  ext x
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro i
  by_cases hi : i.val < k
  · rw [S.now i t u (h.mono hi.le),S.seen i t u (h.mono hi.le)]
  simp [hi]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
lemma seen_row (k : ℕ) : Past k (S.row k) := by
  intro t u h
  funext x
  apply sum_congr rfl
  intro i _
  split
  · next hi => rw [S.now i t u (h.mono hi.le),past F i _ _ (h.mono hi)]
  rfl

omit [BorelSpace E] in
lemma seen_weight (k : ℕ) : Past k (weight F k) := by
  intro t u h
  exact integral_congr_ae (ae_of_all _ fun x => (F.trial x).seen k t u h)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma seen_field (k : ℕ) : Past k (S.field k) := by
  intro t u h
  funext x
  rw [field,field,S.seen_row k _ _ h,Forest.likelihood,Forest.likelihood,
    (F.trial x).seen k _ _ h]

omit [FiniteDimensional ℝ V] [BorelSpace E] in
lemma seen_token (k : ℕ) : Past k (S.token k) := by
  intro t u h
  funext i
  unfold token
  split
  · next hi => rw [seen_weight k t u h,S.seen i t u (h.mono hi.le)]
  rfl

noncomputable def bill (k : ℕ) (t : Tape n) (P : Submodule ℝ V) :=
  (∫ x, ‖P.starProjection (S.field k t x)‖^2 ∂stdGaussian E) +
    ∑ i, ‖P.starProjection (S.token k t i)‖^2

noncomputable def rate (k : ℕ) (t : Tape n) (v : V) :=
  (∫ x, ⟪v,S.field k t x⟫^2 ∂stdGaussian E) + ∑ i, ⟪v,S.token k t i⟫^2

def Permitted (k : ℕ) (t : Tape n) (U P : Submodule ℝ V) :=
  P ≤ U ∧ (S.known k t)ᗮ ≤ P ∧ (∀ v ∈ P, S.rate k t v ≤ weight F k t * ‖v‖^2) ∧
  S.bill k t P + weight F k t * finrank ℝ U ≤ S.bill k t U + weight F k t * finrank ℝ P

noncomputable def prune (k : ℕ) (t : Tape n) (U : Submodule ℝ V) :=
  Classical.epsilon (S.Permitted k t U)

lemma legal (k : ℕ) (hk : k ≤ n) (t : Tape n) {U : Submodule ℝ V}
    (hu : (S.known k t)ᗮ ≤ U) :
    S.Permitted k t U (S.prune k t U) :=
  Classical.epsilon_spec ((S.meter k hk t).thin _ (alive F k hk t).le hu)

noncomputable def space (t : Tape n) : ℕ → Submodule ℝ V
  | 0 => ⊤
  | k+1 => if k+1 ≤ n then S.prune (k+1) t (space t k) else space t k

lemma larger (t : Tape n) (k : ℕ) : (S.known k t)ᗮ ≤ S.space t k := by
  induction k with
  | zero => exact le_top
  | succ k ih =>
    have hh := (Submodule.orthogonal_le (S.more (Nat.le_succ k) t)).trans ih
    rw [space]; split
    · next hk => exact (S.legal _ hk t hh).2.1
    exact hh

lemma transition (i : Fin n) (t : Tape n) :
    S.Permitted (i.val+1) t (S.space t i) (S.space t (i.val+1)) := by
  rw [space,ite_eq_left (show i.val+1 ≤ n from i.isLt)]
  exact S.legal _ i.isLt t ((Submodule.orthogonal_le
    (S.more (Nat.le_succ _) t)).trans (S.larger t i))

lemma nested (t : Tape n) : Antitone (S.space t) := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases h : k < n
  · exact (S.transition ⟨k,h⟩ t).1
  rw [space,ite_eq_right (show ¬ k+1 ≤ n by omega)]

omit [BorelSpace E] in
lemma online (k : ℕ) : Past k (fun t => S.space t k) := by
  induction k with
  | zero => intro t u _; simp [space]
  | succ k ih =>
    intro t u h
    have he : S.space t k = S.space u k := ih _ _ (h.mono (Nat.le_succ _))
    change S.space t (k+1) = S.space u (k+1)
    rw [space,space,he]
    unfold prune Permitted bill rate
    rw [S.seen_known _ _ _ h,S.seen_token _ _ _ h,S.seen_field _ _ _ h,seen_weight _ _ _ h]

end Shelf

end LongTails.Proofs.PowerMarginReserve

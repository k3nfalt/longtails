import LongTails.Proofs.PowerMarginTwins

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginReport

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking
  PowerMarginDual PowerMarginSpin PowerMarginBand PowerMarginTriangle

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V}

noncomputable def full (F : Forest n E) : Shelf F E where
  J := LinearIsometry.id
  a := F.v
  w _ _ := 0
  ha _ _ _ := rfl
  now := F.hv
  seen _ _ _ _ := rfl

noncomputable def rest (F : Forest n E) (k : ℕ) (t : Tape n) (x : E) :=
  x - F.signal k t x

omit [MeasurableSpace E] [BorelSpace E] in
lemma self (F : Forest n E) (x : E) : latent (full F) x = x := by
  apply ext_inner_left ℝ
  intro u
  rw [PowerMarginDual.coord]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
lemma rest_eq (F : Forest n E) (k : ℕ) (t : Tape n) (x : E) :
    Auxiliary.residual (full F) k t x = rest F k t x := by
  rw [Auxiliary.residual,self]; rfl

lemma rest_nice (F : Forest n E) (k : ℕ) : Nice (rest F k) :=
  fun t => IsGaussian.memLp_two_id.sub (signal_nice F k t)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma rest_past (F : Forest n E) (k : ℕ) : Past k (rest F k) := by
  intro t u he
  funext x
  unfold rest Forest.signal
  congr 1
  apply sum_congr rfl
  intro i _
  split
  · rename_i hi
    unfold Forest.mark Forest.gap
    rw [he i hi,F.hv _ _ _ (he.mono hi.le),F.hb _ _ _ (he.mono hi.le)]
  rfl

structure Screen (n : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  P : Tape n → ℕ → Submodule ℝ V
  mono : ∀ t, Antitone (P t)
  first : ∀ t, P t 0 = ⊤
  known : ∀ i : Fin n, Past i (fun t => P t (i.val+1))

structure Shift (S : Shelf F V) where
  M : Fin n → Tape n → E →ₗ[ℝ] V
  past : ∀ i : Fin n, Past (i.val+1) (M i)
  null : ∀ i t v, M i t (S.J v) = 0

noncomputable def upto {X : Type*} [AddCommMonoid X] (k : ℕ) (f : Fin n → X) :=
  ∑ i : Fin n, if i.val < k then f i else 0

lemma next {X : Type*} [AddCommMonoid X] (j : Fin n) (f : Fin n → X) :
    upto (j.val+1) f = upto j f + f j := by
  have he (i : Fin n) : (if i.val < j.val+1 then f i else 0) =
      (if i.val < j.val then f i else 0) + (if j = i then f j else 0) := by
    by_cases h : j = i
    · subst i; simp
    split_ifs <;> first | omega | simp
  simp only [upto,he,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

namespace Shift

variable (A : Shift S) (P : Screen n V)

noncomputable def carried (k : ℕ) (t : Tape n) := upto k (fun i => A.M i t)

noncomputable def bump (i : Fin n) := applyOp (A.M i) (rest F (i.val+1))

noncomputable def gap (i : Fin n) (t : Tape n) :=
  proj (P.P t) (i.val+1) (S.a i t - A.carried i t (F.v i t))

noncomputable def gain (i : Fin n) := shock F i (A.gap P i) + A.bump i

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
lemma carried_past (k : ℕ) : Past k (A.carried k) := by
  intro t u he
  unfold carried upto
  refine sum_congr rfl ?_
  intro i _
  split
  · rename_i hi; exact A.past i t u (he.mono hi)
  rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma gap_past (i : Fin n) : Past i (A.gap P i) := by
  intro t u he
  unfold gap proj
  have hh : P.P t (i.val+1) = P.P u (i.val+1) := P.known _ _ _ he
  rw [S.now _ _ _ he,A.carried_past _ _ _ he,F.hv _ _ _ he]
  exact congrArg (fun U : Submodule ℝ V => U.starProjection _) hh

lemma good (i : Fin n) : Nice (A.gain P i) :=
  (shock_nice F i _).add (PowerMarginAmplify.nice _ (rest_nice F _))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma online (i : Fin n) : Past (i.val+1) (A.gain P i) := by
  intro t u he
  funext x
  simp only [gain,Pi.add_apply,bump,applyOp]
  rw [shock_past F i (A.gap_past P i) _ _ he,A.past _ _ _ he,rest_past F _ _ _ he]

end Shift
end LongTails.Proofs.PowerMarginReport

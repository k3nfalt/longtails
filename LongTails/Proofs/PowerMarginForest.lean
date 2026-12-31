import LongTails.Proofs.PowerMarginPrefix
import LongTails.Proofs.PowerMarginDensity

open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginForest

open PowerMarginPrefix PowerMarginDensity PowerMarginResponse

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def polarity (b : Bool) : ℝ := if b then 1 else -1

lemma polar (b : Bool) : |polarity b| = 1 := by cases b <;> norm_num [polarity]

lemma balance (m : Model) (x : ℝ) : bit m 1 x + bit m (-1) x = 1 := by
  unfold bit PowerMarginLogit.chance; ring

lemma cancel (m : Model) (x : ℝ) :
    bit m 1 x * grade m 1 x + bit m (-1) x * grade m (-1) x = 0 := by
  have hd := (bit_diff m (polar true) x).add (bit_diff m (polar false) x)
  change HasDerivAt (fun z => bit m 1 z + bit m (-1) z)
    (grade m 1 x * bit m 1 x + grade m (-1) x * bit m (-1) x) x at hd
  simp_rw [balance] at hd
  rw [mul_comm _ (grade _ 1 _),mul_comm _ (grade _ (-1) _)]
  exact hd.unique (hasDerivAt_const _ _)

structure Forest (n : ℕ) (E : Type) where
  m : Model
  v : Fin n → Tape n → E
  b : Fin n → Tape n → ℝ
  hv : ∀ i : Fin n, Past i (v i)
  hb : ∀ i : Fin n, Past i (b i)

namespace Forest

variable (F : Forest n E)

noncomputable def gap (i : Fin n) (t : Tape n) (x : E) :=
  ⟪F.v i t,x⟫ + F.b i t

noncomputable def trial (x : E) : Trial n where
  p i t r := bit F.m (polarity r) (F.gap i t x)
  nonneg _ _ r := le_trans (by norm_num : (0:ℝ) ≤ 1/4)
    (PowerMarginLogit.possible (polar r) _).1
  sum _ _ := balance _ _
  known i t u h := by dsimp only [gap]; rw [F.hv _ _ _ h,F.hb _ _ _ h]

noncomputable def likelihood (k : ℕ) (t : Tape n) (x : E) := (F.trial x).mass k t

noncomputable def mark (i : Fin n) (t : Tape n) (x : E) :=
  grade F.m (polarity (t i)) (F.gap i t x)

noncomputable def signal (k : ℕ) (t : Tape n) (x : E) :=
  ∑ i : Fin n, if i.val < k then F.mark i t x • F.v i t else 0

lemma cost (i : Fin n) (t : Tape n) (x : E) :
    F.signal (i.val+1) t x = F.mark i t x • F.v i t + F.signal i t x := by
  rw [signal,signal]
  have he (j : Fin n) : (if j.val < i.val+1 then F.mark j t x • F.v j t else 0) =
      (if i = j then F.mark i t x • F.v i t else 0) +
      (if j.val < i.val then F.mark j t x • F.v j t else 0) := by
    by_cases h : i = j
    · subst j; simp
    split_ifs <;> first | omega | simp
  simp_rw [he,sum_add_distrib]
  simp

lemma change (i : Fin n) (t : Tape n) :
    F.likelihood (i.val+1) t = fun x =>
      2 * bit F.m (polarity (t i)) (F.gap i t x) * F.likelihood i t x :=
  funext fun x => (F.trial x).tick i t

lemma derivative (k : ℕ) (hk : k ≤ n) (t : Tape n) (x : E) :
    HasFDerivAt (F.likelihood k t)
      (F.likelihood k t x • innerSL ℝ (F.signal k t x)) x := by
  induction k with
  | zero =>
    have he : F.likelihood 0 t = fun _ => (1/2:ℝ)^n := by
      funext; simp [likelihood,Trial.mass]
    rw [he]
    simpa [signal] using hasFDerivAt_const ((1/2:ℝ)^n) x (𝕜:=ℝ)
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have hd : HasFDerivAt (F.gap i t) (innerSL ℝ (F.v i t)) x :=
      (innerSL ℝ (F.v i t)).hasFDerivAt.add_const _
    have hg := (bit_diff F.m (polar (t i)) _).comp_hasFDerivAt x hd
    have hz := (hg.const_mul 2).mul (ih (by omega))
    change HasFDerivAt (F.likelihood (i.val+1) t)
      (F.likelihood (i.val+1) t x • innerSL ℝ (F.signal (i.val+1) t x)) x
    rw [F.change,F.cost]
    convert hz using 1
    · rfl
    ext y
    simp only [mark,add_apply,smul_apply,
      innerSL_apply_apply,inner_add_left,real_inner_smul_left,smul_eq_mul,Function.comp_apply,i]
    ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def post (k : ℕ) (hk : k ≤ n) (t : Tape n) : Posterior E where
  f := F.likelihood k t
  D x := F.likelihood k t x • innerSL ℝ (F.signal k t x)
  hd := F.derivative k hk t
  hn x := (F.trial x).pos _ _
  hb x := by
    rw [Real.norm_eq_abs,likelihood,abs_of_nonneg ((F.trial x).pos _ _)]
    exact (single_le_sum (f:=(F.trial x).mass k) (fun i _ => (F.trial x).pos _ _)
      (mem_univ t)).trans_eq ((F.trial x).total k hk)

end Forest

end LongTails.Proofs.PowerMarginForest

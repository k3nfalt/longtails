import LongTails.Proofs.PowerMarginForest
import LongTails.Proofs.PowerMarginImpulse
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginFibre

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

abbrev Bundle (n : ℕ) (E V : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup V] :=
  PiLp 2 (fun _ : Tape n => Lp V 2 (stdGaussian E))

def Nice (f : Tape n → E → V) := ∀ t, MemLp (f t) 2 (stdGaussian E)

variable (F : Forest n E) {f g : Tape n → E → V}

noncomputable def density (t : Tape n) (x : E) := √(F.likelihood n t x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma d_sq (t : Tape n) (x : E) : density F t x ^ 2 = F.likelihood n t x :=
  sq_sqrt ((F.trial x).pos _ _)

lemma tilt (hf : Nice f) (t : Tape n) :
    MemLp (fun x => density F t x • f t x) 2 (stdGaussian E) := by
  have hc := continuous_iff_continuousAt.mpr fun x => (F.derivative n le_rfl t x).continuousAt
  have hd : Continuous (density F t) := hc.sqrt
  refine (hf t).mono (hd.aestronglyMeasurable.smul (hf t).aestronglyMeasurable) ?_
  filter_upwards [] with x
  rw [norm_smul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  have h : ‖F.likelihood n t x‖ ≤ 1 := (F.post n le_rfl t).hb x
  rw [Real.norm_eq_abs,density,abs_of_nonneg (sqrt_nonneg _)]
  exact sqrt_le_iff.mpr ⟨zero_le_one,by simpa only [one_pow] using (le_abs_self _).trans h⟩

open Classical in
noncomputable def pack (f : Tape n → E → V) : Bundle n E V :=
  if hf : Nice f then WithLp.toLp 2 (fun t => (tilt F hf t).toLp _) else 0

lemma eval (hf : Nice f) (t : Tape n) :
    (fun x => (pack F f t : E → V) x) =ᵐ[stdGaussian E] fun x => density F t x • f t x := by
  rw [pack,dite_eq_left hf]
  exact (tilt F hf t).coeFn_toLp

lemma inner (hf : Nice f) (hg : Nice g) :
    ⟪pack F f,pack F g⟫ =
      ∑ t, ∫ x, F.likelihood n t x * ⟪f t x,g t x⟫ ∂stdGaussian E := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro t _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [eval F hf t,eval F hg t] with x hx hy
  rw [hx,hy,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,d_sq]

lemma square (hf : Nice f) :
    ‖pack F f‖^2 = ∑ t, ∫ x, F.likelihood n t x * ‖f t x‖^2 ∂stdGaussian E := by
  simpa only [real_inner_self_eq_norm_sq] using inner F hf hf

omit [BorelSpace E] [InnerProductSpace ℝ V] in
lemma Nice.add (hf : Nice f) (hg : Nice g) : Nice (f+g) := fun t => (hf t).add (hg t)

omit [BorelSpace E] in
lemma Nice.scale (hf : Nice f) (c : ℝ) : Nice (c • f) := fun t => (hf t).const_smul _

lemma plus (hf : Nice f) (hg : Nice g) : pack F (f+g) = pack F f + pack F g := by
  apply PiLp.ext
  intro t
  rw [PiLp.add_apply]
  apply Lp.ext
  filter_upwards [eval F (hf.add hg) t,eval F hf t,eval F hg t,
    Lp.coeFn_add (pack F f t) (pack F g t)] with x he hx hy hz
  simp only [he,hz,Pi.add_apply,hx,hy,smul_add]

lemma by_scalar (hf : Nice f) (c : ℝ) : pack F (c • f) = c • pack F f := by
  apply PiLp.ext
  intro t
  rw [PiLp.smul_apply]
  apply Lp.ext
  filter_upwards [eval F (hf.scale c) t,eval F hf t,Lp.coeFn_smul c (pack F f t)] with x he hx hz
  simp only [he,hz,Pi.smul_apply,hx,smul_comm (density F t x) c]

omit [BorelSpace E] [InnerProductSpace ℝ V] in
lemma Nice.sum {ι : Type*} (s : Finset ι) {a : ι → Tape n → E → V}
    (ha : ∀ i ∈ s, Nice (a i)) : Nice (∑ i ∈ s, a i) := by
  intro t
  simp only [Finset.sum_apply]
  simpa only [← Finset.sum_apply] using memLp_finsetSum (μ:=stdGaussian E) (p:=2) s
    (f:=fun i => a i t) (fun i hi => ha i hi t)

lemma sum_pack {ι : Type*} (s : Finset ι) {a : ι → Tape n → E → V}
    (ha : ∀ i ∈ s, Nice (a i)) : pack F (∑ i ∈ s, a i) = ∑ i ∈ s, pack F (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    have h : Nice (0 : Tape n → E → V) := fun t => MemLp.zero
    have he := square F h
    simp at he
    exact he
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,plus F (ha _ (mem_insert_self _ _))
      (Nice.sum s fun j hj => ha _ (mem_insert_of_mem hj)),ih (fun j hj => ha _ (mem_insert_of_mem hj))]

lemma likelihood_meas (k : ℕ) (hk : k ≤ n) (t : Tape n) :
    AEStronglyMeasurable (F.likelihood k t) (stdGaussian E) :=
  (continuous_iff_continuousAt.mpr (fun x => (F.derivative k hk t x).continuousAt)).aestronglyMeasurable

lemma weighted {q : E → ℝ} (hq : Integrable q (stdGaussian E)) (k : ℕ) (hk : k ≤ n)
    (t : Tape n) :
    Integrable (fun x => F.likelihood k t x * q x) (stdGaussian E) :=
  hq.bdd_mul (c := 1) (likelihood_meas F k hk t) (ae_of_all _ ((F.post k hk t).hb))

lemma early {k : ℕ} (hk : k ≤ n) {q : Tape n → E → ℝ}
    (hq : ∀ t, Integrable (q t) (stdGaussian E)) (hp : Past k q) :
    ∑ t, ∫ x, F.likelihood n t x * q t x ∂stdGaussian E =
    ∑ t, ∫ x, F.likelihood k t x * q t x ∂stdGaussian E := by
  rw [← integral_finsetSum _ (fun t _ => weighted F (hq t) n le_rfl t),
    ← integral_finsetSum _ (fun t _ => weighted F (hq t) k hk t)]
  exact integral_congr_ae (ae_of_all _ (fun x => (F.trial x).extend hk le_rfl
    (f:=fun t => q t x) (fun t u h => congrFun (hp _ _ h) x)))

lemma inner_at {k : ℕ} (hk : k ≤ n)
    (hf : Nice f) (hg : Nice g) (hf' : Past k f) (hg' : Past k g) :
    ⟪pack F f,pack F g⟫ =
      ∑ t, ∫ x, F.likelihood k t x * ⟪f t x,g t x⟫ ∂stdGaussian E := by
  rw [inner F hf hg]
  apply early F hk
  · intro t
    refine ((hf t).norm.integrable_mul (hg t).norm).mono'
      ((hf t).aestronglyMeasurable.inner (hg t).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => norm_inner_le_norm _ _
  intro t u h
  dsimp only
  rw [hf' t u h,hg' t u h]

end LongTails.Proofs.PowerMarginFibre

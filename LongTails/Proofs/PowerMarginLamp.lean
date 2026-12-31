import LongTails.Proofs.PowerMarginRail

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginLamp

open PowerMarginWalk PowerMarginShine PowerMarginRail PowerMarginQuartic PowerMarginBlocks PowerMarginWeave PowerMarginSpin PowerMarginFlow PowerMarginDual PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E}

structure Lamp (n : ℕ) (E V : Type) [NormedAddCommGroup E] [NormedAddCommGroup V] where
  v : Fin n → Tape n → V
  b : Fin n → Tape n → E → ℝ
  hv : ∀ i : Fin n, Past i (v i)
  hb : ∀ i : Fin n, Past i (b i)
  hv' : ∀ i t, ‖v i t‖ ≤ 1
  hb' : ∀ i t x, |b i t x| ≤ 1
  hc : ∀ i t, Continuous (b i t)

namespace Lamp

variable (L : Lamp n E V) (F : Forest n E)

noncomputable def follow (u : ℕ → ℝ) (x : E) : Path (F.trial x) V where
  v := L.v
  b i t := u i * L.b i t x
  hv := L.hv
  hb i t r h := congrArg (fun g => u i * g x) (L.hb i t r h)
  hp _ _ := PowerMarginLogit.possible (polar _) _

noncomputable def amp (i : Fin n) (t : Tape n) (x : E) :=
  State.rise ((F.trial x).p i t true) (L.b i t x) (t i)

noncomputable def center : Loom n E V :=
  fun i t x => L.amp F i t x • (beam (L.v i t)).toContinuousLinearMap

noncomputable def wave : Loom n E V :=
  fun i t x => (polarity (t i)*L.b i t x/2) • (beam (L.v i t)).toContinuousLinearMap

noncomputable def bias : Loom n E V :=
  fun i t x => (((F.trial x).p i t true - 1/2)*L.b i t x) •
    (beam (L.v i t)).toContinuousLinearMap

def Frame (R : ℝ) := ∀ x t y, ∑ i, (L.b i t x)^2 * ⟪L.v i t,y⟫^2 ≤ R*‖y‖^2

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ V] in
lemma identity (u : ℕ → ℝ) (x : E) (t : Tape n) (i : Fin n) :
    (L.follow F u x).sign i t = u i * L.amp F i t x := by
  unfold Path.sign follow amp State.rise
  dsimp only
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ V] in
lemma strength (i : Fin n) (t : Tape n) (x : E) : |L.amp F i t x| ≤ |L.b i t x| := by
  have h := (L.follow F (fun _ => 1) x).size i t
  rw [identity,one_mul] at h
  simpa only [follow,one_mul] using h

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ V] in
lemma continuous_amp (i : Fin n) (t : Tape n) : Continuous (L.amp F i t) := by
  have h : Continuous (PowerMarginResponse.bit F.m (polarity true)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (PowerMarginResponse.bit_diff F.m (polar true) x).continuousAt
  unfold amp State.rise Forest.trial
  dsimp only
  exact (continuous_const.sub (h.comp (show Continuous (F.gap i t) by
    unfold Forest.gap; fun_prop))).mul (L.hc _ _)

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
lemma center_stable (i : Fin n) (t : Tape n) : Stable (L.center F i t) := by
  refine ⟨(L.continuous_amp F i t).smul continuous_const,‖(beam (L.v i t)).toContinuousLinearMap‖,?_⟩
  intro x
  rw [center,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) ((L.strength F i t x).trans (L.hb' i t x))

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
lemma expand (u : ℕ → ℝ) (q : Tape n → E → V) (t : Tape n) (x : E) :
    operate (mix u (L.center F)) q t x = stencil (L.follow F u x) t (q t x) := by
  simp only [operate,mix,center,stencil,Finset.sum_apply,Pi.smul_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,_root_.sum_apply,_root_.smul_apply,identity,smul_smul]
  rfl

lemma apply_center {L₀ R W H : ℝ} (hw : 0 < W) (hl : 0 ≤ L₀) (hR : 0 ≤ R)
    (hf : L.Frame R) {u : ℕ → ℝ} (hu : PowerMarginTriangle.Test u)
    {q : Tape n → E → V} (hq : Nice q) (hi : Light F q H) :
    ‖pack F (operate (mix u (L.center F)) q)‖^2 ≤ (L₀+64*R)^2*‖pack F q‖^2 +
      (n:ℝ)^2/W * H + (n:ℝ)^2*W/exp L₀ * (2*(1+n)) := by
  have hb (x : E) (t : Tape n) (i : Fin n) : |(L.follow F u x).b i t| ≤ |L.b i t x| := by
    change |u i * _| ≤ _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hu _)
  refine control F (L.follow F u) hq (fun t =>
    (stable_mix (L.center_stable F) u t).map (hq t)) (L.expand F u q)
    hw hl hR (fun _ t i => L.hv' i t) (fun x t i => (hb x t i).trans (L.hb' i t x)) ?_ hi
  intro x t y
  exact le_trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hb x t i)) (sq_nonneg _)) (hf x t y)

end Lamp
end LongTails.Proofs.PowerMarginLamp

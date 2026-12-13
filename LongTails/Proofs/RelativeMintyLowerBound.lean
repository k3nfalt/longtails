import LongTails.Proofs.SmoothConvexFiniteLowerBound
import LongTails.Proofs.FinitePrefixExpectation
import LongTails.TemplateLowerBound
import LongTails.Setups.RelativeQuasiStrongMonotone
import LongTails.Proofs.RelativeMintyField
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

namespace LongTails.Proofs.RelativeMintyBudget

open LongTails.Setups.RelativeQuasiStrongMonotone RelativeMintyField

variable {p : Params} {n : ℕ}

lemma valid_nonempty : ∃ p : Params, spec.valid p := by
  refine ⟨{ d := 1048576, x0 := 0, μ := 1, L := 8192, α := 1 / 2, R := 1, ε := 1 / 4 }, ?_⟩
  norm_num [spec]

def threshold (n : ℕ) := (Real.sqrt (n + 1 : ℝ))⁻¹

lemma threshold_pos (n : ℕ) : 0 < threshold n := by
  unfold threshold
  positivity

lemma threshold_sq (n : ℕ) : threshold n ^ 2 = (n + 1 : ℝ)⁻¹ := by
  rw [threshold, inv_pow, Real.sq_sqrt (by positivity)]

lemma threshold_le (n : ℕ) : threshold n ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact Real.one_le_sqrt.mpr (by simp)

def chain (hp : spec.valid p) (π : Fin (n + 1) ↪ Fin p.d) : Chain p.d n where
  π := π
  θ := threshold n
  H := 64 / p.α
  M := 128 / p.α ^ 2
  ht := (threshold_pos n).le
  ht1 := threshold_le n
  hsize := by rw [threshold_sq, mul_inv_cancel₀ (by positivity)]
  hH := by
    exact (le_div_iff₀ hp.2.1).mpr (by linarith [hp.2.2.1])
  hM := by
    exact (le_div_iff₀ (sq_pos_of_pos hp.2.1)).mpr (by nlinarith [hp.2.1, hp.2.2.1])
  hm := by ring

lemma enough (hp : spec.valid p)
    (hn : n ≤ ⌊(p.d * p.α ^ 2 : ℝ) ^ (1 / 3 : ℝ) / 128⌋₊) :
    2 * (n + 1 : ℝ) ^ 2 * ((2 * (64 / p.α)) ^ 2 / threshold n ^ 2) +
      (n + 1 : ℝ) ≤ p.d := by
  let t := (p.d * p.α ^ 2 : ℝ) ^ (1 / 3 : ℝ)
  have he : t ^ 3 = p.d * p.α ^ 2 := by
    simpa only [t, one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
      (n := 3) (by positivity : 0 ≤ p.d * p.α ^ 2) (by decide)
  have hlo : 64 ≤ t := by
    by_contra! h
    have := pow_lt_pow_left₀ h (show 0 ≤ t by unfold t; positivity) (by decide : (3 : ℕ) ≠ 0)
    linarith [hp.2.2.2.2.2.2]
  have hcnt : 64 * (n + 1 : ℝ) ≤ t := by
    by_cases hz : n = 0
    · simpa [hz]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have h2 : (n : ℝ) ≤ t / 128 :=
      (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
    linarith
  have hc := pow_le_pow_left₀ (by positivity) hcnt 3
  rw [he] at hc
  have ha := hp.2.1
  have hs : p.α ^ 2 ≤ 1 := by nlinarith [hp.2.2.1]
  rw [threshold_sq]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
  rw [show (2 * (n + 1 : ℝ) ^ 2 * ((2 * (64 / p.α)) ^ 2 / (n + 1 : ℝ)⁻¹) +
      (n + 1 : ℝ)) * p.α ^ 2 = 32768 * (n + 1 : ℝ) ^ 3 + (n + 1 : ℝ) * p.α ^ 2 by
        field_simp
        ring]
  have hu : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ (by simp : (1 : ℝ) ≤ n + 1) (by decide : 1 ≤ (3 : ℕ))
  linarith [mul_le_of_le_one_right (by positivity : 0 ≤ (n + 1 : ℝ)) hs,
    show (0 : ℝ) ≤ n by positivity]

end LongTails.Proofs.RelativeMintyBudget

end

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.RelativeMintyLowerBound

open LongTails.Setups.RelativeQuasiStrongMonotone RelativeMintyField RelativeMintyBudget

variable {p : Params} {n : ℕ}


def scale (p : Params) := p.R / (64 / p.α)

lemma scale_pos (hp : spec.valid p) : 0 < scale p := by
  have ha := hp.2.1
  have hr : 0 < p.R := by linarith [hp.2.2.2.2.1, hp.2.2.2.2.2.1]
  unfold scale
  positivity

def inst (p : Params) (q : Chain p.d n) :
    (EuclideanSpace ℝ (Fin p.d) → EuclideanSpace ℝ (Fin p.d)) × EuclideanSpace ℝ (Fin p.d) :=
  (fun x => (2 * p.μ * scale p) • q.field ((scale p)⁻¹ • (x - p.x0)),
    p.x0 + scale p • q.z)

def oracle (p : Params) (q : Chain p.d n) :=
  SmoothConvexFiniteLowerBound.oracle p.x0
    (fun x => (2 * p.μ * scale p) • q.reply ((scale p)⁻¹ • x))

lemma undo (hp : spec.valid p) (x : EuclideanSpace ℝ (Fin p.d)) (q : Chain p.d n) :
    x - (inst p q).2 = scale p • ((scale p)⁻¹ • (x - p.x0) - q.z) := by
  rw [smul_sub, smul_inv_smul₀ (scale_pos hp).ne']
  exact sub_add_eq_sub_sub _ _ _

lemma radius (hp : spec.valid p) (π : Fin (n + 1) ↪ Fin p.d) :
    scale p * (chain hp π).H = p.R :=
  div_mul_cancel₀ _ (ne_of_gt (by have := hp.2.1; positivity : 0 < 64 / p.α))

lemma admissible (hp : spec.valid p) (π : Fin (n + 1) ↪ Fin p.d) :
    spec.admissible p (inst p (chain hp π)) (oracle p (chain hp π)) := by
  let q := chain hp π
  have ha := hp.2.1
  have hμ := hp.1
  have hs := scale_pos hp
  have hL : 2 * p.μ * (1 + 4 * q.M) ≤ p.L := by
    change 2 * p.μ * (1 + 4 * (128 / p.α ^ 2)) ≤ p.L
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
    rw [show 2 * p.μ * (1 + 4 * (128 / p.α ^ 2)) * p.α ^ 2 =
        2 * p.μ * p.α ^ 2 + 1024 * p.μ by field_simp; ring]
    have hu : p.α ^ 2 ≤ 1 := by nlinarith [hp.2.2.1]
    linarith [hp.2.2.2.1, mul_le_of_le_one_right hμ.le hu]
  refine ⟨?_, ?_, ?_, ?_, fun x => (2 * p.μ * scale p) • q.reply ((scale p)⁻¹ • (x - p.x0)),
    ?_, fun _ _ _ => rfl⟩
  · change (2 * p.μ * scale p) • q.field ((scale p)⁻¹ • (p.x0 + scale p • q.z - p.x0)) = 0
    rw [add_sub_cancel_left, inv_smul_smul₀ hs.ne', q.root, smul_zero]
  · change ‖p.x0 - (p.x0 + scale p • q.z)‖ ≤ p.R
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs, q.z_norm]
    exact (radius hp π).le
  · intro x y
    change ‖(2 * p.μ * scale p) • q.field ((scale p)⁻¹ • (x - p.x0)) -
      (2 * p.μ * scale p) • q.field ((scale p)⁻¹ • (y - p.x0))‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply (mul_le_mul_of_nonneg_left (q.lip _ _) (by positivity : 0 ≤ 2 * p.μ * scale p)).trans
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    convert mul_le_mul_of_nonneg_right hL (norm_nonneg (x - y)) using 1
    field_simp
  · intro x
    change p.μ * ‖x - (inst p q).2‖ ^ 2 ≤
      ⟪(2 * p.μ * scale p) • q.field ((scale p)⁻¹ • (x - p.x0)), x - (inst p q).2⟫
    rw [undo hp, norm_smul, Real.norm_eq_abs, abs_of_pos hs, real_inner_smul_left,
      real_inner_smul_right]
    linarith [mul_le_mul_of_nonneg_left (q.qsm ((scale p)⁻¹ • (x - p.x0)))
      (by positivity : 0 ≤ p.μ * scale p ^ 2)]
  · intro x
    let y := (scale p)⁻¹ • (x - p.x0)
    change ‖(2 * p.μ * scale p) • q.reply y - (2 * p.μ * scale p) • q.field y‖ ≤
      p.α * ‖(2 * p.μ * scale p) • q.field y‖
    have he := q.relative p.α ha (by change 64 = p.α * (64 / p.α); field_simp)
      (by change 2 * (64 / p.α) = p.α * (128 / p.α ^ 2); field_simp; ring) y
    rw [← smul_sub, norm_smul, norm_smul, mul_left_comm p.α]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

lemma exists_failure (p : Params) (hp : spec.valid p) (n : ℕ)
    (hn : n ≤ ⌊(p.d * p.α ^ 2 : ℝ) ^ (1 / 3 : ℝ) / 128⌋₊)
    (A : Algorithm (EuclideanSpace ℝ (Fin p.d)) (EuclideanSpace ℝ (Fin p.d)) (EuclideanSpace ℝ (Fin p.d))) :
    ∃ (I : (EuclideanSpace ℝ (Fin p.d) → EuclideanSpace ℝ (Fin p.d)) ×
      EuclideanSpace ℝ (Fin p.d))
      (O : Oracle (EuclideanSpace ℝ (Fin p.d)) (EuclideanSpace ℝ (Fin p.d))),
      spec.admissible p I O ∧
      ¬ spec.successful p I
        (fun w : A.Seed × ((k : ℕ) → O.Seed k) => execute O A (fun _ => n) w.1 w.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  let H := 64 / p.α
  let B := 2 * H
  let θ := threshold n
  let D := 2 * (n + 1 : ℝ) ^ 2 * (B ^ 2 / θ ^ 2)
  have he := hp.2.2.2.2.1
  have hr := hp.2.2.2.2.2.1
  have hs := scale_pos hp
  have ha := hp.2.1
  have ht := threshold_pos n
  have hb : 0 < B := by unfold B H; positivity
  have hd : 0 < D := by unfold D θ; positivity
  let pre := fun π => (chain (n := n) hp π).preview
  let full := fun π => (chain (n := n) hp π).reply
  let loss := fun π (x : EuclideanSpace ℝ (Fin p.d)) => ‖scale p • (x - (chain (n := n) hp π).z)‖ ^ 2
  let query := fun s => (scale p)⁻¹ • ((A.query s).2 - p.x0)
  let output := fun s => (scale p)⁻¹ • (A.output s - p.x0)
  let update := fun s (v : EuclideanSpace ℝ (Fin p.d)) => A.update s ((2 * p.μ * scale p) • v)
  let P : ProbabilityMeasure (A.Seed × (ℕ → Unit)) :=
    ⟨(A.law : Measure A.Seed).prod (Measure.dirac (fun _ : ℕ => ())), inferInstance⟩
  have gap (π : Fin (n + 1) ↪ Fin p.d) (x : EuclideanSpace ℝ (Fin p.d))
      (hx : H / 2 ≤ ‖x - (chain hp π).z‖) : (p.R / 2) ^ 2 ≤ loss π x := by
    unfold loss
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have h : scale p * H = p.R := radius hp π
    exact pow_le_pow_left₀ (by linarith) (by linarith [mul_le_mul_of_nonneg_left hx hs.le]) 2
  have hds : D + ((n + 1 : ℕ) : ℝ) ≤ p.d := by
    rw [Nat.cast_add, Nat.cast_one]
    exact enough hp hn
  obtain ⟨π, hbad⟩ := FinitePrefixExpectation.exists_failure B θ D ((p.R / 2) ^ 2) (p.ε ^ 2)
    hb.le ht hd (sq_nonneg _) hds (by rw [Nat.cast_add, Nat.cast_one])
    (by nlinarith) pre full loss
    (by
      intro π ρ r x h
      simp only [pre, Chain.preview, Chain.c, chain, Chain.take_eq π ρ r h])
    (fun π r x h => (chain hp π).preview_eq r x h)
    (fun _ _ => sq_nonneg _)
    (by
      intro π x h
      apply gap
      have hh := PiLp.norm_apply_le (x - (chain hp π).z) (π (Fin.last n))
      simp only [Real.norm_eq_abs, PiLp.sub_apply, Chain.z, Chain.j, chain,
        PiLp.single_apply, ↓reduceIte] at hh
      change H / 2 ≤ ‖x - EuclideanSpace.single (π (Fin.last n)) H‖
      have hH : 64 ≤ H := (chain hp π).hH
      change |x (π (Fin.last n)) - H| ≤ ‖x - EuclideanSpace.single (π (Fin.last n)) H‖ at hh
      have hθ : θ ≤ 1 := threshold_le _
      linarith [le_abs_self (x (π (Fin.last n))), neg_le_abs (x (π (Fin.last n)) - H)])
    (by
      intro π x h
      apply gap
      have hh := norm_sub_norm_le x (chain hp π).z
      rw [(chain hp π).z_norm] at hh
      change ‖x‖ - H ≤ _ at hh
      unfold B at h
      linarith [show 64 ≤ H from (chain hp π).hH])
    query output update (fun w : A.Seed × (ℕ → Unit) => A.initial w.1) P
  let q := chain hp π
  refine ⟨inst p q, oracle p q, admissible hp π, ?_⟩
  have hout : (fun w : A.Seed × (ℕ → Unit) =>
      ‖execute (oracle p q) A (fun _ => n) w.1 w.2 - (inst p q).2‖ ^ 2) =
      fun w => loss π (output ((fun s => update s (full π (query s)))^[n] (A.initial w.1))) := by
    funext w
    rw [undo hp]
    unfold oracle
    rw [SmoothConvexFiniteLowerBound.execute_translated]
  change ¬ (Integrable (fun w : A.Seed × (ℕ → Unit) =>
    ‖execute (oracle p q) A (fun _ => n) w.1 w.2 - (inst p q).2‖ ^ 2) (P : Measure _) ∧
    (∫ w : A.Seed × (ℕ → Unit),
      ‖execute (oracle p q) A (fun _ => n) w.1 w.2 - (inst p q).2‖ ^ 2 ∂(P : Measure _)) ≤ p.ε ^ 2)
  rw [hout]
  exact hbad

end LongTails.Proofs.RelativeMintyLowerBound

end

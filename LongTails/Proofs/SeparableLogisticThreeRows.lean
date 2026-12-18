import LongTails.Proofs.SeparableLogisticActiveData
import LongTails.Proofs.SeparableLogisticReplication
import LongTails.Proofs.SeparableLogisticPairRuns.Scalar

namespace LongTails.Proofs.SeparableLogisticThreeRows

open Real Set SeparableLogisticInstances SeparableLogisticExecution SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticSquare
open scoped RealInnerProductSpace

lemma sigmoid_eq (x : ℝ) : Real.sigmoid (-x) = SeparableLogisticPairRuns.wt x := by
  rw [Real.sigmoid_def, neg_neg, SeparableLogisticPairRuns.wt, one_div]

structure Frame where
  δ : ℝ
  θ : ℝ
  k : ℝ
  s : ℝ

structure State where
  lam : ℝ
  E : ℝ
  h : ℝ

namespace Frame

variable (f : Frame)

def a : ℝ := 1 - f.δ
def b : ℝ := f.θ + f.k * f.δ
def m : ℝ := 1 - f.a^2
def d : ℝ := f.a * f.θ - f.k * f.δ
def z : ℝ := f.b^2 + f.k^2 * f.m + f.s

structure Valid : Prop where
  δ_pos : 0 < f.δ
  δ_le : f.δ ≤ 1
  θ_nonneg : 0 ≤ f.θ
  k_nonneg : 0 ≤ f.k
  s_pos : 0 < f.s
  short : f.z ≤ 1

def score (w : State) : Fin 3 → ℝ :=
  ![w.lam + w.E, w.E - f.a * w.lam, w.h - f.b * w.lam - (f.θ + 2 * f.k) * w.E]

noncomputable def weight (B : ℝ) (w : State) (i : Fin 3) : ℝ :=
  Real.sigmoid (-(B * f.score w i))

noncomputable def next (B : ℝ) (w : State) : State :=
  ⟨w.lam + f.weight B w 0 - f.weight B w 1 - f.θ * f.weight B w 2,
    w.E + f.δ * (f.weight B w 1 - f.k * f.weight B w 2), w.h + f.s * f.weight B w 2⟩

noncomputable def orbit (B : ℝ) (t : ℕ) : State := (f.next B)^[t] ⟨0, 0, 0⟩

lemma orbit_succ (B : ℝ) (t : ℕ) : f.orbit B (t + 1) = f.next B (f.orbit B t) :=
  Function.iterate_succ_apply' _ _ _

def gram : Fin 3 → Fin 3 → ℝ := ![![1, -f.a, -f.b], ![-f.a, 1, f.d], ![-f.b, f.d, f.z]]

lemma score_next (B : ℝ) (w : State) (i : Fin 3) :
    f.score (f.next B w) i = f.score w i + ∑ j, f.weight B w j * f.gram j i := by
  rw [Fin.sum_univ_three]
  generalize e : f.weight B w = u
  fin_cases i <;> simp [score, next, gram, e, d, z, m, a, b] <;> ring

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def vec (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

lemma dot (x y z a b c : ℝ) : ⟪vec x y z, vec a b c⟫ = x * a + y * b + z * c := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

noncomputable def row : Fin 3 → Space :=
  ![vec 1 0 0, vec (-f.a) √f.m 0, vec (-f.b) (-f.k * √f.m) √f.s]

variable {f}

lemma Valid.m_nonneg (V : f.Valid) : 0 ≤ f.m := by
  have := V.δ_pos
  have := V.δ_le
  unfold m a
  nlinarith

lemma row_gram (V : f.Valid) (i j : Fin 3) : ⟪f.row i, f.row j⟫ = f.gram i j := by
  have M := mul_self_sqrt V.m_nonneg
  have S := mul_self_sqrt V.s_pos.le
  have D : f.a * f.b - f.k * f.m = f.d := by unfold d m b a; ring
  have M' : f.m = 1 - f.a^2 := rfl
  fin_cases i <;> fin_cases j <;> refine (dot _ _ _ _ _ _).trans ?_
  · change _ = (1:ℝ); ring
  · change _ = -f.a; ring
  · change _ = -f.b; ring
  · change _ = -f.a; ring
  · change _ = (1:ℝ); linear_combination M + M'
  · change _ = f.d; linear_combination D - f.k * M
  · change _ = -f.b; ring
  · change _ = f.d; linear_combination D - f.k * M
  · change _ = f.b^2 + f.k^2 * f.m + f.s; linear_combination f.k^2 * M + S

variable (f) in
noncomputable def bary : Fin 3 → ℝ :=
  let t := (1 + f.θ + 2 * f.k) / f.s
  let u := 1 / f.δ + f.k * t
  ![1 + f.a * u + f.b * t, u, t]

lemma bary_gram (V : f.Valid) (i : Fin 3) : ∑ j, f.bary j * f.gram j i = 1 := by
  have e := V.δ_pos.ne'
  have s := V.s_pos.ne'
  fin_cases i <;> simp [bary, gram, d, z, m, a, b, Fin.sum_univ_three] <;> field_simp <;> ring

lemma bary_sum (V : f.Valid) :
    ∑ j, f.bary j = 2 / f.δ + (1 + f.θ + 2 * f.k)^2 / f.s := by
  have e := V.δ_pos.ne'
  have s := V.s_pos.ne'
  simp [bary, a, b, Fin.sum_univ_three]
  field_simp
  ring

lemma bary_nonneg (V : f.Valid) (i : Fin 3) : 0 ≤ f.bary i := by
  have a0 : 0 ≤ f.a := sub_nonneg.mpr V.δ_le
  have d0 := V.δ_pos
  have t0 := V.θ_nonneg
  have k0 := V.k_nonneg
  have s0 := V.s_pos
  have b0 : 0 ≤ f.b := add_nonneg t0 (mul_nonneg k0 d0.le)
  have t : 0 ≤ (1 + f.θ + 2 * f.k) / f.s := by positivity
  have u : 0 ≤ 1 / f.δ + f.k * ((1 + f.θ + 2 * f.k) / f.s) := by positivity
  fin_cases i
  · change 0 ≤ 1 + f.a * (1 / f.δ + f.k * ((1 + f.θ + 2 * f.k) / f.s)) +
      f.b * ((1 + f.θ + 2 * f.k) / f.s)
    positivity
  · exact u
  · exact t

variable (f) in
noncomputable def centre : Space := ∑ i, f.bary i • f.row i

lemma centre_row (V : f.Valid) (i : Fin 3) : ⟪f.centre, f.row i⟫ = 1 := by
  simp only [centre, sum_inner, real_inner_smul_left, row_gram V]
  exact bary_gram V i

lemma centre_norm (V : f.Valid) :
    ‖f.centre‖^2 = 2 / f.δ + (1 + f.θ + 2 * f.k)^2 / f.s := by
  rw [← real_inner_self_eq_norm_sq, show ⟪f.centre, f.centre⟫ =
    ⟪f.centre, ∑ i, f.bary i • f.row i⟫ from rfl, inner_sum]
  simp only [real_inner_smul_right, centre_row V, mul_one]
  exact bary_sum V

variable {p : Params}

noncomputable def ind (hn : (p.n : ℕ) = 3) : Fin 3 ≃ Fin p.n := finCongr hn.symm

noncomputable def embed (hn : (p.n : ℕ) = 3) : Space →ₗᵢ[ℝ] Point p :=
  SeparableLogisticReplication.embed (p := ⟨3, 0, 0, 0⟩) (ind hn).toEmbedding

variable (f) in
noncomputable def data (hn : (p.n : ℕ) = 3) : Data p :=
  ⟨fun i => p.R • embed hn (f.row ((ind hn).symm i)), fun _ => true⟩

lemma signed_data (hn : (p.n : ℕ) = 3) (i : Fin p.n) :
    signed (f.data hn) i = p.R • embed hn (f.row ((ind hn).symm i)) := rfl

lemma row_norm (V : f.Valid) (i : Fin 3) : ‖f.row i‖ ≤ 1 := by
  have e : ‖f.row i‖^2 = f.gram i i := by rw [← real_inner_self_eq_norm_sq, row_gram V]
  have g : f.gram i i ≤ 1 := by
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact V.short
  nlinarith [norm_nonneg (f.row i)]

lemma exact_data (V : f.Valid) (hn : (p.n : ℕ) = 3) (rp : 0 < p.R) (gp : 0 < p.γ)
    (cond : 2 / f.δ + (1 + f.θ + 2 * f.k)^2 / f.s = (p.R / p.γ)^2) :
    margin (f.data hn) = p.γ ∧ radius (f.data hn) = p.R := by
  let g := p.γ / p.R
  have g0 : 0 < g := div_pos gp rp
  have G : p.R * g = p.γ := by dsimp only [g]; field_simp
  have unit : (p.R / p.γ)^2 * g^2 = 1 := by dsimp only [g]; field_simp
  let u := g • embed hn f.centre
  have un : ‖u‖ = 1 := by
    have e : ‖u‖ = g * ‖f.centre‖ := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos g0, LinearIsometry.norm_map]
    have c := centre_norm V
    rw [cond] at c
    have : ‖u‖^2 = 1 := by rw [e, mul_pow, c, mul_comm]; exact unit
    nlinarith [norm_nonneg u]
  constructor
  · rw [← G]
    apply margin_of_barycenter (f.data hn) u (ind hn) (fun i => g^2 * f.bary i)
      (mul_nonneg rp.le g0.le) un
    · intro i
      rw [signed_data, real_inner_smul_right]
      dsimp only [u]
      rw [real_inner_smul_left, LinearIsometry.inner_map_map, centre_row V, mul_one]
    · exact fun i => mul_nonneg (sq_nonneg g) (bary_nonneg V i)
    · rw [← Finset.mul_sum, bary_sum V, cond, mul_comm]
      exact unit
    · simp only [signed_data, Equiv.symm_apply_apply, u, smul_smul]
      have e (i : Fin 3) : (g^2 * f.bary i * p.R) • embed hn (f.row i) =
          (p.R * g^2) • embed hn (f.bary i • f.row i) := by
        rw [map_smul, smul_smul]; congr 1; ring
      simp only [e, ← Finset.smul_sum, ← map_sum, centre]
      congr 1; ring
  · have size (i : Fin 3) : ‖p.R • embed hn (f.row i)‖ = p.R * ‖f.row i‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos rp, LinearIsometry.norm_map]
    refine radius_of_witness _ (fun i => ?_) ((ind hn) 0) ?_
    · change ‖p.R • embed hn (f.row _)‖ ≤ p.R
      rw [size]
      exact mul_le_of_le_one_right rp.le (row_norm V _)
    · change p.R ≤ ‖p.R • embed hn (f.row ((ind hn).symm ((ind hn) 0)))‖
      have e : ‖f.row 0‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq, row_gram V]; rfl
      have : ‖f.row 0‖ = 1 := by nlinarith [norm_nonneg (f.row 0)]
      rw [Equiv.symm_apply_apply, size, this, mul_one]

lemma observed (V : f.Valid) (hn : (p.n : ℕ) = 3) (rp : 0 < p.R) {B η : ℝ}
    (rate : 3 * B = η * p.R^2) (t : ℕ) (i : Fin 3) :
    ⟪(step (f.data hn) η)^[t] 0, signed (f.data hn) (ind hn i)⟫ =
      B * f.score (f.orbit B t) i := by
  let x := fun i : Fin p.n => embed hn (f.row ((ind hn).symm i))
  have n3 : (p.n : ℝ) = 3 := by exact_mod_cast hn
  have e : η = B * (p.n : ℝ) / p.R^2 := by
    rw [n3, eq_div_iff (by positivity)]; linarith
  have G (i j : Fin 3) : ⟪x (ind hn i), x (ind hn j)⟫ = f.gram i j := by
    dsimp only [x]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, LinearIsometry.inner_map_map, row_gram V]
  have path (t : ℕ) : ∀ i, ⟪point x B t, x (ind hn i)⟫ = f.score (f.orbit B t) i := by
    induction t with
    | zero => intro i; fin_cases i <;> simp [point, orbit, score]
    | succ t ih =>
      intro i
      rw [orbit_succ, score_next]
      change ⟪point x B t + _, x (ind hn i)⟫ = _
      rw [inner_add_left, sum_inner, ih]
      simp only [real_inner_smul_left]
      rw [← (ind hn).sum_comp (fun a => Real.sigmoid (-(B * ⟪point x B t, x a⟫)) *
        ⟪x a, x (ind hn i)⟫)]
      simp only [G, ih]
      rfl
  rw [e, SeparableLogisticNormalization.path_scaled (f.data hn) x rp.ne' (signed_data hn),
    SeparableLogisticNormalization.score_scaled (f.data hn) x rp.ne' (signed_data hn) B, path]

theorem misses (V : f.Valid) (hn : (p.n : ℕ) = 3) (rp : 0 < p.R) (gp : 0 < p.γ) {B η : ℝ}
    (rate : 3 * B = η * p.R^2)
    (cond : 2 / f.δ + (1 + f.θ + 2 * f.k)^2 / f.s = (p.R / p.γ)^2) :
    ∃ D : Instance p, ∀ t, (∀ j ≤ t, ∃ i, 3 * p.ε < f.weight B (f.orbit B j) i) →
      p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  refine ⟨⟨f.data hn, exact_data V hn rp gp cond⟩, fun t live => ?_⟩
  have n3 : (p.n : ℝ) = 3 := by exact_mod_cast hn
  have fail (j : ℕ) (hj : j ≤ t) : p.ε < loss (f.data hn) ((step (f.data hn) η)^[j] 0) := by
    obtain ⟨i, q⟩ := live j hj
    have cost := SeparableLogisticActiveData.row_loss (f.data hn)
      ((step (f.data hn) η)^[j] 0) (ind hn i)
    rw [n3, observed V hn rp rate] at cost
    have := SeparableLogisticActiveData.sigmoid_le_loss (B * f.score (f.orbit B j) i)
    unfold weight at q
    linarith
  rw [stopped_of_miss (f.data hn) η t fun i hi => fail i hi.le]
  exact fail t le_rfl

end Frame

end LongTails.Proofs.SeparableLogisticThreeRows

import LongTails.Proofs.SeparableLogisticActiveData
import LongTails.Proofs.SeparableLogisticReplication
import LongTails.Proofs.SeparableLogisticPairRuns.Middle
import LongTails.Proofs.SeparableLogisticLargeRuns.Blocks

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set SeparableLogisticInstances SeparableLogisticExecution SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticSquare
open scoped RealInnerProductSpace

lemma sigmoid_eq (x : ℝ) : Real.sigmoid (-x) = SeparableLogisticPairRuns.wt x := by
  rw [Real.sigmoid_def, neg_neg, SeparableLogisticPairRuns.wt, one_div]

namespace Frame

variable (f : Frame)

structure Valid : Prop where
  a_nonneg : 0 ≤ f.a
  d_pos : 0 < f.d
  s_pos : 0 < f.s
  short : f.a^2 + 4*f.d + f.s ≤ 1

def gram : Fin 3 → Fin 3 → ℝ :=
  ![![1, -f.a, -f.a], ![-f.a, f.a^2 + f.d, f.a^2 - 2*f.d],
    ![-f.a, f.a^2 - 2*f.d, f.a^2 + 4*f.d + f.s]]

lemma score_next (B : ℝ) (w : State) (i : Fin 3) :
    f.score (f.next B w) i = f.score w i + ∑ j, f.weight B w j * f.gram j i := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [score, next, gram, weight, State.x, State.u, State.p, State.q, State.r] <;> ring

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def vec (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

lemma dot (x y z a b c : ℝ) : ⟪vec x y z, vec a b c⟫ = x * a + y * b + z * c := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

noncomputable def row : Fin 3 → Space :=
  ![vec 1 0 0, vec (-f.a) √f.d 0, vec (-f.a) (-2 * √f.d) √f.s]

variable {f}

lemma row_gram (V : f.Valid) (i j : Fin 3) : ⟪f.row i, f.row j⟫ = f.gram i j := by
  have M := mul_self_sqrt V.d_pos.le
  have S := mul_self_sqrt V.s_pos.le
  fin_cases i <;> fin_cases j <;> refine (dot _ _ _ _ _ _).trans ?_ <;>
    simp [gram] <;> linarith only [M, S]

variable (f) in
noncomputable def bary : Fin 3 → ℝ :=
  let t := 3 * (1+f.a) / f.s
  let u := (1+f.a) / f.d + 2*t
  ![1 + f.a * (u+t), u, t]

lemma bary_gram (V : f.Valid) (i : Fin 3) : ∑ j, f.bary j * f.gram j i = 1 := by
  have e := V.d_pos.ne'
  have s := V.s_pos.ne'
  fin_cases i <;> simp [bary, gram, Fin.sum_univ_three] <;> field_simp <;> ring

lemma bary_sum (V : f.Valid) :
    ∑ j, f.bary j = 1 + (1+f.a)^2 / f.d + 9*(1+f.a)^2 / f.s := by
  have e := V.d_pos.ne'
  have s := V.s_pos.ne'
  simp [bary, Fin.sum_univ_three]
  field_simp
  ring

lemma bary_nonneg (V : f.Valid) (i : Fin 3) : 0 ≤ f.bary i := by
  have a0 := V.a_nonneg
  have d0 := V.d_pos
  have s0 := V.s_pos
  fin_cases i <;> simp [bary] <;> positivity

variable (f) in
noncomputable def centre : Space := ∑ i, f.bary i • f.row i

lemma centre_row (V : f.Valid) (i : Fin 3) : ⟪f.centre, f.row i⟫ = 1 := by
  simp only [centre, sum_inner, real_inner_smul_left, row_gram V]
  exact bary_gram V i

lemma centre_norm (V : f.Valid) :
    ‖f.centre‖^2 = 1 + (1+f.a)^2 / f.d + 9*(1+f.a)^2 / f.s := by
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
    · change f.a^2 + f.d ≤ 1
      linarith only [V.short, V.d_pos, V.s_pos]
    · exact V.short
  nlinarith [norm_nonneg (f.row i)]

lemma exact_data (V : f.Valid) (hn : (p.n : ℕ) = 3) (rp : 0 < p.R) (gp : 0 < p.γ)
    (cond : 1 + (1+f.a)^2 / f.d + 9*(1+f.a)^2 / f.s = (p.R / p.γ)^2) :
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
    | zero => intro i; fin_cases i <;> simp [point, orbit, score, State.x, State.u]
    | succ t ih =>
      intro i
      rw [orbit_succ, score_next]
      change ⟪point x B t + _, x (ind hn i)⟫ = _
      rw [inner_add_left, sum_inner, ih]
      simp only [real_inner_smul_left]
      rw [← (ind hn).sum_comp (fun a => Real.sigmoid (-(B * ⟪point x B t, x a⟫)) *
        ⟪x a, x (ind hn i)⟫)]
      simp only [G, ih, sigmoid_eq]
      rfl
  rw [e, SeparableLogisticNormalization.path_scaled (f.data hn) x rp.ne' (signed_data hn),
    SeparableLogisticNormalization.score_scaled (f.data hn) x rp.ne' (signed_data hn) B, path]

theorem misses (V : f.Valid) (hn : (p.n : ℕ) = 3) (rp : 0 < p.R) (gp : 0 < p.γ) {B η : ℝ}
    (rate : 3 * B = η * p.R^2)
    (cond : 1 + (1+f.a)^2 / f.d + 9*(1+f.a)^2 / f.s = (p.R / p.γ)^2) :
    ∃ D : Instance p, ∀ t, (∀ j ≤ t, ∃ i, 3 * p.ε < f.weight B (f.orbit B j) i) →
      p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  refine ⟨⟨f.data hn, exact_data V hn rp gp cond⟩, fun t live => ?_⟩
  have n3 : (p.n : ℝ) = 3 := by exact_mod_cast hn
  have fail (j : ℕ) (hj : j ≤ t) : p.ε < loss (f.data hn) ((step (f.data hn) η)^[j] 0) := by
    obtain ⟨i, q⟩ := live j hj
    have cost := SeparableLogisticActiveData.row_loss (f.data hn)
      ((step (f.data hn) η)^[j] 0) (ind hn i)
    rw [n3, observed V hn rp rate] at cost
    rw [sigmoid_eq] at cost
    unfold weight at q
    linarith
  rw [stopped_of_miss (f.data hn) η t fun i hi => fail i hi.le]
  exact fail t le_rfl

end Frame

theorem Plan.realize (F : Plan) {p : Params} (hn : (p.n : ℕ) = 3)
    (rp : 0 < p.R) (gp : 0 < p.γ) {η : ℝ} (rate : 3 * F.B = η * p.R^2)
    (cond : F.c = (p.R / p.γ)^2) (risk : p.ε * F.H^2 ≤ 1) {a : ℝ} (ha : a ∈ Range)
    {T : ℕ} (hT : F.c*F.H/10^74 ≤ T) (past : F.Past T a) :
    ∃ D : Instance p, ∀ t : ℕ, (t:ℝ) < F.c*F.H/10^74 →
      p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  have V : (F.frame a).Valid := by
    refine ⟨by change 0 ≤ a; linarith only [ha.1], F.d0, F.S_pos ha, ?_⟩
    change a^2 + 4*F.d + F.S a ≤ 1
    nlinarith only [ha.1, ha.2, F.thin, F.S_le ha]
  have e : 9*(1+a)^2 / F.S a = F.denom a := by
    have ap : 0 < 1+a := by linarith only [ha.1]
    have den := F.denom_pos ha
    unfold Plan.S
    field_simp
  obtain ⟨D, miss⟩ := Frame.misses V hn rp gp rate (by
    change 1 + (1+a)^2 / F.d + 9*(1+a)^2 / F.S a = _
    rw [e, ← cond, Plan.denom]; ring)
  have small : 3*p.ε ≤ 3/F.H^2 := by
    rw [le_div_iff₀ (pow_pos F.H0 2)]
    linarith only [risk]
  refine ⟨D, fun t ht => miss t fun j hj => ?_⟩
  have h : t < T := by exact_mod_cast ht.trans_le hT
  rcases past j (hj.trans_lt h) with live | live
  · exact ⟨0, small.trans_lt live⟩
  · exact ⟨1, small.trans_lt live⟩

lemma three_rows {p : Params} (hn : (p.n : ℕ) = 3) (rp : 0 < p.R) (gp : 0 < p.γ)
    {B c H η : ℝ} (cg : c = (p.R / p.γ)^2) (scale : p.ε * H^2 ≤ 1)
    (big : 10^200 ≤ H) (hc : H ≤ c) (low : H ≤ 10^28 * B) (rate : 3 * B = η * p.R^2) :
    ∃ D : Instance p, ∀ t : ℕ, (t:ℝ) < c * H / 10^74 →
      p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  have H0 : 0 < H := by linarith
  have c0 := H0.trans_le hc
  rcases le_total (10^36 * B) (c*log H) with mid | large
  · let F : Plan := ⟨H,c,B,4/c,big,hc,low,(div_mul_cancel₀ _ c0.ne').ge,
      (div_le_iff₀ c0).mpr (by linarith only [big,hc])⟩
    have M : Medium F := ⟨div_mul_cancel₀ _ c0.ne',mid⟩
    obtain ⟨t,ht,a,h,k⟩ := M.alive
    exact F.realize hn rp gp rate cg scale h ht k
  · have w : 4 ≤ 10^44/H*c := by
      rw [div_mul_eq_mul_div,le_div_iff₀ H0]
      linarith only [big,hc]
    let F : Plan := ⟨H,c,B,10^44/H,big,hc,low,w,(div_le_iff₀ H0).mpr (by linarith only [big])⟩
    have G : SeparableLogisticLargeRuns.Large F := ⟨div_mul_cancel₀ _ H0.ne',large⟩
    obtain ⟨t,ht,a,h,k⟩ := SeparableLogisticLargeRuns.alive G
    exact F.realize hn rp gp rate cg scale h ht k

end LongTails.Proofs.SeparableLogisticPairRuns

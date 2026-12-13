module

public import LongTails.Proofs.RelativeSpectralModel
public import LongTails.Proofs.RelativeBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section

open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeMask

open RelativeSpectralModel RelativeBlocks

noncomputable section

variable {d m T : ℕ} {μ L R α β δ : ℝ} (M : Model d T μ L β R)
  (v : Fin (2 * d) → D m) (hv : ∀ i, ‖v i‖ = 1)

def encode (x : H d) := liftVec v (M.axes.repr x)

def decode (x : Space (2 * d) m) := M.axes.repr.symm (project v x)

def estimate (δ : ℝ) (x : Space (2 * d) m) := M.axes.repr.symm (soft v δ x)

def F (x : Space (2 * d) m) :=
  encode M v (M.A (decode M v x - M.x)) + L • perp v x

def correct (u : H d) := M.B (u - M.x) - L • u

def G (δ : ℝ) (x : Space (2 * d) m) :=
  L • x + encode M v (correct M (estimate M v δ x))

lemma B_bound (hβ : β ≤ 1) (u : H d) : ‖M.B u‖ ≤ L * ‖u‖ := by
  have hh := (M.approx u).trans (mul_le_of_le_one_left (norm_nonneg _) hβ)
  linarith [M.bound u, norm_sub_norm_le (M.B u) (M.A u)]

lemma correct_sub (x y : H d) :
    correct M x - correct M y = M.B (x - y) - L • (x - y) := by
  unfold correct
  rw [map_sub, map_sub, map_sub, smul_sub]
  abel

lemma correct_lip (hL : 0 ≤ L) (hβ : β ≤ 1) (x y : H d) :
    ‖correct M x - correct M y‖ ≤ 2 * L * ‖x - y‖ := by
  rw [correct_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hL]
  linarith [B_bound M hβ (x - y)]

lemma F_sub (x y : Space (2 * d) m) :
    F M v x - F M v y =
      encode M v (M.A (decode M v (x - y))) + L • perp v (x - y) := by
  simp only [F, encode, decode, map_sub, smul_sub]
  abel

include hv

lemma encode_norm (u : H d) : ‖encode M v u‖ = ‖u‖ := by
  rw [encode, lift_norm v hv, LinearIsometryEquiv.norm_map]

lemma root :
    F M v (encode M v M.x) = 0 ∧ ‖encode M v M.x‖ = R := by
  constructor
  · simp only [F, decode, encode, perp_apply, retract v hv,
      LinearIsometryEquiv.symm_apply_apply, sub_self, map_zero, smul_zero, add_zero]
  · rw [encode_norm M v hv, M.radius]

lemma monotone (hμ : 0 ≤ μ) (hL : 0 ≤ L) (x y : Space (2 * d) m) :
    0 ≤ ⟪F M v x - F M v y, x - y⟫ := by
  rw [F_sub, inner_add_left, real_inner_smul_left]
  let z := x - y
  have he : ⟪perp v z, z⟫ = ‖perp v z‖ ^ 2 := by
    have hh := orth v hv (project v z) z
    rw [real_inner_comm] at hh
    conv_lhs => rhs; rw [show z = perp v z + liftVec v (project v z) by rw [perp_apply]; abel]
    rw [inner_add_right, hh, add_zero, real_inner_self_eq_norm_sq]
  have hh : ⟪encode M v (M.A (decode M v z)), z⟫ = ⟪decode M v z, M.A (decode M v z)⟫ := by
    rw [encode, RelativeBlocks.adjoint, real_inner_comm]
    have h := M.axes.repr.inner_map_map (decode M v z) (M.A (decode M v z))
    unfold decode at *
    simpa using h
  rw [hh, he]
  exact add_nonneg ((mul_nonneg hμ (sq_nonneg _)).trans (M.lower _))
    (mul_nonneg hL (sq_nonneg _))

lemma F_lip (hL : 0 ≤ L) (x y : Space (2 * d) m) :
    ‖F M v x - F M v y‖ ≤ L * ‖x - y‖ := by
  rw [F_sub, encode]
  apply le_of_sq_le_sq _ (by positivity)
  rw [split_norm v hv, LinearIsometryEquiv.norm_map, mul_pow, mul_pow,
    decompose v hv (x - y), mul_add]
  have h := M.bound (decode M v (x - y))
  unfold decode at *
  rw [LinearIsometryEquiv.norm_map] at h
  gcongr
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by nlinarith [norm_nonneg (project v (x - y))]) _

lemma G_lip (hL : 0 ≤ L) (hβ : β ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (x y : Space (2 * d) m) :
    ‖G M v δ x - G M v δ y‖ ≤ 10 * L * ‖x - y‖ := by
  have h : ‖estimate M v δ x - estimate M v δ y‖ ≤ 4 * ‖x - y‖ := by
    rw [estimate, estimate, ← map_sub, LinearIsometryEquiv.norm_map]
    exact soft_lip v hv hδ hδ1 _ _
  have he : ∀ a b, encode M v a - encode M v b = encode M v (a - b) := by
    intros
    simp [encode]
  rw [G, G, add_sub_add_comm, ← smul_sub, he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hL, encode_norm M v hv]
  have hc := (correct_lip M hL hβ (estimate M v δ x) (estimate M v δ y)).trans
    (mul_le_mul_of_nonneg_left h (by positivity))
  linarith [mul_nonneg hL (norm_nonneg (x - y))]

lemma F_norm (x : Space (2 * d) m) :
    ‖F M v x‖ ^ 2 = ‖M.A (decode M v x - M.x)‖ ^ 2 + (L * ‖perp v x‖) ^ 2 := by
  rw [F, encode, split_norm v hv, LinearIsometryEquiv.norm_map]

omit hv in
lemma estimate_error (hδ : 0 ≤ δ) (x : Space (2 * d) m) :
    ‖estimate M v δ x - decode M v x‖ ≤ δ * ‖perp v x‖ := by
  rw [estimate, decode, ← map_sub, LinearIsometryEquiv.norm_map]
  exact soft_error v hδ _

lemma relative (hL : 0 ≤ L) (hβ : β ≤ 1) (hδ : 0 ≤ δ)
    (hα : 0 ≤ α) (hbudget : β ^ 2 + (2 * δ) ^ 2 ≤ α ^ 2)
    (x : Space (2 * d) m) :
    ‖G M v δ x - F M v x‖ ≤ α * ‖F M v x‖ := by
  let u := decode M v x
  let w := estimate M v δ x
  have he : G M v δ x - F M v x =
      encode M v ((correct M w - correct M u) + (M.B (u - M.x) - M.A (u - M.x))) := by
    change L • x + encode M v (correct M w) -
        (encode M v (M.A (u - M.x)) + L • perp v x) = _
    have hu : encode M v u = liftVec v (project v x) := by simp [encode, u, decode]
    have hu' : encode M v (correct M u) = encode M v (M.B (u - M.x)) -
        L • liftVec v (project v x) := by
      rw [← hu]
      simp only [correct, encode, map_sub, map_smul]
    have hadd : ∀ a b, encode M v (a + b) = encode M v a + encode M v b :=
      fun _ _ => by simp [encode]
    have hsub : ∀ a b, encode M v (a - b) = encode M v a - encode M v b :=
      fun _ _ => by simp [encode]
    rw [hadd, hsub, hsub, hu', perp_apply, smul_sub]
    abel
  rw [he, encode_norm M v hv]
  have hc := (correct_lip M hL hβ w u).trans
    (mul_le_mul_of_nonneg_left (estimate_error M v hδ x) (by positivity))
  let a := ‖M.A (u - M.x)‖
  let b := L * ‖perp v x‖
  calc
    _ ≤ 2 * δ * b + β * a := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (M.approx _))
      unfold b
      linarith
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, F_norm M v hv]
      change _ ≤ α ^ 2 * (a ^ 2 + b ^ 2)
      nlinarith only [sq_nonneg (β * b - 2 * δ * a),
        mul_le_mul_of_nonneg_right hbudget (add_nonneg (sq_nonneg a) (sq_nonneg b))]

lemma missed (hμ : 0 ≤ μ) (hL : μ ≤ L) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {t : ℕ} (ht : t ≤ T) {x : Space (2 * d) m}
    (hu : estimate M v δ x ∈ M.K t) : μ * R / 4 ≤ ‖F M v x‖ := by
  let u := decode M v x - M.x
  have hm := M.missed ht hu
  have hd : R / 2 ≤ ‖u‖ + ‖perp v x‖ := by
    have he := (estimate_error M v hδ x).trans (mul_le_of_le_one_left (norm_nonneg _) hδ1)
    have hh := norm_sub_le_norm_sub_add_norm_sub (estimate M v δ x) (decode M v x) M.x
    unfold u
    linarith
  have ha : μ * ‖u‖ ≤ ‖M.A u‖ := by
    by_cases h : u = 0
    · simp [h]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
    nlinarith only [M.lower u, real_inner_le_norm u (M.A u)]
  have he : ‖F M v x‖ ^ 2 = ‖M.A u‖ ^ 2 + (L * ‖perp v x‖) ^ 2 := F_norm M v hv x
  have hh : ‖M.A u‖ ≤ ‖F M v x‖ :=
    le_of_sq_le_sq (by rw [he]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  have hk : L * ‖perp v x‖ ≤ ‖F M v x‖ :=
    le_of_sq_le_sq (by rw [he]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hd hμ, mul_le_mul_of_nonneg_right hL (norm_nonneg (perp v x))]

omit hv

open Classical in
def trunc (δ : ℝ) (t : ℕ) (x : Space (2 * d) m) : D (2 * d) :=
  WithLp.toLp 2 fun i => if M.Seen t i then soft v δ x i else 0

def reply (δ : ℝ) (t : ℕ) (x : Space (2 * d) m) :=
  L • x + encode M v (correct M (M.axes.repr.symm (trunc M v δ t x)))

lemma trunc_mem (δ : ℝ) (t : ℕ) (x : Space (2 * d) m) :
    M.axes.repr.symm (trunc M v δ t x) ∈ M.K t := by
  apply M.mem_K
  intro i hi
  simp [trunc, hi]

lemma reply_prefix (δ : ℝ) (t : ℕ) (ht : t < 2 * d) (x : Space (2 * d) m)
    (w : Fin (2 * d) → D m) (he : ∀ i, M.Seen (t + 1) i → v i = w i) :
    reply M v δ t x = reply M w δ t x := by
  classical
  have heq : trunc M v δ t x = trunc M w δ t x := by
    ext i
    by_cases h : M.Seen t i
    · have h' := he i ⟨Nat.lt_succ_of_lt h.1, h.2⟩
      simp only [trunc, WithLp.ofLp_toLp, h, ↓reduceIte, soft, perp_apply, PiLp.sub_apply,
        lift_apply, project_apply, h']
    · simp [trunc, h]
  let u := M.axes.repr.symm (trunc M w δ t x)
  have hu : u ∈ M.K t := trunc_mem M w δ t x
  have hc : correct M u ∈ M.K (t + 1) := by
    have hs : M.K t ≤ M.K (t + 1) :=
      Submodule.span_mono (Set.image_mono fun j hj => Nat.lt_succ_of_lt (show j.val < t from hj))
    exact Submodule.sub_mem _ (M.advance ht hu) (Submodule.smul_mem _ _ (hs hu))
  rw [reply, reply, heq]
  congr 1
  change liftVec v (M.axes.repr (correct M u)) = liftVec w (M.axes.repr (correct M u))
  apply PiLp.ext
  intro i
  rw [lift_apply, lift_apply]
  by_cases hi : M.Seen (t + 1) i
  · rw [he i hi]
  · rw [M.coord_zero hc hi, zero_smul, zero_smul]

include hv

lemma trunc_eq (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℕ) (x : Space (2 * d) m)
    (h : ∀ i, ¬M.Seen t i → |⟪v i, x i⟫| ≤ δ / 2 * ‖x i‖) :
    trunc M v δ t x = soft v δ x := by
  classical
  ext i
  by_cases hi : M.Seen t i
  · simp [trunc, hi]
  · simp [trunc, hi, soft_zero v hv hδ hδ1 x i (h i hi)]

lemma coupled (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℕ) (x : Space (2 * d) m)
    (h : ∀ i, ¬M.Seen t i → |⟪v i, x i⟫| ≤ δ / 2 * ‖x i‖) :
    reply M v δ t x = G M v δ x := by
  rw [reply, trunc_eq M v hv hδ hδ1 t x h]
  rfl

lemma terminal (hμ : 0 ≤ μ) (hL : μ ≤ L) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (t : ℕ) (ht : t ≤ T) (x : Space (2 * d) m)
    (h : ∀ i, ¬M.Seen t i → |⟪v i, x i⟫| ≤ δ / 2 * ‖x i‖) :
    μ * R / 4 ≤ ‖F M v x‖ := by
  apply missed M v hv hμ hL hδ hδ1 ht
  rw [estimate, ← trunc_eq M v hv hδ hδ1 t x h]
  exact trunc_mem M v δ t x

end

end LongTails.Proofs.RelativeMask

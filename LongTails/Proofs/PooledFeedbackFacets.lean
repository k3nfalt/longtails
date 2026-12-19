import LongTails.Proofs.PooledFeedbackEnvelope
import LongTails.Proofs.SmoothConvexFiniteChain
import LongTails.Setups.PooledErrorFeedback

open LongTails.Setups.PooledErrorFeedback
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PooledFeedback

noncomputable section

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Labels (d k : ℕ) := Fin (k+1) ↪ Fin d

structure Shape (k : ℕ) where
  L : ℝ
  R : ℝ
  a : ℝ
  δ : ℝ
  c : ℝ
  hL : 0 < L
  hR : 0 < R
  ha : 0 < a
  hδ : 0 < δ
  hc : 0 < c
  radius : ((k : ℝ) + 1) * a ^ 2 = (R / 2) ^ 2
  spacing : ((k : ℝ) + 1) * δ = a / 16
  width : 16 * c ≤ L * δ

namespace Shape

variable {k d : ℕ} (p : Shape k) (π : Labels d k)

def roof (n : ℕ) (x : Vec d) : ℝ :=
  max (2 * ‖x‖ - 2 * p.R) (max (-p.a)
    (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (k+1) =>
      if j.val < n then -x (π j) - 4 * p.δ * j.val else -p.a))

def base (n : ℕ) (x : Vec d) : ℝ := p.c * p.roof π n x

def field (n : ℕ) := direction p.L (p.base π n)

def obj := env p.L (p.base π (k+1))

lemma small : p.a ≤ p.R / 2 ∧ p.δ ≤ p.a / 16 := by
  have hh : p.a ^ 2 ≤ (p.R / 2) ^ 2 := by
    nlinarith only [p.radius, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg p.a)]
  constructor
  · nlinarith [p.hR, p.ha]
  · linarith only [p.spacing, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) p.hδ.le]

lemma wall (n : ℕ) (x : Vec d) : 2 * ‖x‖ - 2 * p.R ≤ p.roof π n x :=
  le_max_left _ _

lemma flat (n : ℕ) (x : Vec d) : -p.a ≤ p.roof π n x :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma facet (n : ℕ) (x : Vec d) (j : Fin (k+1)) (hj : j.val < n) :
    -x (π j) - 4 * p.δ * j.val ≤ p.roof π n x := by
  unfold roof
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (le_max_right _ _)
  exact le_trans (by simp [hj] : -x (π j) - 4 * p.δ * j.val ≤
    if j.val < n then -x (π j) - 4 * p.δ * j.val else -p.a)
    (Finset.le_sup' (fun i : Fin (k+1) => if i.val < n then
      -x (π i) - 4 * p.δ * i.val else -p.a) (Finset.mem_univ j))

lemma roof_le (n : ℕ) (x : Vec d) (b : ℝ) (hw : 2 * ‖x‖ - 2 * p.R ≤ b)
    (hf : -p.a ≤ b)
    (hs : ∀ j : Fin (k+1), j.val < n → -x (π j) - 4 * p.δ * j.val ≤ b) :
    p.roof π n x ≤ b := by
  refine max_le hw (max_le hf (Finset.sup'_le _ _ ?_))
  intro j _
  split
  · exact hs j (by assumption)
  · exact hf

lemma coord (x y : Vec d) (i : Fin d) : |x i - y i| ≤ ‖x - y‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) i

lemma model (n : ℕ) : Model p.L p.c (p.base π n) := by
  refine ⟨p.hL, p.hc, ⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ u v hu hv huv
    have hs : p.roof π n (u • x + v • y) ≤ u * p.roof π n x + v * p.roof π n y := by
      apply p.roof_le
      · have hn := norm_add_le (u • x) (v • y)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv] at hn
        linarith only [hn, mul_le_mul_of_nonneg_left (p.wall π n x) hu,
          mul_le_mul_of_nonneg_left (p.wall π n y) hv, congrArg (fun a => a * p.R) huv]
      · linarith only [mul_le_mul_of_nonneg_left (p.flat π n x) hu,
          mul_le_mul_of_nonneg_left (p.flat π n y) hv, congrArg (fun a => a * p.a) huv]
      · intro j hj
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_left (p.facet π n x j hj) hu,
          mul_le_mul_of_nonneg_left (p.facet π n y j hj) hv,
          congrArg (fun a => a * p.δ * j.val) huv]
    simp only [base, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hs p.hc.le]
  · intro x y
    have hs : p.roof π n x ≤ p.roof π n y + 2 * ‖x - y‖ := by
      apply p.roof_le
      · linarith only [norm_sub_norm_le x y, p.wall π n y]
      · linarith only [p.flat π n y, norm_nonneg (x-y)]
      · intro j hj
        linarith only [p.facet π n y j hj, (abs_le.mp (coord x y (π j))).1, norm_nonneg (x-y)]
    unfold base
    linarith only [mul_le_mul_of_nonneg_left hs p.hc.le]

lemma bound (n : ℕ) (x : Vec d) : ‖p.field π n x‖ ≤ 4 * p.c := by
  rw [field, direction, norm_smul, Real.norm_of_nonneg p.hL.le]
  exact (p.model π n).close x

lemma field_prefix (ρ : Labels d k) (n : ℕ)
    (he : ∀ j : Fin (k+1), j.val < n → π j = ρ j) :
    p.field π n = p.field ρ n := by
  have hb : p.base π n = p.base ρ n := by
    funext x
    unfold base roof
    congr 4
    funext j
    split
    · rw [he j (by assumption)]
    · rfl
  rw [field, field, hb]

end Shape

end

end LongTails.Proofs.PooledFeedback

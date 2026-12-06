import LongTails.Proofs.GaussNewton.LowerChain
import LongTails.Proofs.GaussNewtonMajorization

noncomputable section
namespace GaussNewton.Lower
open scoped RealInnerProductSpace Gradient
open InnerProductSpace

lemma nonnegative_gradient_bound {n : ℕ} (F : V n → ℝ) (g : V n → V n) {L : ℝ}
    (hL : 0 < L) (hF : ∀ x, HasGradientAt F (g x) x)
    (hl : ∀ x y, ‖g x-g y‖ ≤ L*‖x-y‖) (hpos : ∀ x, 0 ≤ F x) (x : V n) :
    ‖g x‖^2 ≤ 2*L*F x := by
  have ht := LongTails.Proofs.GaussNewtonMajorization.taylor_remainder F
    (fun y ↦ toDual ℝ _ (g y)) hL.le (fun y ↦ (hF y).hasFDerivAt)
    (fun y z ↦ by simpa [← map_sub] using hl y z) x ((-L⁻¹) • g x)
  rw [Real.norm_eq_abs] at ht
  have hb := (abs_le.mp ht).2
  simp [toDual_apply_apply, real_inner_smul_right,
    norm_smul, abs_of_pos hL] at hb
  have h := hpos (x + -((1/L) • g x))
  field_simp at hb
  nlinarith [mul_nonneg hL.le h, mul_nonneg (sq_nonneg L) h]

def normCoeff (r L b : ℝ) := min (1/L) (r/b)
def threeCoeff (r L b : ℝ) := r/(b+L*r)

def scalarNormModel {n : ℕ} (r L : ℝ) (g h : V n) := |r+⟪g,h⟫_ℝ|+L/2*‖h‖^2

def scalarThreeModel {n : ℕ} (r L : ℝ) (g h : V n) :=
  r/2+(r+⟪g,h⟫_ℝ)^2/(2*r)+L/2*‖h‖^2

private lemma normCandidate {r L b : ℝ} (hr : 0 < r) (hL : 0 < L) (hb : 0 < b) :
    let t := normCoeff r L b
    0 ≤ L*t ∧ L*t ≤ 1 ∧ 0 ≤ r - t*b ∧ (L*t)*(r-t*b) = r-t*b := by
  dsimp only
  unfold normCoeff
  rcases le_total (1/L) (r/b) with h | h
  · rw [min_eq_left h]
    have he : L*(1/L) = 1 := by field_simp
    rw [he]
    have hn := (le_div_iff₀ hb).mp h
    exact ⟨by norm_num, le_rfl, by linarith, by ring⟩
  · rw [min_eq_right h]
    have he : (r/b)*b = r := by field_simp
    rw [he, sub_self, mul_zero]
    exact ⟨by positivity, by linarith [(le_div_iff₀ hL).mp h], le_rfl, rfl⟩

theorem scalar_norm_min {n : ℕ} {r L : ℝ} {g : V n} (hr : 0 < r) (hL : 0 < L) (hg : g ≠ 0)
    (h : V n) :
    let t := normCoeff r L (‖g‖^2)
    scalarNormModel r L g ((-t) • g) + L/2 * ‖h + t • g‖^2 ≤ scalarNormModel r L g h := by
  let t := normCoeff r L (‖g‖^2)
  change scalarNormModel r L g ((-t) • g) + L/2*‖h+t • g‖^2 ≤ scalarNormModel r L g h
  obtain ⟨h0, h1, hres, hcomp⟩ := normCandidate hr hL (sq_pos_of_pos (norm_pos_iff.mpr hg))
  change 0 ≤ L*t at h0
  change L*t ≤ 1 at h1
  change 0 ≤ r-t*‖g‖^2 at hres
  change (L*t)*(r-t*‖g‖^2) = r-t*‖g‖^2 at hcomp
  have hs : L*t*(r+⟪g,h⟫_ℝ) ≤ |r+⟪g,h⟫_ℝ| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) h0).trans
      (by simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (r+⟪g,h⟫_ℝ)))
  have he (a : ℝ) : ‖a • g‖^2 = a^2*‖g‖^2 := by simp [norm_smul, mul_pow]
  simp only [scalarNormModel, real_inner_smul_right, real_inner_self_eq_norm_sq, neg_mul,
    ← sub_eq_add_neg, abs_of_nonneg hres, norm_add_sq_real, he, real_inner_comm h g]
  rw [real_inner_comm h g] at hs
  nlinarith

theorem scalar_three_min {n : ℕ} {r L : ℝ} {g : V n} (hr : 0 < r) (hL : 0 < L)
    (h : V n) :
    let t := threeCoeff r L (‖g‖^2)
    scalarThreeModel r L g ((-t) • g) + L/2*‖h+t • g‖^2 ≤ scalarThreeModel r L g h := by
  let t := threeCoeff r L (‖g‖^2)
  change scalarThreeModel r L g ((-t) • g) + L/2*‖h+t • g‖^2 ≤ scalarThreeModel r L g h
  have heq : t*(‖g‖^2 + L*r) = r := by
    unfold t threeCoeff
    field_simp [show 0 < ‖g‖^2 + L*r by positivity]
  have he (a : ℝ) : ‖a • g‖^2 = a^2*‖g‖^2 := by simp [norm_smul, mul_pow]
  simp only [scalarThreeModel, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_add_sq_real,
    he, real_inner_comm h g]
  field_simp
  nlinarith [congrArg (fun z : ℝ ↦ z * (⟪h,g⟫_ℝ + t*‖g‖^2)) heq,
    sq_nonneg (⟪h,g⟫_ℝ + t*‖g‖^2)]

theorem scalar_length_bounds {L r b : ℝ} (hL : 0 < L) (hb : 0 < b)
    (hr : b ≤ 2*L*r) : 1/2 ≤ L*normCoeff r L b ∧ 1/3 ≤ L*threeCoeff r L b := by
  have hr' : 0 < r := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hL.le h]
  constructor
  · unfold normCoeff
    rw [mul_min_of_nonneg _ _ hL.le, le_min_iff]
    constructor
    · field_simp
      linarith
    · field_simp
      linarith
  · unfold threeCoeff
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith

lemma min_of_growth {n : ℕ} {M : V n → ℝ} {t L : ℝ} {g h : V n}
    (hL : 0 < L) (hm : IsMinOn M Set.univ h)
    (hg : ∀ z, M ((-t) • g) + L/2*‖z+t • g‖^2 ≤ M z) : h = (-t) • g := by
  have hi := hm (Set.mem_univ ((-t) • g))
  change M h ≤ M ((-t) • g) at hi
  have hz : ‖h+t • g‖=0 := by
    by_contra hn
    nlinarith [mul_pos hL (sq_pos_of_ne_zero hn), hg h]
  simpa using eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hz)

theorem model_step_lower {n : ℕ} {r L ε : ℝ} {g hN hT : V n} (he : 0 < ε)
    (hL : 0 < L) (hr : 0 < r) (hb : ‖g‖^2 ≤ 2*L*r) (hg : 4*ε ≤ ‖g‖)
    (hn : IsMinOn (scalarNormModel r L g) Set.univ hN)
    (ht : IsMinOn (scalarThreeModel r L g) Set.univ hT) :
    2*ε ≤ L*‖hN‖ ∧ 4/3*ε ≤ L*‖hT‖ := by
  have gn : g ≠ 0 := norm_pos_iff.mp (by linarith)
  have ⟨a,b⟩ := scalar_length_bounds hL (sq_pos_of_pos (norm_pos_iff.mpr gn)) hb
  rw [min_of_growth hL hn (scalar_norm_min hr hL gn), min_of_growth hL ht (scalar_three_min hr hL)]
  have hn' : 0 ≤ normCoeff r L (‖g‖^2) := le_min (by positivity) (by positivity)
  have ht' : 0 ≤ threeCoeff r L (‖g‖^2) := div_nonneg hr.le (by positivity)
  simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hn', abs_of_nonneg ht']
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right a (norm_nonneg g),
    mul_le_mul_of_nonneg_right b (norm_nonneg g)]

end GaussNewton.Lower

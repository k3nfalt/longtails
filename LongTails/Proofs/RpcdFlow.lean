import LongTails.Proofs.RpcdGeometry
import LongTails.Proofs.RpcdOrders
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open Matrix Finset LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ}

lemma center_away (A : Hessian n) (x : Point n) {i : Fin n} {S : Finset (Fin n)}
    (hi : i ∉ S) : center A x S i = x i := by
  refine Eq.trans ?_ (expect_const (words_nonempty S) (x i))
  exact expect_congr rfl fun l hl => sweep_away A
    (fun hj => hi (((words_mem.mp hl).2 i).mp hj)) x

lemma center_last (A : Hessian n) (x : Point n) (S : Finset (Fin n)) (j : Fin n) :
    ∑ i ∈ S, (center A x S j - center A x (S.erase i) j) =
      ∑ i ∈ S, (if i = j then -A.mulVec (center A x (S.erase i)) i else 0) := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  let w (i : Fin n) := av (S.erase i) (fun l => sweep A x (i :: l) j)
  have he : center A x S j = (∑ i ∈ S, w i) / S.card :=
    (av_next h (fun l => sweep A x l j)).trans (expect_eq_sum_div_card _ _)
  have hs : ∑ _i ∈ S, center A x S j = ∑ i ∈ S, w i := by
    rw [sum_const, nsmul_eq_mul, he, mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr h).ne')]
  rw [sum_sub_distrib, hs, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hij : i = j
  · subst i
    simp only [↓reduceIte]
    unfold center
    rw [avgVec_mul]
    simp only [w, sweep, move_at, avgVec, av, expect_sub_distrib]
    ring
  · simp only [hij, ↓reduceIte, sub_eq_zero]
    exact expect_congr rfl fun l _ => move_away A (Ne.symm hij) _

def flow (A : Hessian n) (x : Point n) (t : ℝ) : Point n :=
  fun i => thin univ t (fun S => center A x S i)

def resid (A : Hessian n) (s : ℝ) (x : Point n) (t : ℝ) : Point n :=
  fun i => thin univ t (fun S => (gram A s).mulVec
    (center A x S - center A x (S.erase i)) i)

lemma flow_end (A : Hessian n) (x : Point n) : flow A x 1 = center A x univ := by
  ext i
  exact thin_one _ _

lemma flow_start (A : Hessian n) (x : Point n) : flow A x 0 = x := by
  ext i
  exact (thin_zero _ _).trans (center_away _ _ (notMem_empty _))

lemma flow_cont (A : Hessian n) (x : Point n) (i : Fin n) :
    Continuous (fun t => flow A x t i) :=
  continuous_iff_continuousAt.mpr fun t =>
    (thin_deriv univ t (fun S => center A x S i)).continuousAt

lemma flow_mat (A B : Hessian n) (x : Point n) (t : ℝ) (i : Fin n) :
    B.mulVec (flow A x t) i = thin univ t (fun S => B.mulVec (center A x S) i) := by
  simp only [Matrix.mulVec, dotProduct, flow, thin_sum, thin_mul]

lemma flow_deriv (A : Hessian n) (s : ℝ) (x : Point n) {t : ℝ} (ht : 0 < t) (j : Fin n) :
    HasDerivAt (fun u => flow A x u j)
      (resid A s x t j - (gram A s).mulVec (flow A x t) j - s * x j) t := by
  have he := thin_deriv univ t (fun S => center A x S j)
  rw [slope_eq ht _ (fun i S => if i = j then -A.mulVec (center A x S) i else 0)
    (fun T _ => center_last A x T j), sum_eq_single j] at he
  · simp only [↓reduceIte] at he
    convert he using 1
    · rfl
    unfold resid
    rw [flow_mat]
    simp only [mulVec_sub, Pi.sub_apply, thin_sub]
    rw [thin_drop (mem_univ j) t (fun S => (gram A s).mulVec (center A x S) j)]
    simp only [gram_apply, thin_sub]
    have hc : thin (univ.erase j) t (fun S => s * center A x S j) = s * x j := by
      refine (thin_congr (g := fun _ => s * x j) ?_).trans (thin_const _ _ _)
      intro S hS
      rw [center_away _ _ (show j ∉ S from fun hj => notMem_erase _ _ (hS hj))]
    rw [hc]
    have hn (S : Finset (Fin n)) : -A.mulVec (center A x S) j =
        (-1:ℝ) * A.mulVec (center A x S) j := by ring
    simp_rw [hn]
    rw [thin_mul _ _ (-1:ℝ)]
    ring
  · intro i _ hij
    simp only [hij, ↓reduceIte, thin_const]
  · simp

lemma Model.row_bound {A : Hessian n} {s : ℝ} (h : Model A s)
    (x : Point n) (i : Fin n) :
    (gram A s).mulVec x i ^ 2 ≤ (1-s) * quad (gram A s) x := by
  let z := (gram A s).mulVec x i
  have hh (c : ℝ) : 0 ≤ quad (gram A s) x - 2 * c * z + (1-s) * c ^ 2 := by
    have hm := quad_nonneg (A := gram A s) h.psd (x - pulse i c)
    rw [quad_step (A := gram A s) h.psd.isHermitian, h.gram_diag] at hm
    exact hm
  change z ^ 2 ≤ _
  rcases (sub_nonneg.mpr h.le).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    by_cases hz : z = 0
    · simp [hz]
    have hn := hh ((quad (gram A s) x + 1) / (2*z))
    rw [← he, zero_mul, add_zero, mul_comm 2, mul_assoc,
      div_mul_cancel₀ _ (by exact mul_ne_zero (by norm_num) hz : 2 * z ≠ 0)] at hn
    linarith
  · have hn := hh (z/(1-s))
    field_simp at hn
    linarith

lemma Model.erased {A : Hessian n} {s : ℝ} (h : Model A s) (x : Point n)
    (S : Finset (Fin n)) (i : Fin n) :
    (gram A s).mulVec (center A x S - center A x (S.erase i)) i ^ 2 ≤
      (1-s)^2 * av S (fun l => (x i - sweep A x l i)^2) := by
  by_cases hi : i ∈ S
  · let f := fun l => (gram A s).mulVec (sweep A x l - sweep A x (l.erase i)) i
    have he : (gram A s).mulVec (center A x S - center A x (S.erase i)) i = av S f := by
      unfold center f
      simp only [mulVec_sub, Pi.sub_apply, avgVec_mul]
      rw [← av_erase S i hi (fun l => (gram A s).mulVec (sweep A x l) i)]
      simp only [av, expect_sub_distrib]
    rw [he]
    apply (sub_nonneg.mp (variance_nonneg S f)).trans
    unfold av
    rw [mul_expect]
    apply expect_le_expect
    intro l hl
    exact (h.row_bound _ i).trans (by
      rw [sq (1-s), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.deletion x i (words_mem.mp hl).1)
        (sub_nonneg.mpr h.le))
  · rw [erase_eq_of_notMem hi, sub_self, mulVec_zero, Pi.zero_apply, sq, zero_mul]
    exact mul_nonneg (sq_nonneg _) (expect_nonneg fun _ _ => sq_nonneg _)

lemma resid_sq {A : Hessian n} {s : ℝ} (h : Model A s) (x : Point n)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    squaredDistance (resid A s x t) ≤ t * ((1-s)^2 * quad A x) := by
  let g (S : Finset (Fin n)) (i : Fin n) :=
    (gram A s).mulVec (center A x S - center A x (S.erase i)) i
  have hi (i : Fin n) :
      resid A s x t i ^ 2 ≤ t * thin univ t (fun S => g S i ^ 2) := by
    have he (f : ℝ → ℝ) (hf : f 0 = 0) :
        thin univ t (fun S => f (g S i)) =
          t * thin (univ.erase i) t (fun S => f (g (insert i S) i)) := by
      rw [← thin_hit (mem_univ i) t (fun S => f (g S i))]
      apply thin_congr
      intro S _
      by_cases hm : i ∈ S
      · simp [hm]
      · simp [hm, g, erase_eq_of_notMem, hf]
    change thin univ t (fun S => g S i) ^ 2 ≤ _
    rw [he (fun z => z) rfl, he (fun z => z^2) (by norm_num), mul_pow, ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (thin_jensen ht _) (sq_nonneg _)
  apply (sum_le_sum (s := univ) (fun i _ => hi i)).trans
  rw [← mul_sum, ← thin_sum]
  apply mul_le_mul_of_nonneg_left _ ht.1
  refine le_trans ?_ (thin_const (univ : Finset (Fin n)) t ((1-s)^2 * quad A x)).le
  apply thin_mono ht
  intro S _
  apply (sum_le_sum (s := univ) (fun i _ => h.erased x S i)).trans
  unfold av
  rw [← mul_sum, ← expect_sum_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ (expect_const (words_nonempty S) (quad A x)).le
  exact expect_le_expect fun l hl => h.budget x (words_mem.mp hl).1

end LongTails.Proofs.Rpcd

end

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent

namespace LongTails.Proofs.Rpcd

variable {n : ℕ}

def testTerm (z v t u : ℝ) : ℝ := 2 * z * u + v * u ^ 2 - t * z ^ 2

def testSlope (z v u w : ℝ) : ℝ := 2 * z * w + v * (2 * u * w) - z ^ 2

lemma test_le (z v u w : ℝ) : testSlope z v u w ≤ (w + v*u)^2 := by
  unfold testSlope
  nlinarith [sq_nonneg (w - z), sq_nonneg (v * u)]

lemma test_deriv (z v t w : ℝ) (u : ℝ → ℝ) (hu : HasDerivAt u w t) :
    HasDerivAt (fun r => testTerm z v r (u r)) (testSlope z v (u t) w) t := by
  unfold testTerm testSlope
  simpa using! (((hu.const_mul (2*z)).add ((hu.pow 2).const_mul v)).sub
    ((hasDerivAt_id' t).mul_const (z ^ 2)))

lemma dissipation (v : Point n) (e r : ℝ → Point n) (C : ℝ)
    (hc : ∀ i, Continuous fun t => e t i) (hz : ∀ i, e 0 i = 0)
    (hd : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ i, HasDerivAt (fun u => e u i)
      (r t i - v i * e t i) t)
    (hr : ∀ t ∈ Set.Ioo (0:ℝ) 1, squaredDistance (r t) ≤ t * C) :
    squaredDistance (e 1) + ∑ i, v i * (e 1 i)^2 ≤ C / 2 := by
  let f (t : ℝ) := (∑ i, testTerm (e 1 i) (v i) t (e t i)) - t^2 * (C/2)
  let g (t : ℝ) := (∑ i, testSlope (e 1 i) (v i) (e t i)
    (r t i - v i * e t i)) - t*C
  have ha : AntitoneOn f (Set.Icc (0:ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _)
    · apply Continuous.continuousOn
      unfold f testTerm
      exact (continuous_finsetSum _ fun i _ =>
        ((continuous_const.mul (hc i)).add (continuous_const.mul ((hc i).pow 2))).sub
          (continuous_id.mul continuous_const)).sub ((continuous_id.pow 2).mul continuous_const)
    · intro t ht
      rw [interior_Icc] at ht
      have hh := HasDerivAt.fun_sum (u := univ) (fun i _ =>
        test_deriv (e 1 i) (v i) t _ (fun u => e u i) (hd t ht i))
      have ht' : HasDerivAt (fun u : ℝ => u ^ 2 * (C/2)) (t*C) t := by
        convert (((hasDerivAt_id' t).pow 2).mul_const (C/2)) using 1
        norm_num
        ring
      exact (hh.sub ht').hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      apply sub_nonpos.mpr
      refine le_trans (sum_le_sum fun i _ => ?_) (hr t ht)
      simpa only [sub_add_cancel] using test_le (e 1 i) (v i) (e t i)
        (r t i - v i * e t i)
  have he := ha (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have h1 (i : Fin n) : testTerm (e 1 i) (v i) 1 (e 1 i) =
      (e 1 i)^2 + v i * (e 1 i)^2 := by unfold testTerm; ring
  have h0 (i : Fin n) : testTerm (e 1 i) (v i) 0 (e 0 i) = 0 := by simp [testTerm, hz]
  simpa [f, h1, h0, sum_add_distrib, squaredDistance] using he

def profile (s v t : ℝ) : ℝ :=
  if v = 0 then 1 - s*t else Real.exp (-v*t) - s * (1 - Real.exp (-v*t)) / v

lemma profile_start (s v : ℝ) : profile s v 0 = 1 := by simp [profile]

lemma profile_deriv (s v t : ℝ) :
    HasDerivAt (profile s v) (-s - v * profile s v t) t := by
  by_cases hv : v = 0
  · subst v
    simpa [profile, show profile s 0 = fun u => 1 - s*u by ext; simp [profile]] using
      (((hasDerivAt_id' t).const_mul s).const_sub 1)
  · have hh := ((hasDerivAt_id' t).const_mul (-v)).exp
    have he : profile s v = fun u => exp (-v*u) - s * (1-exp (-v*u))/v := by
      ext
      simp [profile, hv]
    rw [he]
    apply (hh.sub (((hh.const_sub 1).const_mul s).div_const v)).congr_deriv
    field_simp
    ring

end LongTails.Proofs.Rpcd

end

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent

namespace LongTails.Proofs.Rpcd

variable {n : ℕ} {A : Hessian n} {s : ℝ}

lemma mat_deriv (U : Hessian n) (x : ℝ → Point n) (z : Point n) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun u => x u i) (z i) t) (i : Fin n) :
    HasDerivAt (fun u => U.mulVec (x u) i) (U.mulVec z i) t :=
  HasDerivAt.fun_sum (u := univ) (fun j _ => (h j).const_mul (U i j))

def offset (A : Hessian n) (s : ℝ) (d : Spectrum (gram A s)) (x : Point n)
    (t : ℝ) : Point n := fun i =>
  d.U.mulVec (flow A x t) i - profile s (d.v i) t * d.U.mulVec x i

lemma offset_deriv (d : Spectrum (gram A s)) (x : Point n) {t : ℝ} (ht : 0 < t)
    (i : Fin n) : HasDerivAt (fun u => offset A s d x u i)
      (d.U.mulVec (resid A s x t) i - d.v i * offset A s d x t i) t := by
  have he := mat_deriv d.U (flow A x)
    (resid A s x t - (gram A s).mulVec (flow A x t) - s • x) t (flow_deriv A s x ht) i
  apply (he.sub ((profile_deriv s (d.v i) t).mul_const (d.U.mulVec x i))).congr_deriv
  simp only [offset, mulVec_sub, Pi.sub_apply, d.act, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma Model.mean_error (h : Model A s) (d : Spectrum (gram A s)) (x : Point n) :
    squaredDistance (offset A s d x 1) + ∑ i, d.v i * (offset A s d x 1 i)^2 ≤
      (1-s)^2 * quad A x / 2 := by
  apply dissipation d.v (offset A s d x) (fun t => d.U.mulVec (resid A s x t))
  · intro i
    apply Continuous.sub
    · simp only [Matrix.mulVec, dotProduct]
      apply continuous_finsetSum
      intro j _
      exact continuous_const.mul (flow_cont A x j)
    · exact Continuous.mul (continuous_iff_continuousAt.mpr fun t =>
        (profile_deriv s (d.v i) t).continuousAt) continuous_const
  · intro i
    simp [offset, flow_start, profile_start]
  · exact fun _ ht => offset_deriv d x ht.1
  · intro t ht
    rw [d.iso]
    exact resid_sq h x (Set.Ioo_subset_Icc_self ht)

end LongTails.Proofs.Rpcd

end

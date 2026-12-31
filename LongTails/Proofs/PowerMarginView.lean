import LongTails.Proofs.PowerMarginRipple

open Real Set
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginView

open PowerMarginRipple

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def along (f : E → F) (w : F) (x v : E) (t : ℝ) :=
  ⟪f (x+t • v),w⟫

structure View (f : E → F) (J : ℝ) where
  D : ℕ → E × E → F
  smooth : ∀ w x v, ‖x‖ ≤ 1 → Smooth (along f w x v)
  rep : ∀ w x v, ‖x‖ ≤ 1 → ∀ k, iteratedDeriv k (along f w x v) 0 = ⟪D k (x,v),w⟫
  bound : ∀ x v, ‖x‖ ≤ 1 → ‖v‖ ≤ 1 → ∀ k : ℕ, k ≤ 3 → ‖D k (x,v)‖ ≤ J^k

variable {f : E → F} {J : ℝ} {w : F} {x y v : E}

lemma test (V : View f J) (hw : ‖w‖ = 1)
    (hv : ‖v‖ ≤ 1) {t : ℝ} (ht : ‖x+t • v‖ ≤ 1) (k : ℕ) (hk : k ≤ 3) :
    |iteratedDeriv k (along f w x v) t| ≤ J^k := by
  have he : along f w (x+t • v) v = fun s => along f w x v (t+s) := by
    ext s; simp only [along,add_smul,add_assoc]
  have hh := V.rep w _ v ht k
  simp only [he,iteratedDeriv_comp_const_add,add_zero] at hh
  rw [hh]
  exact (abs_real_inner_le_norm _ _).trans (by rw [hw,mul_one]; exact V.bound _ _ ht hv k hk)

lemma lipschitz (V : View f J) (hw : ‖w‖ = 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |⟪f x,w⟫ - ⟪f y,w⟫| ≤ J*‖x-y‖ := by
  by_cases he : x-y = 0
  · simp [sub_eq_zero.mp he]
  let r := ‖x-y‖
  have hr : 0 < r := norm_pos_iff.mpr he
  let v := r⁻¹ • (x-y)
  have hv : ‖v‖ ≤ 1 := by
    rw [show v = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (inv_mul_cancel₀ hr.ne').le
  have hz : y+r • v = x := by simp [v,smul_inv_smul₀ hr.ne']
  have hh (t) (ht : t ∈ Icc 0 r) : ‖y+t • v‖ ≤ 1 := by
    have he : y+t • v = (1-t/r) • y + (t/r) • x := by
      simp only [v,div_eq_mul_inv,sub_smul,one_smul,smul_sub,smul_smul]
      abel
    have h₀ := div_nonneg ht.1 hr.le
    have h₁ := (div_le_one hr).mpr ht.2
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg h₀,Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
    nlinarith only [mul_le_mul_of_nonneg_left hx h₀,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h₁)]
  have ht := mvt (B:=J) hr (hd (k:=0) (V.smooth w y v hy))
    (fun t h => by simpa only [pow_one] using test V hw hv (hh t h) 1 (by decide))
  simpa only [iteratedDeriv_zero,along,zero_smul,add_zero,hz,sub_zero] using ht

def zone (E : Type) [NormedAddCommGroup E] : Set (E × E) :=
  {u | ‖u.1‖ ≤ 1/2 ∧ ‖u.2‖ ≤ 1}

lemma dual {u : F} {B : ℝ} (hb : 0 ≤ B) (hh : ∀ w : F, ‖w‖ = 1 → |⟪u,w⟫| ≤ B) :
    ‖u‖ ≤ B := by
  by_cases hu : u = 0
  · simpa [hu] using hb
  have hp := norm_pos_iff.mpr hu
  have hw : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have ht := le_trans (le_abs_self _) (hh _ hw)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,← mul_assoc,
      inv_mul_cancel₀ hp.ne',one_mul] at ht
  exact ht

lemma shift {x : E × E} (hx : x ∈ zone E) {r t : ℝ} (hr : r ≤ 1/4) (ht : t ∈ Icc 0 (2*r)) :
    ‖x.1+t • x.2‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg ht.1]
  nlinarith [hx.1,ht.2,mul_le_mul_of_nonneg_left hx.2 ht.1]

lemma nearby (V : View f J) (hj : 1 ≤ J) {k : ℕ} (hk : k ≤ 2)
    {x y : E × E} (hx : x ∈ zone E) (hy : y ∈ zone E)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) (hd : ‖x-y‖ ≤ r^4) :
    ‖V.D k x - V.D k y‖ ≤ 16*J^3*r := by
  have hj' : 0 < J := by linarith
  have hx' := hx.1.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have hy' := hy.1.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  apply dual (by positivity)
  intro w hw
  rw [inner_sub_left,← V.rep w _ _ hx',← V.rep w _ _ hy']
  refine PowerMarginRipple.compare hr (by linarith) hj (V.smooth w _ _ hx')
    (V.smooth w _ _ hy') ?_ ?_ k hk
  · intro t ht
    refine (lipschitz V hw (shift hx hr' ht) (shift hy hr' ht)).trans ?_
    rw [add_sub_add_comm,← smul_sub]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hj'.le).trans
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    have ha : ‖x.1-y.1‖ ≤ r^4 := (norm_fst_le (x-y)).trans hd
    have hb : ‖x.2-y.2‖ ≤ r^4 := (norm_snd_le (x-y)).trans hd
    have hv := mul_le_of_le_one_left (norm_nonneg (x.2-y.2))
      (show t ≤ 1 by linarith [ht.2])
    linarith only [mul_le_mul_of_nonneg_left ha hj'.le,
      mul_le_mul_of_nonneg_left (hv.trans hb) hj'.le]
  intro t ht j h
  exact ⟨test V hw hx.2 (shift hx hr' ht) j h,test V hw hy.2 (shift hy hr' ht) j h⟩

open PowerMarginNets PowerMarginChaining MeasureTheory ProbabilityTheory

variable [FiniteDimensional ℝ E]

noncomputable def entropy (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (l : ℕ) :=
  Module.finrank ℝ (E × E) * (4*(l+1)+1)

lemma covers (V : View f J) (hj : 1 ≤ J) {k l : ℕ} (hk : k ≤ 2)
    (hl : 16*J^3 ≤ (2:ℝ)^l) :
    Covers (V.D k '' zone E) (J^2) (entropy E l) := by
  apply cover_image (zone E) _ _ _ (4*(l+1))
  · intro x hx
    exact (V.bound _ _ (hx.1.trans (by norm_num)) hx.2 k (by omega)).trans
      (pow_le_pow_right₀ hj hk)
  · intro n x hx y hy hd
    let r := (1/2:ℝ)^(l+n)
    have hr : 0 < r := by unfold r; positivity
    have hm : 16*J^3*r ≤ (1/2:ℝ)^n := by
      unfold r
      rw [pow_add,← mul_assoc,div_pow,one_pow,← mul_div_assoc,mul_one]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hl)
    have hj' := one_le_pow₀ (n:=3) hj
    have hr' : r ≤ 1/4 := by
      nlinarith only [hm,pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=n),
        mul_le_mul_of_nonneg_right hj' hr.le]
    have hd' : ‖x-y‖ ≤ r^4 := by
      unfold r
      rw [← pow_mul]
      exact hd.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
    exact (nearby V hj hk hx hy hr hr' hd').trans
      (hm.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hj)))
  intro x hx
  exact max_le (hx.1.trans (by norm_num)) hx.2

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

lemma extreme (V : View f J) (hj : 1 ≤ J) {k l : ℕ} (hk : k ≤ 2)
    (hd : 1 ≤ entropy E l) (hl : 16*J^3 ≤ (2:ℝ)^l) :
    (stdGaussian F).real {z | ∃ x v, ‖x‖ ≤ 1/2 ∧ ‖v‖ ≤ 1 ∧
      64*√(entropy E l)*J^2 < |iteratedDeriv k (along f z x v) 0|} ≤
      2*exp (-(entropy E l:ℝ)) := by
  have hj' : 0 < J := by linarith
  refine (measureReal_mono ?_).trans (uniform (covers V hj hk hl) hd (by positivity))
  rintro z ⟨x,v,hx,hv,he⟩
  rw [V.rep _ _ _ (hx.trans (by norm_num))] at he
  exact ⟨_,⟨(x,v),⟨hx,hv⟩,rfl⟩,he⟩

section Coordinates

open PowerMarginJet

variable {ι : Type} [Fintype ι]

noncomputable def lift (a : ι → E → ℝ) (x : E) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => a i x)

omit [FiniteDimensional ℝ E] in
lemma coords (a : ι → E → ℝ) (w : EuclideanSpace ℝ ι) (x v : E) :
    along (lift a) w x v = (fun t => ∑ i, w i * a i (x+t • v)) := by
  ext t
  simp [along,lift,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]

noncomputable def make (a : ι → E → ℝ)
    (hs : ∀ x v, ‖x‖ ≤ 1 → ∀ i, Smooth (fun t : ℝ => a i (x+t • v)))
    (h : ∀ x v, ‖x‖ ≤ 1 → ‖v‖ ≤ 1 →
      Bound (fun i t => a i (x+t • v)) J)
    (hj : 0 ≤ J) : View (lift a) J where
  D k u := WithLp.toLp 2 (fun i => iteratedDeriv k (fun t : ℝ => a i (u.1+t • u.2)) 0)
  smooth w x v hx := by
    rw [coords]
    intro n
    exact ContDiff.sum (fun i _ => contDiff_const.mul (hs x v hx i n))
  rep w x v hx k := by
    rw [coords]
    have he (i : ι) (_ : i ∈ Finset.univ) :
        ContDiffAt ℝ k (fun t : ℝ => w i * a i (x+t • v)) 0 :=
      (contDiff_const.mul (hs x v hx i k)).contDiffAt
    rw [iteratedDeriv_fun_sum he]
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
  bound x v hx hv k hk := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),EuclideanSpace.real_norm_sq_eq]
    exact (h x v hx hv).2 k hk

end Coordinates

end LongTails.Proofs.PowerMarginView

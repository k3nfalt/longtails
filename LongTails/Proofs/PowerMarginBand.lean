import LongTails.Proofs.PowerMarginKernel
import LongTails.Proofs.PowerMarginResponse

open Real

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginKernel PowerMarginSpline PowerMarginResponse PowerMarginLogit

lemma clip_sq (m : Model) (t : ℝ) :
    (bit m 1 t-1/2)^2 ≤ m.δ^2*(t^2+|t|) := by
  have hd := m.hδ
  have h : |bit m 1 t-1/2| ≤ m.δ * |t|^(1-2*m.a) := by
    rw [bit,chance,one_mul,show (1+clip (arg m t))/2-1/2 = clip (arg m t)/2 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans
      ((size _).trans (near m t).1)
  have hh : (|t|^(1-2*m.a))^2 ≤ t^2+|t| := by
    rw [← Real.rpow_mul_natCast (abs_nonneg _)]
    push_cast
    rcases le_total |t| 1 with ht|ht
    · have he : |t|^((1-2*m.a)*2) ≤ |t|^(1:ℝ) :=
        rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg _) ht
          (by linarith [m.ha']) (by intros; linarith [m.ha'])
      rw [Real.rpow_one] at he
      exact he.trans (le_add_of_nonneg_left (sq_nonneg _))
    have he : |t|^((1-2*m.a)*2) ≤ |t|^(2:ℝ) :=
      rpow_le_rpow_of_exponent_le ht (by linarith [m.ha])
    rw [Real.rpow_two,sq_abs] at he
    exact he.trans (le_add_of_nonneg_right (abs_nonneg _))
  have hz := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow] at hz
  exact hz.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))

variable {w b σ h a : ℝ}

structure Shape (w b : ℝ) : Prop where
  hw : 0 < w
  hb : 0 < b
  hl : 1/2 ≤ b
  hu : b ≤ 1

noncomputable def noise (m : Model) (w b y : ℝ) :=
  2*m.δ*gain w*bell w b y

lemma fit (hw : 0 < w) (hs : |σ| ≤ w/2) :
    Shape w (√(1-2*w⁻¹^2 * σ^2)) := by
  have hx : 2*w⁻¹^2*σ^2 ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hs.trans (le_abs_self _)))
      (by positivity : 0 ≤ 2*w⁻¹^2)).trans_eq ?_
    field_simp
  exact ⟨hw,sqrt_pos_of_pos (by linarith),le_sqrt_of_sq_le (by linarith),
    sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [show 0 ≤ 2*w⁻¹^2*σ^2 by positivity]⟩⟩

lemma soft (m : Model) (hs : Shape w b) (hu : w ≤ 2) (y : ℝ) :
    (1+(y/w)^2)*(noise m w b y)^2 ≤ 384*m.δ^2*w := by
  have hw := hs.hw
  have hh := mul_le_mul (narrow hw hu) (width hw hs.hb hs.hl hs.hu y)
    (by positivity) (by norm_num)
  have hx := mul_le_mul_of_nonneg_left hh (sq_nonneg (2*m.δ))
  apply le_of_mul_le_mul_left _ hw
  unfold noise
  convert hx using 1 <;> ring

lemma large (m : Model) (hs : Shape w b) (hσ : 0 < σ) (hu : σ ≤ 2) (ht : σ ≤ w)
    (y : ℝ) : (σ / w * noise m w b y)^2 ≤ 384*m.δ^2*σ := by
  have hw := hs.hw
  have hh := width hw hs.hb hs.hl hs.hu y
  have hx := mul_le_mul (wide hw hσ hu ht) ((le_mul_of_one_le_left
    (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans hh) (by positivity) (by norm_num)
  have hg := mul_le_mul_of_nonneg_left hx
    (show 0 ≤ (2*m.δ)^2 * σ / w^2 by positivity)
  unfold noise
  convert hg using 1 <;> field_simp; ring

lemma drift (m : Model) (hs : Shape w b) (hu : w ≤ 2)
    (ht : |σ| ≤ w) (t z : ℝ) :
    ((bit m 1 t - 1/2) * noise m w b (t+σ*z))^2 ≤
      (3072*m.δ^4*w^2)*(1+z^2) := by
  have hw := hs.hw
  have ht' := (clip_sq m t).trans (mul_le_mul_of_nonneg_left
    (displaced hw hu ht t z) (sq_nonneg _))
  have hh := mul_le_mul_of_nonneg_left (soft m hs hu (t+σ*z))
    (show 0 ≤ m.δ^2*8*w*(1+z^2) by positivity)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ht' (sq_nonneg (noise m w b (t+σ*z)))).trans
    (by convert hh using 1 <;> ring)

end LongTails.Proofs.PowerMarginBand

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginKernel PowerMarginSpline PowerMarginResponse PowerMarginLogit

variable {w b σ r : ℝ}

noncomputable def capGain (m : Model) (w : ℝ) := gain (max w m.γ)

noncomputable def tone (m : Model) (w b y : ℝ) :=
  2*m.δ*capGain m w*bell w b y

lemma toned (m : Model) (hw : 0 < w) (b y : ℝ) :
    tone m w b y ^ 2 ≤ noise m w b y ^ 2 := by
  have hg : capGain m w ≤ gain w :=
    add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
      (sqrt_le_sqrt (le_max_left _ _)))
  unfold tone noise
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold capGain gain; positivity) hg 2) (by positivity)) (sq_nonneg _)

lemma pinch (m : Model) (hs : Shape w b) (hu : w ≤ 2) (y : ℝ) :
    tone m w b y ^ 2 ≤ 384*m.δ^2*w * (1/(1+(y/w)^2)) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left (toned m hs.hw b y)
    (by positivity)).trans (soft m hs hu y)

lemma small (m : Model) (hγ : m.γ ≤ 2) (hs : Shape w b) (hu : w ≤ 2) (y : ℝ) :
    tone m w b y ^ 2 ≤ 384*m.δ^2*w^2/m.γ := by
  have hw := hs.hw
  have h := narrow (show 0 < max w m.γ from hw.trans_le (le_max_left _ _)) (max_le hu hγ)
  have hg : capGain m w ^ 2 * m.γ ≤ 6 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)).trans h
  have hh : bell w b y ^ 2 ≤ 16*w^2 :=
    (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans
      (width hw hs.hb hs.hl hs.hu y)
  rw [le_div_iff₀ m.hγ]
  unfold tone
  have hi := mul_le_mul_of_nonneg_left (mul_le_mul hg hh (sq_nonneg _) (by norm_num))
    (sq_nonneg (2*m.δ))
  convert hi using 1 <;> ring

lemma amplitude (m : Model) (hs : Shape w b) (hr : 0 < r) (hu : r ≤ 2) (y : ℝ) :
    (min 1 (r/w) * tone m w b y)^2 ≤ 384*m.δ^2*r := by
  have hw := hs.hw
  rcases le_total w r with h|h
  · rw [min_eq_left ((one_le_div hw).mpr h),one_mul]
    exact (toned m hw b y).trans
      (((le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans
        (soft m hs (h.trans hu) y)).trans (mul_le_mul_of_nonneg_left h (by positivity)))
  rw [min_eq_right ((div_le_one hw).mpr h)]
  refine le_trans ?_ (large m hs hr hu h y)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (toned m hw b y) (sq_nonneg _)

lemma gentle (m : Model) (hs : Shape w b) (hu : w ≤ 2)
    (ht : |σ| ≤ w) (t z : ℝ) :
    ((bit m 1 t - 1/2) * tone m w b (t+σ*z))^2 ≤
      (3072*m.δ^4*w^2)*(1+z^2) := by
  refine le_trans ?_ (drift m hs hu ht t z)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (toned m hs.hw _ _) (sq_nonneg _)

lemma smooth (m : Model) (w b : ℝ) : Differentiable ℝ (tone m w b) := by
  intro y
  exact (((PowerMarginMellin.wave_diff _ _).div_const _).const_mul _).differentiableAt

end LongTails.Proofs.PowerMarginBand

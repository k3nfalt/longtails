import LongTails.Proofs.PowerMarginPanelRead
import LongTails.Proofs.PowerMarginTube

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open LongTails.Setups.PowerMarginConvex PowerMarginLink PowerMarginMasked

variable {p : Params} {a : ℝ}

structure Beam (p : Params) (a : ℝ) : Prop extends Range p a where
  high : p.β ≤ 1/2

namespace Beam

variable (H : Beam p a)

noncomputable def amp (p : Params) (a : ℝ) := a/√(p.d:ℝ)

noncomputable def noise (p : Params) (a : ℝ) := p.κ*(amp p a)^p.β

noncomputable def prob (p : Params) (a u v : ℝ) :=
  (1 + power p (cap 0 (6*a) (amp p a*(u-v))))/2

lemma cap_lip (x y b : ℝ) : |cap 0 b x-cap 0 b y| ≤ |x-y| := by
  rw [abs_le]
  have hh := abs_nonneg (x-y)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (le_refl |x-y|)
  unfold cap
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith

include H

lemma amp_pos : 0 < amp p a := by
  have ha : 0 < a := by linarith [H.lower,H.valid.2.2.2.2.2.2]
  exact div_pos ha (sqrt_pos_of_pos (by exact_mod_cast NeZero.pos p.d))

lemma noise_pos : 0 < noise p a := mul_pos H.valid.2.2.1 (rpow_pos_of_pos H.amp_pos _)

lemma within (y : ℝ) : |cap 0 (6*a) y| ≤ 6*a := by
  have hh := H.lower
  simpa only [sub_zero] using (cap_close (b:=0) (r:=6*a) (y:=y)
    (by linarith [H.valid.2.2.2.2.2.2]))

lemma range_prob (u v : ℝ) : prob p a u v ∈ Set.Icc (1/4:ℝ) (3/4) := by
  have hh := H.within (amp p a*(u-v))
  have he := (mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) hh H.valid.2.1.1.le)
    H.valid.2.2.1.le).trans H.signal
  have ht := mul_nonneg H.valid.2.2.1.le
    (rpow_nonneg (abs_nonneg (cap 0 (6*a) (amp p a*(u-v)))) p.β)
  rw [prob,power,ite_eq_left (hh.trans H.window)]
  split <;> constructor <;> linarith

lemma prob_shift {u v x y h : ℝ} (hu : |u-x| ≤ h) (hv : |v-y| ≤ h) :
    |prob p a u v - prob p a x y| ≤ noise p a*(2*h)^p.β := by
  have hh : 0 ≤ h := (abs_nonneg _).trans hu
  have ht : |amp p a*(u-v) - amp p a*(x-y)| ≤ amp p a*(2*h) := by
    rw [←mul_sub,abs_mul,abs_of_pos H.amp_pos]
    apply mul_le_mul_of_nonneg_left _ H.amp_pos.le
    rw [abs_le]
    obtain ⟨_,_⟩ := abs_le.mp hu
    obtain ⟨_,_⟩ := abs_le.mp hv
    constructor <;> linarith
  have he := power_continuity H.valid ((H.within _).trans H.window)
    ((H.within _).trans H.window) ((cap_lip _ _ _).trans ht)
  rw [min_eq_left (by linarith [H.high] : p.β ≤ 1),mul_rpow H.amp_pos.le (by positivity)] at he
  rw [prob,prob,←sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold noise
  linarith

end Beam

end LongTails.Proofs.PowerMarginPanel

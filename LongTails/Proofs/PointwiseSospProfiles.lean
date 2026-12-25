import LongTails.Proofs.RelativeHessianGate
import Mathlib.Tactic

namespace LongTails.Proofs.PointwiseSospProfiles

open RelativeHessianGate

noncomputable section

structure Profile where
  f : ℝ → ℝ
  g : ℝ → ℝ
  h : ℝ → ℝ
  j : ℝ → ℝ
  d₁ : ∀ t, HasDerivAt f (g t) t
  d₂ : ∀ t, HasDerivAt g (h t) t
  d₃ : ∀ t, HasDerivAt h (j t) t
  smooth : ContDiff ℝ 3 f

def plus (u v : Profile) : Profile where
  f t := u.f t + v.f t
  g t := u.g t + v.g t
  h t := u.h t + v.h t
  j t := u.j t + v.j t
  d₁ t := (u.d₁ t).add (v.d₁ t)
  d₂ t := (u.d₂ t).add (v.d₂ t)
  d₃ t := (u.d₃ t).add (v.d₃ t)
  smooth := u.smooth.add v.smooth

def times (c : ℝ) (u : Profile) : Profile where
  f t := c * u.f t
  g t := c * u.g t
  h t := c * u.h t
  j t := c * u.j t
  d₁ t := (u.d₁ t).const_mul c
  d₂ t := (u.d₂ t).const_mul c
  d₃ t := (u.d₃ t).const_mul c
  smooth := contDiff_const.mul u.smooth

def mirror (u : Profile) : Profile where
  f t := u.f (-t)
  g t := -u.g (-t)
  h t := u.h (-t)
  j t := -u.j (-t)
  d₁ t := by simpa [Function.comp_def] using! (u.d₁ (-t)).comp t (hasDerivAt_id t).neg
  d₂ t := by simpa [Function.comp_def] using! ((u.d₂ (-t)).comp t (hasDerivAt_id t).neg).neg
  d₃ t := by simpa [Function.comp_def] using! (u.d₃ (-t)).comp t (hasDerivAt_id t).neg
  smooth := u.smooth.comp contDiff_id.neg

def quad (a b c : ℝ) : Profile where
  f t := a * t ^ 2 + b * t + c
  g t := 2 * a * t + b
  h _ := 2 * a
  j _ := 0
  d₁ t := by
    convert ((((hasDerivAt_id' t).pow 2).const_mul a).add
      ((hasDerivAt_id' t).const_mul b)).add_const c using 1
    norm_num
    ring
  d₂ t := by simpa using ((hasDerivAt_id' t).const_mul (2 * a)).add_const b
  d₃ t := hasDerivAt_const _ _
  smooth := by fun_prop

def latch (a : ℝ) : Profile where
  f t := gate (t - a)
  g t := gateSlope (t - a)
  h t := gateCurvature (t - a)
  j t := gateThird (t - a)
  d₁ t := by simpa [Function.comp_def] using! (gate_hasDerivAt (t - a)).comp t ((hasDerivAt_id' t).sub_const a)
  d₂ t := by simpa [Function.comp_def] using! (gateSlope_hasDerivAt (t - a)).comp t ((hasDerivAt_id' t).sub_const a)
  d₃ t := by simpa [Function.comp_def] using! (gateCurvature_hasDerivAt (t - a)).comp t ((hasDerivAt_id' t).sub_const a)
  smooth := gate_contDiff.comp (contDiff_id.sub contDiff_const)

def mul (u v : Profile) : Profile where
  f t := u.f t * v.f t
  g t := u.g t * v.f t + u.f t * v.g t
  h t := u.h t * v.f t + 2 * u.g t * v.g t + u.f t * v.h t
  j t := u.j t * v.f t + 3 * u.h t * v.g t + 3 * u.g t * v.h t + u.f t * v.j t
  d₁ t := (u.d₁ t).mul (v.d₁ t)
  d₂ t := by
    convert ((u.d₂ t).mul (v.d₁ t)).add ((u.d₁ t).mul (v.d₂ t)) using 1
    ring
  d₃ t := by
    convert (((u.d₃ t).mul (v.d₁ t)).add (((u.d₂ t).const_mul 2).mul (v.d₂ t))).add
      ((u.d₁ t).mul (v.d₃ t)) using 1
    ring
  smooth := u.smooth.mul v.smooth

def evenPart (u : Profile) := plus u (mirror u)

def first := mul (latch 0) (quad (-1) (3/10) (191/200))
def second := mul (latch (3/10)) (quad 1 (-13/10) (-91/200))
def last := mul (latch 1) (quad 0 1 (-1/2))
def well := evenPart (plus (plus first second) last)
def trigger := evenPart (latch (1/2))
def tailPatch := mul (latch (3/5)) (quad (-1) 0 1)
def reward := times (2 ^ 40) (plus (quad 1 0 0) (evenPart tailPatch))

def Bounded (u : Profile) (t M : ℝ) : Prop :=
  |u.f t| ≤ M ∧ |u.g t| ≤ M ∧ |u.h t| ≤ M ∧ |u.j t| ≤ M

lemma Bounded.weaken {u : Profile} {t M N : ℝ} (h : Bounded u t M) (hm : M ≤ N) :
    Bounded u t N :=
  ⟨h.1.trans hm, h.2.1.trans hm, h.2.2.1.trans hm, h.2.2.2.trans hm⟩

lemma Bounded.sum {u v : Profile} {t M N : ℝ} (hu : Bounded u t M) (hv : Bounded v t N) :
    Bounded (plus u v) t (M + N) :=
  ⟨(abs_add_le _ _).trans (add_le_add hu.1 hv.1),
    (abs_add_le _ _).trans (add_le_add hu.2.1 hv.2.1),
    (abs_add_le _ _).trans (add_le_add hu.2.2.1 hv.2.2.1),
    (abs_add_le _ _).trans (add_le_add hu.2.2.2 hv.2.2.2)⟩

lemma Bounded.reflect {u : Profile} {t M : ℝ} (hu : Bounded u (-t) M) :
    Bounded (mirror u) t M := by
  simpa only [Bounded, mirror, abs_neg] using hu

lemma Bounded.product {u v : Profile} {t M N : ℝ} (hu : Bounded u t M) (hv : Bounded v t N) :
    Bounded (mul u v) t (8 * M * N) := by
  have hM := (abs_nonneg _).trans hu.1
  have hN := (abs_nonneg _).trans hv.1
  have hab {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ N) : |x * y| ≤ M * N := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hM
  obtain ⟨u0,u1,u2,u3⟩ := hu
  obtain ⟨v0,v1,v2,v3⟩ := hv
  have h := mul_nonneg hM hN
  simp only [Bounded, mul, abs_le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> linarith [abs_le.mp (hab u0 v0)]
  · constructor <;> linarith [abs_le.mp (hab u1 v0), abs_le.mp (hab u0 v1)]
  · constructor <;> linarith [abs_le.mp (hab u2 v0), abs_le.mp (hab u1 v1), abs_le.mp (hab u0 v2)]
  · constructor <;> linarith [abs_le.mp (hab u3 v0), abs_le.mp (hab u2 v1), abs_le.mp (hab u1 v2),
      abs_le.mp (hab u0 v3)]

lemma latch_bound (a t : ℝ) : Bounded (latch a) t (2 ^ 24) := by
  refine ⟨?_, gate_jet_bounds _⟩
  change |gate (t - a)| ≤ _
  rw [abs_of_nonneg (gate_bounds _).1]
  exact (gate_bounds _).2.trans (by norm_num)

lemma quad_bound {a b c t : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 2) (hc : |c| ≤ 1)
    (ht : |t| ≤ 2) : Bounded (quad a b c) t 10 := by
  have hs : |t ^ 2| ≤ 4 := by rw [abs_pow]; nlinarith [abs_nonneg t]
  have h₁ := mul_le_mul ha hs (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have h₂ := mul_le_mul hb ht (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have h₃ := mul_le_mul ha ht (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  rw [← abs_mul] at h₁ h₂ h₃
  simp only [Bounded, quad, abs_le]
  exact ⟨by constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp hc],
    by constructor <;> linarith [abs_le.mp h₃, abs_le.mp hb], by constructor <;> linarith [abs_le.mp ha], by norm_num⟩

lemma trigger_bound (t : ℝ) : Bounded trigger t (2 ^ 25) :=
  ((latch_bound (1/2) t).sum (latch_bound (1/2) (-t)).reflect).weaken (by norm_num)

lemma well_pos_bound {t : ℝ} (ht : |t| ≤ 2) :
    Bounded (plus (plus first second) last) t (2 ^ 32) := by
  have hw {a b c s : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 2) (hc : |c| ≤ 1) :
      Bounded (mul (latch s) (quad a b c)) t (8 * 2 ^ 24 * 10) :=
    (latch_bound _ t).product (quad_bound ha hb hc ht)
  have h₁ : Bounded first t (8 * 2 ^ 24 * 10) := hw (by norm_num) (by norm_num) (by norm_num)
  have h₂ : Bounded second t (8 * 2 ^ 24 * 10) := hw (by norm_num) (by norm_num) (by norm_num)
  have h₃ : Bounded last t (8 * 2 ^ 24 * 10) := hw (by norm_num) (by norm_num) (by norm_num)
  exact ((h₁.sum h₂).sum h₃).weaken (by norm_num)

lemma well_symm (t : ℝ) :
    well.f (-t) = well.f t ∧ well.g (-t) = -well.g t ∧
      well.h (-t) = well.h t ∧ well.j (-t) = -well.j t := by
  simp only [well, evenPart, plus, mirror, neg_neg]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

lemma reward_symm (t : ℝ) :
    reward.f (-t) = reward.f t ∧ reward.g (-t) = -reward.g t ∧
      reward.h (-t) = reward.h t ∧ reward.j (-t) = -reward.j t := by
  simp only [reward, times, quad, evenPart, plus, mirror, neg_neg]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

lemma trigger_symm (t : ℝ) :
    trigger.f (-t) = trigger.f t ∧ trigger.g (-t) = -trigger.g t ∧
      trigger.h (-t) = trigger.h t ∧ trigger.j (-t) = -trigger.j t := by
  simp only [trigger, evenPart, plus, mirror, neg_neg]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end

end LongTails.Proofs.PointwiseSospProfiles

import LongTails.Proofs.SignedSensor

noncomputable section

open scoped RealInnerProductSpace
open Lower LongTails.Proofs.SignedRelay LongTails.Proofs.SignedGate

namespace LongTails.Proofs.SignedCap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A W r L M : ℝ} {V : E → ℝ} {g : E → E}

def J (A : ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  ramp (A/2) (j*A + A/2 - z) - j*A - A/4

def jg (A : ℝ) (j : ℕ) (z : ℝ) : ℝ := -ramp' (A/2) (j*A + A/2 - z)

lemma before (ha : 0 < A) {j : ℕ} {z : ℝ} (hz : z ≤ j*A) :
    J A j z = -z ∧ jg A j z = -1 := by
  have hp : A/2 ≤ j*A + A/2 - z := by linarith
  have h0 : 0 < A/2 := by linarith
  unfold J jg
  rw [ramp'_of_ge h0 hp, ramp, ite_eq_right (by linarith : ¬ j*A + A/2 - z ≤ 0)]
  split_ifs with h
  · rw [le_antisymm h hp]
    rw [show (A/2)^2 / (2 * (A/2)) = A/4 by field_simp; ring]
    exact ⟨by linarith, rfl⟩
  · exact ⟨by ring, rfl⟩

lemma J_cvx (ha : 0 < A) (j : ℕ) : Cvx (J A j) (jg A j) (1/(A/2)) := by
  have h0 : 0 < A/2 := by linarith
  constructor
  · intro x y
    rw [re_inner]
    unfold J jg
    linarith [ramp_sub h0 (j*A + A/2 - x) (j*A + A/2 - y)]
  · intro x y
    rw [Real.norm_eq_abs, Real.norm_eq_abs, jg, jg, neg_sub_neg]
    simpa [sub_sub_sub_cancel_left] using ramp'_lip h0 (j*A + A/2 - y) (j*A + A/2 - x)

def out (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (j : ℕ) :
    Sensor (Pr E ℝ) where
  read p := p.snd - j
  slope _ := pr 0 1
  bound _ := (norm_mk_le _ _).trans (by norm_num)
  start := by simp
  cvx := by
    constructor
    · intro p q
      simp only [pr_inner, pr_fst, pr_snd, inner_zero_left, zero_add, re_inner, snd_sub']
      linarith
    · intro p q
      simp

def gateF (V : E → ℝ) (W A : ℝ) (j : ℕ) (p : Pr E ℝ) : ℝ :=
  W^2 * V (W⁻¹ • p.fst) + W * J A j p.snd

def gateG (g : E → E) (W A : ℝ) (j : ℕ) (p : Pr E ℝ) : Pr E ℝ :=
  pr (W • g (W⁻¹ • p.fst)) (W * jg A j p.snd)

def amplifier (V : E → ℝ) (g : E → E) (hV : V 0 = 0)
    (_hw : 0 < W) (ha : 0 < A) (hr : 0 < r) (j : ℕ) : Device (Pr E ℝ) where
  f := gateF V W A j
  g := gateG g W A j
  out := out E j
  gain := A
  rate := r
  gain_pos := ha
  rate_pos := hr
  start := by
    have hh := (before ha (j := j) (z := 0) (by positivity)).1
    simp [gateF, hV, hh]
  perpendicular := by
    intro p hp
    change 3/4 ≤ A⁻¹ * p.snd - j at hp
    rw [← div_eq_inv_mul] at hp
    have hl : j*A + A/2 - p.snd ≤ 0 := by
      have hh := (le_div_iff₀ ha).mp (le_sub_iff_add_le.mp hp)
      linarith
    simp [out, gateG, jg, ramp'_of_nonpos (by linarith : 0 < A/2) hl]

lemma regular (hV : V 0 = 0) (hw : 0 < W) (ha : 0 < A) (hr : 0 < r) (j : ℕ)
    (hl : 0 ≤ L) (hc : Cvx V g L) (hm : ∀ x, ‖g x‖ ≤ M) :
    (amplifier V g hV hw ha hr j).regular (L + W * (1/(A/2))) (W*M + W) := by
  constructor
  · have hh := (liftFirst (Z := ℝ) (dilate hc hw) hl).add
      (((J_cvx ha j).smul hw.le).liftSnd (by positivity))
    have he (p : Pr E ℝ) :
        (pr (W • g (W⁻¹ • p.fst)) (0:ℝ)) + pr (0:E) (W • jg A j p.snd) =
          gateG g W A j p := by apply pr_ext <;> simp [gateG]
    simp_rw [he] at hh
    exact hh
  intro p
  change ‖gateG g W A j p‖ ≤ W*M + W
  refine (norm_mk_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg hw.le]
    exact mul_le_mul_of_nonneg_left (hm _) hw.le
  · rw [norm_mul, Real.norm_of_nonneg hw.le, jg, norm_neg, Real.norm_of_nonneg (ramp'_nonneg _ _)]
    exact mul_le_of_le_one_right hw.le (ramp'_le _ _)

def plan (g : E → E) (W r : ℝ) (l : List ℝ) : Pr E ℝ :=
  pr (W • evalSteps g 0 (l.map fun u => u*r)) (W * (l.map fun u => u*r).sum)

lemma advance (g : E → E) (hw : 0 < W) (ha : 0 < A) (r : ℝ)
    (j : ℕ) (l : List ℝ) (u : ℝ)
    (hp : (plan g W r l).snd ≤ j*A) :
    plan g W r l - u • r • gateG g W A j (plan g W r l) = plan g W r (l ++ [u]) := by
  have hh := (before ha hp).2
  unfold gateG
  rw [hh]
  unfold plan
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero, eval_append, evalSteps, pr_fst, inv_smul_smul₀ hw.ne']
  apply pr_ext
  · simp only [fst_sub', pr_fst, fst_smul']
    module
  · simp only [snd_sub', pr_snd, snd_smul', smul_eq_mul]
    ring

lemma amplify (hV : V 0 = 0) (hw : 0 < W) (ha : 0 < A) (hr : 0 < r)
    (j : ℕ) (l : List ℝ) (a : ℝ)
    (ht : r * variation l ≤ 1/100)
    (hc : ∀ p : List ℝ, p <+: l →
      (p.map fun u => u*r).sum - 1/(10*W^2) ≤ V (evalSteps g 0 (p.map fun u => u*r)))
    (hs : ∀ p : List ℝ, p <+: l → W * (p.map fun u => u*r).sum ≤ j*A)
    (hj : (j+1)*A ≤ W * ((l.map fun u => u*r).sum + a*r)) :
    (amplifier V g hV hw ha hr j).sends l a := by
  let d := amplifier V g hV hw ha hr j
  have hi {p : List ℝ} (hp : p <+: l) : d.follow p = plan g W r p := by
    induction p using List.reverseRecOn with
    | nil =>
      change (0 : Pr E ℝ) = _
      apply pr_ext <;> simp [plan, evalSteps]
    | append_singleton us u ih =>
      have hpre := (List.prefix_append us [u]).trans hp
      rw [show d.follow (us ++ [u]) = d.follow us - u • r • gateG g W A j (d.follow us) by
        unfold Device.follow; rw [eval_append]; rfl, ih hpre]
      exact advance g hw ha r j us u (hs _ hpre)
  refine ⟨ht, ?_, ?_⟩
  · intro p hp
    change -(1/10) ≤ gateF V W A j (d.follow p) ∧ (A⁻¹ * (d.follow p).snd - j ≤ 0)
    rw [hi hp, gateF, (before ha (show (plan g W r p).snd ≤ j*A from hs _ hp)).1]
    simp only [plan, pr_fst, pr_snd, inv_smul_smul₀ hw.ne']
    constructor
    · have hq := mul_le_mul_of_nonneg_left (hc p hp) (sq_nonneg W)
      rw [mul_sub, show W^2 * (1/(10*W^2)) = 1/10 by field_simp] at hq
      linarith
    · rw [← div_eq_inv_mul, sub_nonpos, div_le_iff₀ ha]
      exact hs _ hp
  · change 1 ≤ A⁻¹ * (d.follow (l ++ [a])).snd - j
    rw [show d.follow (l ++ [a]) = d.follow l - a • r • gateG g W A j (d.follow l) by
      unfold Device.follow; rw [eval_append]; rfl, hi List.prefix_rfl,
      advance g hw ha r j l a (hs _ List.prefix_rfl), ← div_eq_inv_mul,
      le_sub_iff_add_le, le_div_iff₀ ha]
    simpa [plan, add_comm] using hj

end LongTails.Proofs.SignedCap

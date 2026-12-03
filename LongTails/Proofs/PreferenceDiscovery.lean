import LongTails.Proofs.PreferenceRangeGeometry
import LongTails.Proofs.PreferenceLinkSecants

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PreferenceDiscovery

open PreferenceRangeGeometry OracleTemplate.ZerothOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ray_envelope {f : E → ℝ} {D : Set E} (hf : ConvexOn ℝ D f)
    {y : E} (h0 : (0:E) ∈ D) (hy : y ∈ D) (hny : -y ∈ D)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |f (t • y) - f 0| ≤ max (f y - f 0) (f (-y) - f 0) := by
  have upper (x : E) (hx : x ∈ D) :
      f (t • x) - f 0 ≤ t * (f x - f 0) := by
    have h := hf.2 h0 hx (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
    simp only [smul_zero, zero_add, smul_eq_mul] at h
    linarith
  have mem (x : E) (hx : x ∈ D) : t • x ∈ D := by
    simpa using hf.1 h0 hx (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  have mid := hf.2 (mem y hy) (mem (-y) hny) (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  rw [smul_neg, smul_neg, add_neg_cancel] at mid
  simp only [smul_eq_mul] at mid
  have mid' := hf.2 hy hny (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  rw [smul_neg, add_neg_cancel] at mid'
  simp only [smul_eq_mul] at mid'
  let M := max (f y - f 0) (f (-y) - f 0)
  have h1 : f y-f 0 ≤ M := le_max_left _ _
  have h2 : f (-y)-f 0 ≤ M := le_max_right _ _
  have hm : 0 ≤ M := by linarith
  have htm := mul_le_mul_of_nonneg_right ht' hm
  have hneg := upper (-y) hny
  rw [smul_neg] at hneg
  exact abs_le.mpr ⟨by linarith only [mid, hneg, mul_le_mul_of_nonneg_left h2 ht, htm],
    by linarith only [upper y hy, mul_le_mul_of_nonneg_left h1 ht, htm]⟩

lemma score_on_ray {f : E → ℝ} {D : Set E} (hf : ConvexOn ℝ D f)
    (H : ℝ → ℝ) {m U B H₀ : ℝ} {k : ℕ}
    (hm : 0 ≤ m) (hU : 0 ≤ U) (hmU : m ≤ U*B)
    (hl : ∀ x ∈ D, ∀ y ∈ D, f x ≤ f y → m*(f y-f x) ≤ H (f y)-H (f x))
    (hu : ∀ x ∈ D, ∀ y ∈ D, f x ≤ f y → ∀ T : ℝ, |f x-f 0| ≤ T → |f y-f 0| ≤ T →
      H (f y)-H (f x) ≤ U*(B+T^k)*(f y-f x))
    (h0 : (0:E) ∈ D) {y w : E} (hy : y ∈ D) (h2 : (2:ℝ) • y ∈ D) (hw : w ∈ D)
    (hH : 0 ≤ H₀) (hwv : f w - f 0 ≤ H₀)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    let T := H₀ + |f y - f 0| + |f ((2:ℝ) • y)-f 0|
    H (f (y+t • w)) - H (f y) ≤ t * (m*(f w-f 0) + 3*U*(B*T + T^(k+1))) := by
  intro T
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let e := f 0 + f ((2:ℝ) • y) - 2*f y
  have hm0 := hf.2 h0 h2 (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  rw [smul_zero, zero_add, smul_smul] at hm0
  norm_num at hm0
  have he : 0 ≤ e := by dsimp [e]; linarith
  have he' : e ≤ 2*T := by
    dsimp [e,T]
    linarith only [le_abs_self (f ((2:ℝ) • y)-f 0), neg_le_abs (f y - f 0),
      abs_nonneg (f ((2:ℝ) • y)-f 0), hH]
  let M := U*(B + T^k)
  have hmM : m ≤ M := hmU.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hT k)) hU)
  have hstep := extrapolated_line hf hy h2 hw ht ht'
  have hmid : (1/2:ℝ) • ((2:ℝ) • y) + (1/2:ℝ) • w ∈ D :=
    hf.1 h2 hw (by norm_num) (by norm_num) (by norm_num)
  have hmem := hf.1 hy hmid (by linarith : 0 ≤ 1-2*t) (by linarith : 0 ≤ 2*t) (by ring)
  rw [show (1-2*t) • y + (2*t) • ((1/2:ℝ) • ((2:ℝ) • y) + (1/2:ℝ) • w) = y+t • w by module] at hmem
  have huv (h : f y ≤ f (y+t • w)) : H (f (y+t • w))-H (f y) ≤ M*(f (y+t • w)-f y) := by
    apply hu _ hy _ hmem h T
    · dsimp [T]; linarith [abs_nonneg (f ((2:ℝ) • y)-f 0)]
    · apply abs_le.mpr
      constructor
      · dsimp [T]; linarith only [h, neg_le_abs (f y-f 0), abs_nonneg (f ((2:ℝ) • y)-f 0), hH]
      · have ha : f y-f 0 ≤ T := by dsimp [T]; linarith [le_abs_self (f y-f 0),abs_nonneg (f ((2:ℝ) • y)-f 0)]
        have hb : f ((2:ℝ) • y)-f 0 ≤ T := by dsimp [T]; linarith [le_abs_self (f ((2:ℝ) • y)-f 0), abs_nonneg (f y-f 0)]
        have hc : f w-f 0 ≤ T := by dsimp [T]; linarith [abs_nonneg (f ((2:ℝ) • y)-f 0), abs_nonneg (f y-f 0)]
        nlinarith only [hstep, mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1-2*t),
          mul_le_mul_of_nonneg_left hb ht, mul_le_mul_of_nonneg_left hc ht]
  have hmax : max (f w-f 0) 0 ≤ T := by
    apply max_le _ hT
    dsimp [T]; linarith [abs_nonneg (f y-f 0), abs_nonneg (f ((2:ℝ) • y)-f 0)]
  have hs := score_increment ht he hm hmM (by dsimp [e]; linarith only [hstep] :
    f (y+t • w)-f y ≤ t*((f w-f 0)+e)) (fun h => hl _ hmem _ hy h) huv
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ ht
  have h1 := mul_le_mul_of_nonneg_left hmax (sub_nonneg.mpr hmM)
  have h2' := mul_le_mul_of_nonneg_left he' (hm.trans hmM)
  dsimp only [M] at h1 h2' ⊢
  rw [pow_succ]
  nlinarith only [h1,h2',mul_nonneg hm hT]

section

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "S" => sphere (0 : V) 1
local notation "P" => (Measure.prod (radialLaw d (NeZero.pos d) : Measure ℝ) (sphereLaw V : Measure S))
local notation "D" => closedBall (0 : V) 1

noncomputable def deviation (f : V → ℝ) (b : ℝ) (y : V) : ℝ :=
  b + |f y - f 0| + |f ((2:ℝ) • y) - f 0|

lemma discovery_drift {f F : V → ℝ} (hf : Continuous f) (hF : Continuous F)
    (hconv : ConvexOn ℝ D f) (H : ℝ → ℝ) (heq : ∀ x ∈ D, F x = H (f x))
    {m U B b : ℝ} {k : ℕ} (hm : 0 ≤ m) (hU : 0 ≤ U) (hmU : m ≤ U*B)
    (hl : ∀ x ∈ D, ∀ y ∈ D, f x ≤ f y → m*(f y-f x) ≤ H (f y)-H (f x))
    (hu : ∀ x ∈ D, ∀ y ∈ D, f x ≤ f y → ∀ T : ℝ, |f x-f 0| ≤ T → |f y-f 0| ≤ T →
      H (f y)-H (f x) ≤ U*(B+T^k)*(f y-f x))
    {g w : V} (hg : HasGradientAt (ballSmooth F (1/4)) g 0)
    (hw : w ∈ D) (hb : 0 ≤ b) (hwv : f w-f 0 ≤ b) :
    let T := fun v : ℝ × S => deviation f b ((1/4:ℝ) • ballOffset v)
    ⟪g,w⟫ ≤ m*(f w-f 0) + 3*U*(B*(∫ v, T v ∂P) + ∫ v, T v^(k+1) ∂P) := by
  intro T
  let e := fun v : ℝ × S => (m*(f w-f 0) + 3*U*(B*T v + T v^(k+1)))/2
  have hct : Continuous (deviation f b) := by unfold deviation; fun_prop
  have hi : Integrable T P := by
    simpa [T] using ball_offset_continuous_integrable hct (0 : V) (1/4)
  have hiq : Integrable (fun v => T v^(k+1)) P := by
    simpa [T,Pi.pow_apply] using ball_offset_continuous_integrable (hct.pow (k+1)) (0 : V) (1/4)
  have hie : Integrable e P := ((integrable_const (m*(f w-f 0))).add
    (((hi.const_mul B).add hiq).const_mul (3*U))).div_const 2
  have h0 : (0:V) ∈ D := by simp
  have h3 := integrated_direction (x := (0:V)) (w := (1/2:ℝ) • w) hF hg e hie (by
    intro t ht v
    let y := (1/4:ℝ) • ballOffset v
    have hy : ‖y‖ ≤ 1/4 := by
      dsimp [y]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
      simpa using mul_le_mul_of_nonneg_left (ballOffset_norm v) (by norm_num : (0:ℝ)≤1/4)
    have h2 : (2:ℝ) • y ∈ D := by
      rw [mem_closedBall_zero_iff,norm_smul]; norm_num; linarith
    have hnew : y+(t/2) • w ∈ D := by
      apply mem_closedBall_zero_iff.mpr
      have hw' := mem_closedBall_zero_iff.mp hw
      have hh := norm_add_le y ((t/2) • w)
      rw [norm_smul (t/2) w,Real.norm_eq_abs,abs_of_nonneg (by linarith only [ht.1] : 0 ≤ t/2)] at hh
      nlinarith only [hh,hy,mul_le_mul_of_nonneg_left hw' (by linarith only [ht.1] : 0 ≤ t/2),ht.2]
    have hym : y ∈ D := mem_closedBall_zero_iff.mpr (by linarith)
    have hs := score_on_ray hconv H hm hU hmU hl hu h0 hym h2 hw hb hwv
      (by linarith only [ht.1] : 0 ≤ t/2) (by linarith only [ht.2] : t/2 ≤ 1/2)
    change F (0+t • ((1/2:ℝ) • w)+y)-F (0+y) ≤ t*e v
    rw [zero_add,zero_add,smul_smul,mul_one_div,add_comm _ y,heq _ hnew,heq _ hym]
    dsimp only [e,T,deviation,y] at hs ⊢
    linarith only [hs])
  rw [real_inner_smul_right] at h3
  change (1/2:ℝ)*⟪g,w⟫ ≤ ∫ v, (m*(f w-f 0) + 3*U*(B*T v + T v^(k+1)))/2 ∂P at h3
  have hsum : Integrable (fun v => B*T v + T v^(k+1)) P := (hi.const_mul B).add hiq
  rw [integral_div,integral_add (integrable_const _) (hsum.const_mul (3*U)),
    integral_const_mul (3*U),integral_add (hi.const_mul B) hiq,integral_const_mul B,integral_const] at h3
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h3
  linarith

end

end LongTails.Proofs.PreferenceDiscovery

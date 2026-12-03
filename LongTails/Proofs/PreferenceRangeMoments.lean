import LongTails.Proofs.PreferenceRangeWalk
import LongTails.Proofs.PreferenceDiscovery

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PreferenceRangeMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma clipped_layer {X : Ω → ℝ} (hX : Measurable X) (h0 : ∀ x, 0 ≤ X x)
    {a : ℝ} (ha : 0 ≤ a) (q : ℕ) :
    (∫ x, (min (X x) (2*a))^q ∂P) ≤
      (∫ x, (min (X x) a)^q ∂P) + (2*a)^q * P.real {x | a < X x} := by
  let A := {x | a < X x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hX
  have hi {b : ℝ} (hb : 0 ≤ b) : Integrable (fun x => min (X x) b ^ q) P := by
    apply Integrable.of_bound ((hX.min measurable_const).pow_const q).aestronglyMeasurable (b^q)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_min (h0 x) hb) _)]
    exact pow_le_pow_left₀ (le_min (h0 x) hb) (min_le_right _ _) _
  have hind := (integrable_const (μ := P) ((2*a)^q)).indicator hA
  have h := integral_mono (hi (by linarith : 0 ≤ 2*a)) ((hi ha).add hind) (fun x => by
    change min (X x) (2*a)^q ≤ min (X x) a ^q + A.indicator (fun _ => (2*a)^q) x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact (pow_le_pow_left₀ (le_min (h0 x) (by linarith)) (min_le_right _ _) _).trans
        (le_add_of_nonneg_left (pow_nonneg (le_min (h0 x) ha) _))
    · have hxa : X x ≤ a := le_of_not_gt hx
      simp [indicator_of_notMem hx, min_eq_left hxa, min_eq_left (show X x ≤ 2*a by linarith)])
  simp only [Pi.add_apply] at h
  rw [integral_add (hi ha) hind, integral_indicator_const _ hA] at h
  simpa [A,smul_eq_mul,mul_comm] using h

lemma dyadic_moment {X : Ω → ℝ} (hX : Measurable X) (h0 : ∀ x, 0 ≤ X x)
    {s : ℝ} (hs : 0 ≤ s) (q n : ℕ) (hcap : ∀ x, X x ≤ 2^n*s)
    (ht : ∀ j < n, P.real {x | 2^j*s < X x} ≤ ((2:ℝ)^((j+1)*(q+1)))⁻¹) :
    (∫ x, X x ^ q ∂P) ≤ 2*s^q := by
  have bound (l : ℕ) (hl : l ≤ n) :
      (∫ x, (min (X x) (2^l*s))^q ∂P) ≤ (2 - ((2:ℝ)^l)⁻¹)*s^q := by
    induction l with
    | zero =>
      simp only [pow_zero,one_mul,inv_one]
      norm_num
      have hi : Integrable (fun x => min (X x) s ^ q) P := by
        apply Integrable.of_bound ((hX.min measurable_const).pow_const q).aestronglyMeasurable (s^q)
        filter_upwards [] with x
        simpa [Real.norm_eq_abs, abs_of_nonneg (le_min (h0 x) hs)] using
          pow_le_pow_left₀ (le_min (h0 x) hs) (min_le_right (X x) s) q
      simpa using integral_mono hi (integrable_const (μ := P) (s^q))
        (fun x => pow_le_pow_left₀ (le_min (h0 x) hs) (min_le_right (X x) s) q)
    | succ l ih =>
      have hprev := ih (by omega)
      have hstep := clipped_layer (P := P) hX h0 (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^l) hs) q
      have hb := mul_le_mul_of_nonneg_left (ht l (by omega))
        (pow_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^l) hs)) q)
      have hid : (2*(2^l*s))^q * ((2:ℝ)^((l+1)*(q+1)))⁻¹ = ((2:ℝ)^(l+1))⁻¹*s^q := by
        rw [pow_mul, pow_succ ((2:ℝ)^(l+1)), show 2*((2:ℝ)^l*s) = (2:ℝ)^(l+1)*s by ring, mul_pow]
        field_simp
      rw [hid] at hb
      rw [show 2*((2:ℝ)^l*s) = (2:ℝ)^(l+1)*s by ring] at hstep
      rw [pow_succ (2:ℝ) l,mul_inv_rev] at hb ⊢
      rw [pow_succ (2:ℝ) l] at hstep
      rw [show 2*((2:ℝ)^l*s) = (2:ℝ)^l*2*s by ring] at hb
      linarith only [hstep,hprev,hb]
  have hh := bound n le_rfl
  simp only [min_eq_left (hcap _)] at hh
  nlinarith only [hh,mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n)) (pow_nonneg hs q)]

lemma moment_interpolate {X : Ω → ℝ} (h0 : ∀ x, 0 ≤ X x) {s : ℝ} (hs : 0 < s)
    {j q : ℕ} (hj : j ≤ q) (hi : Integrable (fun x => X x ^ j) P)
    (hq : Integrable (fun x => X x ^ q) P) (hm : (∫ x, X x^q ∂P) ≤ s^q) :
    (∫ x, X x^j ∂P) ≤ 2*s^j := by
  have hp : 0 < s^(q-j) := pow_pos hs _
  have hh := integral_mono (hi.const_mul (s^(q-j))) ((integrable_const (s^q)).add hq) (fun x => by
    change s^(q-j)*X x ^j ≤ s^q + X x^q
    rcases le_total (X x) s with h | h
    · have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 x) h j) hp.le
      rw [← pow_add, Nat.sub_add_cancel hj] at h'
      exact h'.trans (le_add_of_nonneg_right (pow_nonneg (h0 x) q))
    · have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le h (q-j)) (pow_nonneg (h0 x) j)
      rw [← pow_add, Nat.sub_add_cancel hj] at h'
      exact h'.trans (le_add_of_nonneg_left (pow_nonneg hs.le q)))
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul, integral_add (integrable_const _) hq,integral_const] at hh
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hh
  apply le_of_mul_le_mul_left _ hp
  rw [show s^(q-j)*(2*s^j) = 2*s^q by rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hj]]
  linarith

section

open OracleTemplate.ZerothOrder

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "S" => sphere (0 : V) 1
local notation "Q" => (sphereLaw V : Measure S)
local notation "R" => (radialLaw d (NeZero.pos d) : Measure ℝ)
local notation "D" => closedBall (0 : V) 1

noncomputable def positive (f : V → ℝ) (u : S) := max (f ((1/2:ℝ) • (u:V))-f 0) 0

noncomputable def envelope (f : V → ℝ) (u : S) := max (positive f u)
  (positive f (sphereRotate (LinearIsometryEquiv.neg ℝ) u))

omit [NeZero d] in
lemma envelope_nonneg (f : V → ℝ) (u : S) : 0 ≤ envelope f u :=
  (le_max_right _ _ : 0 ≤ positive f u).trans (le_max_left _ _)

omit [NeZero d] in
lemma envelope_continuous {f : V → ℝ} (hf : Continuous f) : Continuous (envelope f) := by
  unfold envelope positive
  change Continuous (fun u : S => max (max (f ((1/2:ℝ) • (u:V))-f 0) 0)
    (max (f ((1/2:ℝ) • (-(u:V)))-f 0) 0))
  fun_prop

lemma envelope_moment {f : V → ℝ} (hf : Continuous f) (q : ℕ) :
    (∫ v : ℝ × S, envelope f v.2^q ∂(R).prod Q) ≤ 2*(∫ u:S, positive f u^q ∂Q) := by
  let neg := sphereRotate (LinearIsometryEquiv.neg ℝ : V ≃ₗᵢ[ℝ] V)
  have hc : Continuous (positive f) := by unfold positive; fun_prop
  have hneg : Continuous (fun u : S => positive f (neg u)) := by
    change Continuous (fun u : S => max (f ((1/2:ℝ) • (-(u:V)))-f 0) 0)
    fun_prop
  have hi {F : S → ℝ} (h : Continuous F) : Integrable F Q :=
    integrableOn_univ.mp (h.continuousOn.integrableOn_compact isCompact_univ)
  have h1 : Integrable (fun u : S => positive f u^q) Q := hi (hc.pow _)
  have h2 : Integrable (fun u : S => positive f (neg u)^q) Q := hi (hneg.pow _)
  have hE := (envelope_continuous hf).pow q
  rw [← integral_map (measurePreserving_snd (μ := R) (ν := Q)).measurable.aemeasurable
    (f := fun u:S => envelope f u^q) hE.measurable.aestronglyMeasurable, measurePreserving_snd.map_eq]
  have h := integral_mono (hi hE) (h1.add h2) (fun u => by
    change envelope f u^q ≤ positive f u^q + positive f (neg u)^q
    rcases le_total (positive f u) (positive f (neg u)) with h | h
    · change max (positive f u) (positive f (neg u)) ^ q ≤ _
      rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (le_max_right _ _ : 0 ≤ positive f u) q)
    · change max (positive f u) (positive f (neg u)) ^ q ≤ _
      rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg (le_max_right _ _ : 0 ≤ positive f (neg u)) q))
  change (∫ u:S, envelope f u^q ∂Q) ≤ ∫ u:S, positive f u^q + positive f (neg u)^q ∂Q at h
  rw [integral_add h1 h2] at h
  have hn := sphereLaw_integral_rotate V (LinearIsometryEquiv.neg ℝ) (fun u => positive f u^q)
  change (∫ u:S, positive f (neg u)^q ∂Q) = _ at hn
  linarith only [h,hn]

omit [NeZero d] in
lemma radial_le_envelope {f : V → ℝ} (hc : ConvexOn ℝ D f) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (z : ℝ × S) : |f (s • ballOffset z)-f 0| ≤ envelope f z.2 := by
  let r := max 0 (min 1 z.1)
  have hr : 0 ≤ r := le_max_left _ _
  have hr' : r ≤ 1 := max_le zero_le_one (min_le_left _ _)
  let y := (1/2:ℝ) • (z.2:V)
  have hy : ‖y‖ ≤ 1 := by
    dsimp [y]; rw [norm_smul,mem_sphere_zero_iff_norm.mp z.2.property]; norm_num
  have hny : -y ∈ D := by simpa [mem_closedBall_zero_iff] using hy
  have h := PreferenceDiscovery.ray_envelope hc (by simp) (mem_closedBall_zero_iff.mpr hy) hny
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hs) hr)
    (show 2*s*r ≤ 1 by nlinarith only [mul_le_mul_of_nonneg_left hr' (mul_nonneg (by norm_num : (0:ℝ)≤2) hs),hs'])
  have he : (2*s*r) • y = s • ballOffset z := by dsimp [y,ballOffset,r]; module
  rw [he] at h
  exact h.trans (max_le_max (le_max_left _ _) (by
    change f (-((1/2:ℝ) • (z.2:V))) - f 0 ≤ max (f ((1/2:ℝ) • (-(z.2:V)))-f 0) 0
    rw [smul_neg]
    exact le_max_left _ _))

lemma envelope_shift {f : V → ℝ} (hf : Continuous f) {h : ℝ} (hh : 0 ≤ h) (k : ℕ)
    (hm : (∫ u:S, positive f u^(k+1) ∂Q) ≤ 2*h^(k+1))
    {s : ℝ} (hs : h ≤ s) (a : ℝ) (ha : 0 ≤ a) :
    (∫ z : ℝ × S, ((1+a)*max s (envelope f z.2))^(k+1) ∂(R).prod Q) ≤
      (5*(1+a)*s)^(k+1) := by
  let q := k+1
  let M := (R).prod Q
  have hE := envelope_moment hf q
  have hq (F : S → ℝ) (hF : Continuous F) : Integrable (fun z : ℝ × S => F z.2 ^ q) M :=
    (measurePreserving_snd (μ := R) (ν := Q)).integrable_comp_of_integrable
      (integrableOn_univ.mp ((hF.pow q).continuousOn.integrableOn_compact isCompact_univ))
  have hs' := hh.trans hs
  have han : 0 ≤ 1+a := by linarith
  have he (z : ℝ × S) : (max s (envelope f z.2))^q ≤ s^q + envelope f z.2^q := by
    rcases le_total s (envelope f z.2) with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg hs' q)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (envelope_nonneg _ _) q)
  have h₁ := hq _ (envelope_continuous hf)
  have h₂ := hq (fun u => max s (envelope f u)) (continuous_const.max (envelope_continuous hf))
  have hI := integral_mono h₂ ((integrable_const (s^q)).add h₁) he
  change (∫ z : ℝ × S, (max s (envelope f z.2))^q ∂M) ≤ ∫ z : ℝ × S, s^q + envelope f z.2^q ∂M at hI
  rw [integral_add (integrable_const _) h₁,integral_const] at hI
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hI
  have hhq := pow_le_pow_left₀ hh hs q
  have hb : (∫ z : ℝ × S, (max s (envelope f z.2))^q ∂M) ≤ 5*s^q := by
    change (∫ z : ℝ × S, envelope f z.2^q ∂M) ≤ _ at hE
    linarith only [hI,hE,hm,hhq]
  have h5 : (5:ℝ) ≤ 5^q := by
    dsimp [q]; rw [pow_succ]
    linarith only [one_le_pow₀ (by norm_num : 1 ≤ (5:ℝ)) (n := k)]
  simp only [mul_pow,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb (pow_nonneg han q)).trans (by
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (pow_nonneg han q)) (pow_nonneg hs' q)])

end

end LongTails.Proofs.PreferenceRangeMoments

import LongTails.Proofs.BrightnessNativeInitialization
import LongTails.Proofs.FrozenReadoutCoordinates
import LongTails.Proofs.FrozenAxialFeasibility
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Filter Asymptotics
open scoped Topology RealInnerProductSpace
open LongTails.Setups.BrightnessFrozenReadout

namespace LongTails.Proofs.FrozenRotationHorizon

open BrightnessRotationClearance
open BrightnessNativeInitialization (raw_opening detail_score)
open LongTails.Setups.ManySampleConvolutionalPerceptron (Space)

lemma log_power_small (a : ℝ) :
    (fun R : ℝ => (Real.log R)^a) =o[atTop] id := by
  change (fun R : ℝ => (Real.log R)^a) =o[atTop] (fun R : ℝ => R)
  simpa using isLittleO_log_rpow_rpow_atTop a (s := 1) zero_lt_one

lemma window_bounds (a : ℝ) (ha : 1 < a) :
    ∀ᶠ R in atTop, 1 ≤ Real.log R ∧ 1 ≤ R ∧
      1 ≤ (window a R : ℝ) ∧ (window a R : ℝ) ≤ R/(Real.log R)^a ∧
      (2:ℝ)^a * R * radius a (window a R) ≥ 1 := by
  have ha₀ := zero_lt_one.trans ha
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ),
    (log_power_small a).bound zero_lt_one] with R hl hR hsmall
  have hR₀ := zero_lt_one.trans_le hR
  have hl₀ := zero_lt_one.trans_le hl
  have hp := Real.rpow_pos_of_pos hl₀ a
  have hpr : (Real.log R)^a ≤ R := by
    simpa [Real.norm_eq_abs,abs_of_pos hp,abs_of_pos hR₀] using hsmall
  have hh : 1 ≤ R/(Real.log R)^a := (one_le_div hp).mpr hpr
  let K := window a R
  have hK₁ : 1 ≤ K := (Nat.one_le_floor_iff _).mpr hh
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hK₁
  have hcap : (K:ℝ) ≤ R/(Real.log R)^a := Nat.floor_le (zero_le_one.trans hh)
  have hK₂ : (K:ℝ) ≤ R := hcap.trans (div_le_self hR₀.le (Real.one_le_rpow hl ha₀.le))
  have hlog := Real.log_le_log (zero_lt_one.trans_le hK) hK₂
  have hlog₀ := Real.log_nonneg hK
  refine ⟨hl,hR,hK,hcap,?_⟩
  change 1 ≤ (2:ℝ)^a * R * radius a K
  rw [radius,max_eq_right hK,← div_eq_mul_inv,one_le_div (by positivity)]
  have hpow := Real.rpow_le_rpow (by linarith : 0 ≤ 1+Real.log (K:ℝ))
    (by linarith : 1+Real.log (K:ℝ) ≤ 2*Real.log R) ha₀.le
  calc
    _ ≤ (R/(Real.log R)^a) * (2*Real.log R)^a :=
      mul_le_mul hcap hpow (by positivity) (by positivity)
    _ = _ := by rw [Real.mul_rpow zero_le_two hl₀.le]; field_simp

lemma window_small (a : ℝ) (ha : 1 < a) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ R in atTop, (window a R : ℝ) * Real.log R ≤ v*R := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp Real.tendsto_log_atTop
  filter_upwards [h.eventually_le_const hv,window_bounds a ha] with R he ⟨hl,hR,_,hK,_⟩
  have hl₀ := zero_lt_one.trans_le hl
  change (Real.log R)^(-(a-1)) ≤ v at he
  rw [show -(a-1) = 1-a by ring,Real.rpow_sub hl₀,Real.rpow_one] at he
  calc
    _ ≤ (R/(Real.log R)^a)*Real.log R := mul_le_mul_of_nonneg_right hK hl₀.le
    _ = (Real.log R / (Real.log R)^a)*R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (zero_le_one.trans hR)

lemma costs {R m D H B debt c δ G K : ℝ}
    (hR : 0 < R) (hm : 0 < m) (hD : 0 ≤ D) (hH : 0 < H) (hB : 0 < B)
    (hs : 0 < debt) (hc : 0 < c) (hK : 0 ≤ K) (hl : 1 ≤ Real.log R)
    (hlo : c ≤ R*δ) (hhi : δ ≤ G)
    (hsize : 16*D*(1+m*G/(8*H^2)) ≤ c*R)
    (ht : K*Real.log R ≤ min (m*c/(8*H^2)) (m*c*debt/(16*B*H^2))*R) :
    0 < δ ∧ 16*D*(1+m*δ/(8*H^2)) ≤ δ*R^2 ∧
      K*H^2 ≤ R^2*(m*δ/8) ∧ K*(16*B/(m*δ)*Real.log R)*H^2 ≤ R^2*debt := by
  have hδ : 0 < δ := pos_of_mul_pos_right (hc.trans_le hlo) hR.le
  have hRδ := mul_le_mul_of_nonneg_right hlo hR.le
  have hh : K ≤ K*Real.log R := le_mul_of_one_le_right hK hl
  have h₁ := hh.trans (ht.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hR.le))
  have h₂ := ht.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hR.le)
  have h₃ : 16*D*(1+m*δ/(8*H^2)) ≤ 16*D*(1+m*G/(8*H^2)) := by gcongr
  refine ⟨hδ,by nlinarith only [h₃,hsize,hRδ],?_,?_⟩
  · have hcross := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 8*H^2)
    field_simp at hcross
    nlinarith only [hcross,mul_le_mul_of_nonneg_left hRδ hm.le]
  · have hcross := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 16*B*H^2)
    field_simp at hcross
    apply le_of_mul_le_mul_right (a := m*δ) _ (mul_pos hm hδ)
    field_simp
    nlinarith only [hcross,mul_le_mul_of_nonneg_left hRδ (mul_pos hm hs).le]

open LongTails.Setups.ManySampleConvolutionalPerceptron (axis)
open LongTails.Setups.BrightnessScaledTwoTap (centered)
open LongTails.Setups.TwoSampleQuadraticPerceptron (shift)
open ManySampleConvolutionalPerceptronGeometry (axis_shift_inner)
open BrightnessScaledCoordinates (centered_orthogonal)

lemma detail (X : Cohort) (s : Space X.d) (hg : gain s ≠ 0) (i : Fin X.n) :
    ⟪gain s • centered s.2, filtered X s i⟫ = X.detailScore s i := by
  have hz := centered_orthogonal X.d.property (X.x i)
  have hs : ⟪axis X.d,shift (X.z i)⟫ = 0 := (axis_shift_inner _).trans hz
  have hz' : ⟪axis X.d,X.z i⟫ = 0 := hz
  simp only [filtered,Cohort.detailScore,real_inner_smul_right,real_inner_smul_left,
    inner_add_right,centered,inner_sub_left]
  erw [hz',hs]
  rw [real_inner_comm (X.z i) s.2,real_inner_comm (shift (X.z i)) s.2]
  field_simp [hg]
  ring

lemma identical_phase (X : Cohort) (s : Space X.d) {R : ℝ} (hg : gain s ≠ 0)
    (T : ℕ) (b : ℝ) (j : ℕ) :
    (coordinates X s R T b).phase j = (X.raw s R T).phase j := by
  unfold RawParams.phase
  congr 2
  unfold RawParams.b mean
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change X.dc i * vote (_ + ⟪gain s • centered s.2,filtered X s i⟫) = _
  rw [detail X s hg,← detail_score X s R T i]
  rfl

lemma large_valid (X : Cohort) (hX : X.Regular) (s : Space X.d) (hg : gain s ≠ 0)
    (a : ℝ) (ha : 1 < a) {c : ℝ} (hc : 0 < c)
    (hclear : ∀ R T k, c * radius a k ≤ ‖(X.raw s R T).phase k‖)
    (i j : Fin X.n) (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1)
    (hcancel : u*X.dc i+(1-u)*X.dc j=0)
    (b : ℝ) (hb : 0 < b) (hdebt : u*X.detailScore s i+(1-u)*X.detailScore s j ≤ -b) :
    ∀ᶠ R in atTop, spec.valid ⟨X,s,R,a,b⟩ := by
  let p₀ := coordinates X s 1 0 b
  let H := p₀.H
  have hsup (l : Fin X.n) : ‖filtered X s l‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun t => ‖filtered X s t‖) :=
    Finset.le_sup' (fun t => ‖filtered X s t‖) (Finset.mem_univ l)
  have hH : 0 < H := by
    change 0 < 1 + _
    linarith [hsup 0,norm_nonneg (filtered X s 0)]
  let B := 1 + |p₀.t| *X.D + H*‖p₀.w‖
  let C := c/(2:ℝ)^a
  let G := ‖p₀.phase 0‖
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by
    dsimp only [B]
    have := hX.brightness
    positivity
  let v := min (X.m*C/(8*H^2)) (X.m*C*b/(16*B*H^2))
  have hv' : 0 < v := by
    dsimp only [v]
    have := hX.lower
    positivity
  filter_upwards [window_bounds a ha, window_small a ha hv',
    eventually_ge_atTop (16*X.D*(1+X.m*G/(8*H^2))/C)] with R ⟨hl,hR,_,_,hδ⟩ ht hsize
  let K := window a R
  let p := coordinates X s R K b
  have hd : c * radius a K ≤ p.δ := by
    apply Finset.le_inf'
    intro j _
    rw [identical_phase X s hg K b]
    exact (mul_le_mul_of_nonneg_left (radius_antitone (zero_lt_one.trans ha).le
      (Nat.le_of_lt_succ j.isLt)) hc.le).trans (hclear R K j)
  have hhi : p.δ ≤ G := Finset.inf'_le _ (Finset.mem_univ (0 : Fin (K+1)))
  have hlow : C ≤ R*p.δ := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two a)).mpr
    have h := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2:ℝ)^a * R)
    exact le_trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ hc.le)
      (by nlinarith only [h])
  obtain ⟨hpos,hsize',hfast,hslow⟩ := costs (zero_lt_one.trans_le hR) hX.lower hX.brightness.le
    hH hB hb hC (Nat.cast_nonneg K) hl hlow hhi
    (by simpa [mul_comm C R] using (div_le_iff₀ hC).mp hsize) ht
  refine ⟨hX,hg,ha,⟨hl,zero_lt_one.trans_le hR,hX.lower,hpos,hH,hb,hX.minDC,?_,?_,
    ⟨X.i,X.j,hX.pos,hX.neg⟩,⟨i,j,u,hu,hv,hcancel,?_⟩,hsize'⟩,hfast,hslow⟩
  · intro l
    have hh := (hX.geometry.1 l).1
    change |Real.sqrt 2*X.dc l| ≤ X.D at hh
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hh
    exact (le_mul_of_one_le_left (abs_nonneg _) (Real.le_sqrt_of_sq_le (by norm_num))).trans hh
  · intro l
    exact (hsup l).trans (le_add_of_nonneg_left zero_le_one)
  · change u*⟪gain s • centered s.2,filtered X s i⟫ +
      (1-u)*⟪gain s • centered s.2,filtered X s j⟫ ≤ -b
    simpa only [detail X s hg] using hdebt

end LongTails.Proofs.FrozenRotationHorizon

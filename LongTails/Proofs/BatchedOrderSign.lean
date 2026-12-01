import LongTails.Proofs.BatchedOrderMomentScale
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

open MeasureTheory ProbabilityTheory Finset

namespace LongTails.Proofs.BatchedOrderSign

open BatchedOrderMomentScale BatchedOrderSmallMoments BatchedOrderStandardized

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [MeasurableSpace Ω] in
lemma scale_event (X : ℕ → Ω → ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) (v : ℝ) :
    {ω | (∑ i ∈ range n, X i ω) ≤ -v} =
      {ω | (∑ i ∈ range n, X i ω / s) ≤ -(v / s)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, ← sum_div, ← neg_div, div_le_div_iff_of_pos_right hs]

lemma low_sign (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) {q : ENNReal} (hq : 1 < q) (hq2 : q ≤ 2)
    {G μ : ℝ} (hG : 0 ≤ G) (hμ : 0 < μ) (hX : ∀ i, eLpNorm (X i) q P ≤ ENNReal.ofReal G)
    {n : ℕ} (hn : 0 < n) (hb : 4096 * G ≤ μ * (n : ℝ) ^ (1 - q.toReal⁻¹)) :
    P.real {ω | (∑ i ∈ range n, X i ω) ≤ -((n : ℝ) * μ)} ≤ 1/4 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let s := (n : ℝ) * μ
  have hs : 0 < s := mul_pos hn' hμ
  have hfin : q ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hq2
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hq1 : (1 : ℝ) ≤ q.toReal := by
    simpa using (ENNReal.toReal_mono hfin hq.le)
  have hq2' : q.toReal ≤ 2 := by
    simpa using (ENNReal.toReal_mono (by norm_num : (2 : ENNReal) ≠ ⊤) hq2)
  have hmem i : MemLp (X i) q P := (hX i).trans_lt ENNReal.ofReal_lt_top
  let Y := fun i ω => X i ω / s
  have hy i : MemLp (Y i) q P := by
    simpa [Y, div_eq_mul_inv, mul_comm] using (hmem i).const_mul s⁻¹
  have hY i : Measurable (Y i) := (hm i).div_const _
  rw [scale_event X n hs s, div_self hs.ne']
  apply low_moment_sign Y hY (hi.comp (fun _ x => x / s) (fun _ => measurable_id.div_const _))
    (fun i => (hy i).integrable hq.le) (fun i => by simp [Y, integral_div, h0 i])
    hq1 hq2' (fun i => (integrable_norm_rpow_iff (hY i).aestronglyMeasurable hq0 hfin).mpr (hy i)) n
  have hsc := relative_budget hn (zero_lt_one.trans_le hq1) hs hG (μ := μ)
  have hterm := hsc.2 hb
  rw [show (n : ℝ) * μ / s = 1 from div_self hs.ne'] at hterm
  let t := G * (n : ℝ)^q.toReal⁻¹ / s
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hG (Real.rpow_nonneg hn'.le _)) hs.le
  have ht1 : t ≤ 1 / 4096 := by dsimp [t]; linarith
  calc
    _ ≤ ∑ _i ∈ range n, (G / s)^q.toReal :=
      sum_le_sum (fun i _ => scaled_moment (hm i) hq0 hfin hG hs (hX i))
    _ = t ^ q.toReal := by simpa [t] using hsc.1
    _ ≤ t := by simpa using Real.rpow_le_rpow_of_exponent_ge' ht (by linarith : t ≤ 1) zero_le_one hq1
    _ ≤ _ := by linarith

lemma cheb_sign (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (h2 : ∀ i, MemLp (X i) 2 P)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) {n : ℕ} {s : ℝ} (hs : 0 < s)
    (hv : 4 * n * (∫ ω, X 0 ω ^ 2 ∂P) ≤ s ^ 2) :
    P.real {ω | (∑ i ∈ range n, X i ω) ≤ -s} ≤ 1/4 := by
  let S := ∑ i ∈ range n, X i
  have he ω : S ω = ∑ i ∈ range n, X i ω := by simp [S]
  have hS : MemLp S 2 P := by
    rw [show S = fun ω => ∑ i ∈ range n, X i ω from funext he]
    exact memLp_finsetSum _ (fun i _ => h2 i)
  have hmean : ∫ ω, S ω ∂P = 0 := by
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => (h2 i).integrable (by norm_num))]
    simp [h0]
  have hvar : Var[S;P] = n * (∫ ω, X 0 ω ^ 2 ∂P) := by
    rw [show S = ∑ i ∈ range n, X i from rfl,
      IndepFun.variance_sum (fun i _ => h2 i) (fun _ _ _ _ h => hi.indepFun h)]
    simp_rw [fun i => (hid i).variance_eq, variance_of_integral_eq_zero (hm 0).aemeasurable (h0 0)]
    simp
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hS hs)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h
  refine (measureReal_mono (μ := P) (s₂ := {ω | s ≤ |S ω - ∫ w, S w ∂P|}) ?_).trans (h.trans ?_)
  · intro ω hω
    change s ≤ |S ω - ∫ w, S w ∂P|
    rw [hmean, sub_zero, he]
    exact (by change (∑ i ∈ range n, X i ω) ≤ -s at hω; linarith [neg_abs_le (∑ i ∈ range n, X i ω)])
  · rw [hvar, div_le_iff₀ (sq_pos_of_pos hs)]
    linarith

lemma high_sign (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    {q : ENNReal} (hq : 2 ≤ q) {G μ : ℝ} (hG : 0 < G) (hμ : 0 < μ)
    (hX : ∀ i, eLpNorm (X i) q P ≤ ENNReal.ofReal G)
    {n : ℕ} (hn : 0 < n) (hb : 4096 * G ≤ μ * (n : ℝ) ^ (1 - q.toReal⁻¹)) :
    P.real {ω | (∑ i ∈ range n, X i ω) ≤ -((n : ℝ) * μ)} ≤
      1/2 - min 1 (Real.sqrt n * μ / G) / 64 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hX2 i : eLpNorm (X i) 2 P ≤ ENNReal.ofReal G :=
    (eLpNorm_le_eLpNorm_of_exponent_le hq).trans (hX i)
  have hm2 i : MemLp (X i) 2 P := (hX2 i).trans_lt ENNReal.ofReal_lt_top
  let v := ∫ ω, X 0 ω ^ 2 ∂P
  have hv : 0 ≤ v := integral_nonneg (fun _ => sq_nonneg _)
  have hvG : v ≤ G^2 := by
    simpa [v, sq_abs] using moment_bound (hm 0) (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num) hG.le (hX2 0)
  have hnμ := mul_pos hn' hμ
  by_cases hc : 4 * n * v ≤ ((n : ℝ) * μ)^2
  · have h := cheb_sign X hm hi hid hm2 h0 hnμ hc
    linarith [min_le_left (1 : ℝ) (Real.sqrt n * μ / G)]
  push Not at hc
  let T := Real.sqrt ((n : ℝ) * v)
  have hT2 : T ^ 2 = n * v := Real.sq_sqrt (mul_nonneg hn'.le hv)
  have hT : 0 < T := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ((n : ℝ)*μ)] : 0 < n*v)
  let z := (n : ℝ) * μ / T
  have hz : 0 < z := div_pos hnμ hT
  have hz2 : z ≤ 2 := (div_le_iff₀ hT).mpr (by nlinarith [sq_nonneg ((n : ℝ)*μ-2*T)])
  have hTG : T ≤ Real.sqrt n * G := by
    have h := mul_le_mul_of_nonneg_left hvG hn'.le
    have he : (Real.sqrt n * G)^2 = (n : ℝ)*G^2 := by rw [mul_pow, Real.sq_sqrt hn'.le]
    exact le_of_sq_le_sq (by linarith) (mul_nonneg (Real.sqrt_nonneg _) hG.le)
  have hcomp : Real.sqrt n * μ / G ≤ z := by
    rw [div_le_div_iff₀ hG hT]
    calc
      _ ≤ Real.sqrt n * μ * (Real.sqrt n * G) := mul_le_mul_of_nonneg_left hTG (by positivity)
      _ = _ := by nlinarith only [congrArg (fun x : ℝ => x * μ * G) (Real.sq_sqrt hn'.le)]
  let Y := fun i ω => X i ω / T
  have hym i : Measurable (Y i) := (hm i).div_const _
  have hyi : iIndepFun Y P := hi.comp (fun _ x => x / T) (fun _ => measurable_id.div_const _)
  have hyd i : IdentDistrib (Y i) (Y 0) P P := (hid i).comp (measurable_id.div_const _)
  have hy0 : ∫ ω, Y 0 ω ∂P = 0 := by simp [Y, integral_div, h0]
  have hy2 : MemLp (Y 0) 2 P := by
    simpa [Y, div_eq_mul_inv, mul_comm] using (hm2 0).const_mul T⁻¹
  have hu : n * (∫ ω, Y 0 ω ^ 2 ∂P) = 1 := by
    simp only [Y, div_pow]
    rw [integral_div, ← mul_div_assoc, ← hT2, div_self (pow_ne_zero _ hT.ne')]
  rw [scale_event X n hT ((n : ℝ)*μ)]
  suffices hh : P.real {ω | (∑ i ∈ range n, Y i ω) ≤ -z} ≤ 1/2 - z/64 by
    linarith [(min_le_right (1 : ℝ) _).trans hcomp]
  by_cases htop : q = ⊤
  · subst q
    have ha : ∀ᵐ ω ∂P, |X 0 ω| ≤ G := by
      filter_upwards [enorm_ae_le_eLpNormEssSup (X 0) P] with ω hw
      have h := hw.trans (show eLpNormEssSup (X 0) P ≤ ENNReal.ofReal G by simpa [eLpNorm_exponent_top (hm 0).aestronglyMeasurable] using hX 0)
      simpa [Real.norm_eq_abs] using ENNReal.toReal_le_of_le_ofReal hG.le h
    have hm3 : MemLp (X 0) 3 P :=
      ((eLpNorm_le_eLpNorm_of_exponent_le (le_top : (3 : ENNReal) ≤ ⊤)).trans (hX 0)).trans_lt ENNReal.ofReal_lt_top
    have hy3 : MemLp (Y 0) 3 P := by
      simpa [Y, div_eq_mul_inv, mul_comm] using hm3.const_mul T⁻¹
    apply third_sum Y hym hyi hyd hy3 hy0 hn hz hz2 _ hu
    have hs : (∫ ω, |Y 0 ω|^3 ∂P) ≤ G/T * (∫ ω, Y 0 ω^2 ∂P) := by
      rw [← integral_const_mul]
      apply integral_mono_ae
      · simpa [Real.norm_eq_abs] using (hy3.integrable_norm_pow (p := 3) (by norm_num))
      · exact hy2.integrable_sq.const_mul _
      filter_upwards [ha] with ω hw
      have hh : |Y 0 ω| ≤ G/T := by simpa [Y, abs_div, abs_of_pos hT] using div_le_div_of_nonneg_right hw hT.le
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (Y 0 ω)), sq_abs (Y 0 ω),
        congrArg (fun x : ℝ => |Y 0 ω| * x) (sq_abs (Y 0 ω))]
    have he := mul_le_mul_of_nonneg_left hs hn'.le
    have he' : (n : ℝ) * (G/T * (∫ ω, Y 0 ω^2 ∂P)) = G/T := by
      rw [mul_left_comm, hu, mul_one]
    rw [he'] at he
    simp at hb
    have hc' : 4096 * (G/T) ≤ z := by
      dsimp [z]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hT.le
    linarith [div_nonneg hG.le hT.le]
  · have hq0 : q ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ENNReal) < 2) hq).ne'
    have hq2 : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono htop hq
    let t := G * (n : ℝ)^q.toReal⁻¹ / T
    have ht : 0 < t := div_pos (mul_pos hG (Real.rpow_pos_of_pos hn' _)) hT
    have hmem : MemLp (X 0) q P := (hX 0).trans_lt ENNReal.ofReal_lt_top
    have hymem : MemLp (Y 0) q P := by
      simpa [Y, div_eq_mul_inv, mul_comm] using hmem.const_mul T⁻¹
    have hsc := relative_budget hn (by linarith : 0 < q.toReal) hT hG.le (μ := μ)
    apply finite_sum Y hym hyi hyd hy2 hy0 hn hz hz2 hq2 ht (hsc.2 hb)
      ((integrable_norm_rpow_iff (hym 0).aestronglyMeasurable hq0 htop).mpr hymem) _ hu
    exact (mul_le_mul_of_nonneg_left (scaled_moment (hm 0) hq0 htop hG.le hT (hX 0)) hn'.le).trans_eq hsc.1

lemma sign_margin (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    {q : ENNReal} (hq : 1 < q) {G μ : ℝ} (hG : 0 < G) (hμ : 0 < μ)
    (hX : ∀ i, eLpNorm (X i) q P ≤ ENNReal.ofReal G)
    {n : ℕ} (hn : 0 < n) (hb : 4096 * G ≤ μ * (n : ℝ) ^ (1 - q.toReal⁻¹)) :
    P.real {ω | (∑ i ∈ range n, X i ω) ≤ -((n : ℝ)*μ)} ≤
      1/2 - min 1 (Real.sqrt n * μ / G) / 64 := by
  rcases le_total q 2 with h | h
  · have hl := low_sign X hm hi h0 hq h hG.le hμ hX hn hb
    linarith [min_le_left (1 : ℝ) (Real.sqrt n * μ / G)]
  · exact high_sign X hm hi hid h0 h hG hμ hX hn hb

end LongTails.Proofs.BatchedOrderSign

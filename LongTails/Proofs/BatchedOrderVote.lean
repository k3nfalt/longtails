import LongTails.Algorithms.BatchedOrderSampling
import LongTails.Proofs.BatchedOrderMajority

open MeasureTheory ProbabilityTheory Finset
open LongTails.Algorithms.BatchedOrderSampling

namespace LongTails.Proofs.BatchedOrderVote

def valid (x y η : ℝ) (b : Bool) : Prop := if b then x ≤ y + η else y ≤ x + η

noncomputable def bit {Ξ : Type*} (u v : Ξ → ℝ) {n : ℕ} (s : Fin n → Ξ) : Bool :=
  decide (∑ i, u (s i) ≤ ∑ i, v (s i))

lemma measurable_bit {Ξ : Type*} [MeasurableSpace Ξ] {u v : Ξ → ℝ} (hu : Measurable u)
    (hv : Measurable v) (n : ℕ) : Measurable (@bit Ξ u v n) := by
  classical
  exact measurable_to_countable' (fun b => by
    cases b <;> simp [bit,Set.preimage] <;> measurability)

lemma missed_order {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (u v : Ξ → ℝ) (hu : Measurable u) (hv : Measurable v)
    (hui : Integrable u ν) (hvi : Integrable v ν) {x y : ℝ}
    (hux : ∫ s, u s ∂ν = x) (hvy : ∫ s, v s ∂ν = y)
    {q : ENNReal} (hq : 1 < q) {K γ D : ℝ} (hK : 0 < K) (hγ : 0 < γ)
    (hD : 0 < D) (hgap : γ*D < y-x)
    (hm : eLpNorm (fun s => v s - u s - (y-x)) q ν ≤ ENNReal.ofReal (K*D))
    {n : ℕ} (hn : 0 < n) (hb : 4096*K ≤ γ*(n : ℝ)^(1-q.toReal⁻¹)) :
    (Measure.pi (fun _ : Fin n => ν)).real {s | (∑ i, v (s i)) ≤ ∑ i, u (s i)} ≤
      1/2 - min 1 (Real.sqrt n * γ / K) / 64 := by
  let X := fun s => v s - u s - (y-x)
  have h0 : ∫ s, X s ∂ν = 0 := by
    dsimp [X]
    rw [integral_sub (f := fun s => v s - u s) (g := fun _ => y-x) (hvi.sub hui) (integrable_const _),
      integral_sub hvi hui, integral_const, hux, hvy]
    simp
  have hgap' : 0 < y-x := (mul_pos hγ hD).trans hgap
  have hb' : 4096*(K*D) ≤ (y-x)*(n : ℝ)^(1-q.toReal⁻¹) := by
    have hh := mul_le_mul_of_nonneg_right hgap.le (Real.rpow_nonneg (Nat.cast_nonneg n) (1-q.toReal⁻¹))
    nlinarith only [hh, mul_le_mul_of_nonneg_right hb hD.le]
  have ht := BatchedOrderMajority.raw_tail ν X ((hv.sub hu).sub_const _) h0 hq (mul_pos hK hD) hgap' hm hn hb'
  have he : {s : Fin n → Ξ | (∑ i, v (s i)) ≤ ∑ i, u (s i)} =
      {s | (∑ i, X (s i)) ≤ -((n : ℝ)*(y-x))} := by
    ext s
    simp only [Set.mem_ofPred_eq,X,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    constructor <;> intro hh <;> linarith
  rw [he]
  have hratio : Real.sqrt n * γ / K ≤ Real.sqrt n * (y-x) / (K*D) := by
    rw [div_le_div_iff₀ hK (mul_pos hK hD)]
    nlinarith only [mul_le_mul_of_nonneg_left hgap.le (mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hK.le)]
  linarith [min_le_min_left (1 : ℝ) hratio]

lemma vote_wrong {m : ℕ} (v : Fin m → Bool) (b : Bool) (h : majority v ≠ b) :
    (m : ℝ)/2 ≤ ∑ i, (if v i ≠ b then (1 : ℝ) else 0) := by
  classical
  let n := (univ.filter (fun i => v i)).card
  have ht : (∑ i, (if v i = true then (1 : ℝ) else 0)) = n := by
    simp [n, sum_boole]
  have hf : (∑ i, (if v i = false then (1 : ℝ) else 0)) + (n : ℝ) = m := by
    rw [← ht,←sum_add_distrib]
    trans ∑ _i : Fin m, (1 : ℝ)
    · apply sum_congr rfl
      intro i _
      cases v i <;> norm_num
    · simp
  cases b
  · have hn : m ≤ 2*n := by simpa [majority,n] using h
    simp only [Bool.not_eq_false]
    rw [ht]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by exact_mod_cast (by omega : m ≤ n*2))
  · have hn : 2*n < m := by simpa [majority,n] using h
    simp only [Bool.not_eq_true]
    have hn' : 2*(n : ℝ) < m := by exact_mod_cast hn
    linarith

lemma repeated_error {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    {m : ℕ} (hm : 0 < m) (voteFn : Ξ → Bool) (hbit : Measurable voteFn) (b : Bool)
    {a : ℝ} (ha : 0 ≤ a) (hbad : ν.real {s | voteFn s ≠ b} ≤ 1/2-a) :
    (Measure.pi (fun _ : Fin m => ν)).real {s | majority (fun i => voteFn (s i)) ≠ b} ≤
      Real.exp (-2*m*a^2) := by
  classical
  let E := {s | voteFn s ≠ b}
  let Z := E.indicator (fun _ : Ξ => (1 : ℝ))
  have hE : MeasurableSet E := (measurableSet_eq_fun hbit measurable_const).compl
  have hz : Measurable Z := measurable_const.indicator hE
  let P := Measure.pi (fun _ : Fin m => ν)
  have h := BatchedOrderMajority.majority_tail P hm (fun i s => Z (s i))
    (fun i => hz.comp (measurable_pi_apply i)) (iIndepFun_pi (fun _ => hz.aemeasurable))
    (fun i s => by by_cases hh : s i ∈ E <;> simp [Z,hh]) ha (fun i => by
      have hmp : MeasurePreserving (fun s : Fin m → Ξ => s i) P ν := measurePreserving_eval _ i
      exact (hmp.hasLaw.integral_comp hz.aestronglyMeasurable).le.trans (by
        simpa [Z,integral_indicator hE] using hbad))
  refine (measureReal_mono (μ := P) ?_).trans h
  intro s hs
  have had i : Z (s i) = (if voteFn (s i) ≠ b then (1 : ℝ) else 0) := by
    by_cases he : voteFn (s i) = b <;> simp [Z,E,he]
  change (m : ℝ)/2 ≤ ∑ i, Z (s i)
  simp_rw [had]
  exact vote_wrong (fun i => voteFn (s i)) b hs

lemma accurate {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (u v : Ξ → ℝ) (hu : Measurable u) (hv : Measurable v)
    (hui : Integrable u ν) (hvi : Integrable v ν) {x y : ℝ}
    (hux : ∫ s, u s ∂ν = x) (hvy : ∫ s, v s ∂ν = y)
    {q : ENNReal} (hq : 1 < q) {K γ D : ℝ} (hK : 0 < K) (hγ : 0 < γ)
    (hD : 0 ≤ D) (hzero : D = 0 → x = y)
    (huv : eLpNorm (fun s => u s - v s - (x-y)) q ν ≤ ENNReal.ofReal (K*D))
    (hvu : eLpNorm (fun s => v s - u s - (y-x)) q ν ≤ ENNReal.ofReal (K*D))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hb : 4096*K ≤ γ*(n : ℝ)^(1-q.toReal⁻¹)) :
    let P := Measure.pi (fun _ : Fin n => ν)
    (Measure.pi (fun _ : Fin m => P)).real
      {s | ¬valid x y (γ*D) (majority (fun i => bit u v (s i)))} ≤
      Real.exp (-2*m*(min 1 (Real.sqrt n * γ/K)/64)^2) := by
  let P := Measure.pi (fun _ : Fin n => ν)
  let M := Measure.pi (fun _ : Fin m => P)
  let a := min 1 (Real.sqrt n * γ/K)/64
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let A := fun (s : Fin m → Fin n → Ξ) => majority (fun i => bit u v (s i))
  change M.real {s | ¬ valid x y (γ*D) (A s)} ≤ Real.exp (-2*m*a^2)
  by_cases hsmall : |x-y| ≤ γ*D
  · have hval : ∀ b, valid x y (γ*D) b := by
      intro b; cases b <;> simp only [valid,Bool.false_eq_true,↓reduceIte] <;> linarith [(abs_le.mp hsmall).1,(abs_le.mp hsmall).2]
    rw [show {s | ¬valid x y (γ*D) (A s)} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun s hs => hs (hval _)]
    simp [Real.exp_nonneg]
  have hd : 0 < D := lt_of_le_of_ne hD (fun he => by simp [hzero he.symm,he.symm] at hsmall)
  by_cases hxy : x ≤ y
  · have hgap : γ*D < y-x := by simpa [abs_of_nonpos (sub_nonpos.mpr hxy)] using lt_of_not_ge hsmall
    have hh := missed_order ν u v hu hv hui hvi hux hvy hq hK hγ hd hgap hvu hn hb
    have hbad : P.real {s | bit u v s ≠ true} ≤ 1/2-a :=
      (measureReal_mono (fun s hs => le_of_lt (by simpa [bit] using hs))).trans hh
    refine (measureReal_mono (μ := M) (s₁ := {s | ¬ valid x y (γ*D) (A s)}) (s₂ := {s | A s ≠ true}) (fun s hs h => hs (show valid x y (γ*D) (A s) by
      rw [h]; change x ≤ y + γ*D; linarith [mul_nonneg hγ.le hD]))).trans ?_
    exact repeated_error P hm (bit u v) (measurable_bit hu hv _) true ha hbad
  · have hgap : γ*D < x-y := by simpa [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxy))] using lt_of_not_ge hsmall
    have hh := missed_order ν v u hv hu hvi hui hvy hux hq hK hγ hd hgap huv hn hb
    have hbad : P.real {s | bit u v s ≠ false} ≤ 1/2-a :=
      (measureReal_mono (fun s hs => by simpa [bit] using hs)).trans hh
    refine (measureReal_mono (μ := M) (s₁ := {s | ¬ valid x y (γ*D) (A s)}) (s₂ := {s | A s ≠ false}) (fun s hs h => hs (show valid x y (γ*D) (A s) by
      rw [h]; change y ≤ x + γ*D; linarith [mul_nonneg hγ.le hD]))).trans ?_
    exact repeated_error P hm (bit u v) (measurable_bit hu hv _) false ha hbad

lemma noiseless {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (u v : Ξ → ℝ) {x y η : ℝ} (hη : 0 ≤ η) {q : ENNReal} (hq : q ≠ 0)
    (hLp : eLpNorm (fun ξ => u ξ-v ξ-(x-y)) q ν = 0) :
    let P := Measure.pi (fun _ : Fin 1 => ν)
    (Measure.pi (fun _ : Fin 1 => P)).real
      {s | ¬valid x y η (majority (fun i : Fin 1 => bit u v (s i)))} = 0 := by
  let P := Measure.pi (fun _ : Fin 1 => ν)
  let Q := Measure.pi (fun _ : Fin 1 => P)
  have ha := (eLpNorm_eq_zero_iff hq).mp hLp
  have hmp : MeasurePreserving (fun s : Fin 1 → Fin 1 → Ξ => s 0 0) Q ν :=
    (measurePreserving_eval (fun _ : Fin 1 => ν) 0).comp (measurePreserving_eval (fun _ : Fin 1 => P) 0)
  have hvote (s : Fin 1 → Fin 1 → Ξ) :
      majority (fun i : Fin 1 => bit u v (s i)) = decide (u (s 0 0) ≤ v (s 0 0)) := by
    have hc : (fun i : Fin 1 => bit u v (s i)) = fun _ => decide (u (s 0 0) ≤ v (s 0 0)) := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [bit,Finset.univ_unique]
    rw [hc]
    cases decide (u (s 0 0) ≤ v (s 0 0)) <;> norm_num [majority]
  have hne : ∀ᵐ s ∂Q, valid x y η (majority (fun i : Fin 1 => bit u v (s i))) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae ha] with s hs
    change u (s 0 0)-v (s 0 0)-(x-y) = 0 at hs
    rw [hvote]
    by_cases hh : u (s 0 0) ≤ v (s 0 0)
    · simp only [hh,decide_true,valid,↓reduceIte]; linarith
    · simp only [hh,decide_false,valid,Bool.false_eq_true,↓reduceIte]; linarith
  exact congrArg ENNReal.toReal (ae_iff.mp hne)

end LongTails.Proofs.BatchedOrderVote

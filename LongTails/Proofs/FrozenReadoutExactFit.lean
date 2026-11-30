import LongTails.Algorithms.BrightnessFrozenReadout
import LongTails.Proofs.FrozenLogitExecution
import LongTails.Proofs.FrozenRotationHorizon

open OracleTemplate Filter
open scoped Topology RealInnerProductSpace

namespace LongTails.Proofs.FrozenReadoutExactFit

open LongTails.Setups
open BrightnessFrozenReadout
open ManySampleConvolutionalPerceptron (Space axis)
open BrightnessScaledTwoTap (Fitted)
open FrozenLogitExecution (margins gram)
open FrozenLogitDynamics (mass force path)

noncomputable def native (X : Cohort) (s : Space X.d) (i : Fin X.n) : ℝ :=
  X.dc i * (gain s * ⟪axis X.d,s.2⟫) + X.detailScore s i

lemma first_scores (X : Cohort) (s : Space X.d) {R : ℝ} (hg : gain s ≠ 0) (hR : 0 < R)
    (K : ℕ) (b : ℝ) :
    let p := coordinates X s R K b
    margins p p.input.start = native X s := by
  funext i
  change (R*X.dc i)*(gain s*⟪axis X.d,s.2⟫/R) +
    ⟪gain s • BrightnessScaledTwoTap.centered s.2,filtered X s i⟫ = _
  rw [FrozenRotationHorizon.detail X s hg]
  unfold native
  field_simp

noncomputable def kernel (X : Cohort) (s : Space X.d) (i j : Fin X.n) :=
  ⟪filtered X s j,filtered X s i⟫

noncomputable def price (R g : ℝ) := (Real.sqrt R * g)^2 * R^2

noncomputable def oracle (X : Cohort) (s : Space X.d) (R : ℝ) :
    Oracle (Space X.d) (BrightnessScaledTwoTap.Reply X.d) :=
  { answer := fun _ q _ => BrightnessScaledTwoTap.answer (X.joint s R) X.x q.2 }

noncomputable def frozenOutput (X : Cohort) (s : Space X.d) (R η : ℝ) (k : ℕ) : Space X.d :=
  execute (oracle X s R) (LongTails.Algorithms.BrightnessFrozenReadout.algorithm (X.joint s R) η)
    (fun _ => k) ()

lemma frozen_iff (X : Cohort) (s : Space X.d) {R : ℝ} (hg : gain s ≠ 0) (hR : 0 < R)
    (η : ℝ) (k : ℕ) :
    Fitted (X.joint s R) X.x (frozenOutput X s R η k) ↔
      ∃ j ≤ k, ∀ i, 0 < path X.dc (native X s) (kernel X s) (R^2)⁻¹
        (η*price R (gain s)) j i := by
  let q := X.joint s R
  let A := LongTails.Algorithms.BrightnessFrozenReadout.algorithm q η
  have hA : usesRate q η A :=
    ⟨id,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  apply (FrozenLogitExecution.execution_iff X s hg hR 0 0 η A hA (oracle X s R)
    (fun _ _ _ => rfl) () (fun _ => ()) k).trans
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  let p := coordinates X s R 0 0
  change (∀ i, 0 < margins p (BrightnessRotationRawDynamics.iterate p _ j) i) ↔ _
  rw [FrozenLogitExecution.path_scores p hR, first_scores X s hg hR 0 0]
  simp only [mul_assoc,price]
  rfl

noncomputable def turns (β B : ℝ) : ℕ := if β < 0 then 0 else ⌊β/B⌋₊+1

lemma turns_bounds {β B : ℝ} (hB : 0 < B) (hβ : ∀ k : ℕ, β ≠ k*B) :
    (∀ j < turns β B, 0 < β-j*B) ∧ β-turns β B * B < 0 := by
  unfold turns
  split_ifs with hn
  · simp [hn]
  have h := Nat.floor_le (div_nonneg (le_of_not_gt hn) hB.le)
  constructor
  · intro j hj
    have hl := (le_div_iff₀ hB).mp ((Nat.cast_le.mpr (Nat.le_of_lt_succ hj)).trans h)
    exact sub_pos.mpr (lt_of_le_of_ne hl (hβ j).symm)
  · have hh := (div_lt_iff₀ hB).mp (Nat.lt_floor_add_one (β/B))
    push_cast
    linarith

def Exact (X : Cohort) (s : Space X.d) (R : ℝ) (K : ℕ) : Prop :=
  (∃ η > 0, Fitted (X.joint s R) X.x (frozenOutput X s R η K)) ∧
    ∀ k < K, ∀ η > 0, ¬ Fitted (X.joint s R) X.x (frozenOutput X s R η k)

lemma exact_oriented (X : Cohort) (s : Space X.d) (hg : gain s ≠ 0) (d : Fin X.n → ℝ)
    (hor : d = X.dc ∨ d = -X.dc) (hi : ∃ i, native X s i ≤ 0)
    (hrepair : ∃ y < 0, ∀ i, 0 < native X s i + d i*y)
    (hB : 0 < mass (-d)) (hβ : ∀ k : ℕ, force d (native X s) ≠ k*mass (-d)) :
    ∀ᶠ R : ℝ in atTop, Exact X s R (turns (force d (native X s)) (mass (-d)) + 1) := by
  obtain ⟨y,hy,hfit⟩ := hrepair
  obtain ⟨hp,ht⟩ := turns_bounds hB hβ
  obtain ⟨h,hh,H⟩ := FrozenLogitDynamics.exact_left d (native X s) (kernel X s) _ hp ht hi hy hfit
  have hlim : Tendsto (fun R : ℝ => (R^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  filter_upwards [hlim.eventually H,eventually_gt_atTop (0:ℝ)] with R he hR
  obtain ⟨hfit,hbad⟩ := he (inv_nonneg.mpr (sq_nonneg R))
  have hp' : 0 < price R (gain s) :=
    mul_pos (sq_pos_of_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hR).ne' hg)) (sq_pos_of_pos hR)
  have eqn (t : ℝ) (k : ℕ) :
      path X.dc (native X s) (kernel X s) (R^2)⁻¹ t k =
      path d (native X s) (kernel X s) (R^2)⁻¹ t k := by
    rcases hor with rfl | rfl
    · rfl
    · exact (FrozenLogitDynamics.path_reflect ..).symm
  constructor
  · refine ⟨h/price R (gain s),div_pos hh hp', (frozen_iff X s hg hR _ _).mpr
      ⟨_,le_rfl,?_⟩⟩
    rw [div_mul_cancel₀ _ hp'.ne',eqn]
    exact hfit
  · intro j hj η hη hf
    obtain ⟨l,hl,hs⟩ := (frozen_iff X s hg hR η j).mp hf
    rw [eqn] at hs
    exact hbad l (hl.trans (Nat.le_of_lt_succ hj)) _ (mul_pos hη hp') hs

end LongTails.Proofs.FrozenReadoutExactFit

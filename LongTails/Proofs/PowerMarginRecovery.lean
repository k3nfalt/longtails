import LongTails.Proofs.PowerMarginLedger
import LongTails.Proofs.PowerMarginBenchmark

namespace LongTails.Proofs.PowerMarginRecovery

open MeasureTheory OracleTemplate Finset Real
open scoped RealInnerProductSpace unitInterval
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open PowerMarginCentered PowerMarginRectangle PowerMarginReward PowerMarginPayout
open PowerMarginMasked PowerMarginExecution DuelingTestingExecution PowerMarginBenchmark

variable {k d : ℕ} [NeZero k] {p : Params} {a : ℝ}

noncomputable def prize (hd : 0 < d) (x : Frame k d) :=
  (d:ℝ)/16*(k*(k*level x (witness hd x).val) - ‖agg x.1‖ - k/8)

lemma lower (hd : 0 < d) (hk : 64 ≤ (k:ℝ)) (hc : 1024*(k:ℝ) ≤ d)
    {ε : ℝ} (ha : 0 < a) (he : 8*k*ε ≤ a) :
    Fintype.card (Frame k d)*(d*(k:ℝ)/128) ≤
      ∑ x : Frame k d, (prize hd x - d*(k:ℝ)^2/(16*a)*ε) := by
  have h₁ := average_height hd hc
  have h₂ := average_size hd hk
  have h₃ : d*(k:ℝ)^2/(16*a)*ε ≤ d*(k:ℝ)/128 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ d*k)]
  have hN := Nat.cast_nonneg (α:=ℝ) (Fintype.card (Frame k d))
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  simp only [prize,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_sum] at h₁
  linarith only [mul_le_mul_of_nonneg_left h₃ hN,
    mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ d*k),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) d)]

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma failure (H : Range p a) (hβ : p.β ≤ 1) (ha : 0 < a)
    (hk : 64 ≤ (k:ℝ)) (hc : 1024*(k:ℝ) ≤ p.d) (he : 8*k*p.ε ≤ a)
    {η δ : ℝ} (hη : 0 < η) (hl : 256*(8+log k) ≤ p.d*η^2)
    (hδ : δ = p.κ*(4*a*η)^p.β)
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d)) {N : ℕ}
    (hn : 20*N*δ^2 ≤ p.d*(k:ℝ)/512) :
    ∃ (f : Point p.d → ℝ) (O : Oracle (Ball p.d × Ball p.d) Bool),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun s : A.Seed × ((i : ℕ) → O.Seed i) => execute O A (fun _ => N) s.1 s.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  classical
  let P := (A.law : Measure A.Seed).prod (uniforms : Measure (ℕ → I))
  let out (x : Frame k p.d) (s : A.Seed × (ℕ → I)) :=
    execute (oracle (chance H.transfer (goal a x))) A (fun _ => N) s.1 s.2
  have hd := NeZero.pos p.d
  by_contra! hall
  have all (x : Frame k p.d) : spec.successful p (goal a x) (out x) ⟨P,inferInstance⟩ :=
    hall _ _ (admissible H.transfer (admissible_convex ha.le x)
      (lip hd ha.le (by linarith [H.lipschitz]) x))
  let F := fun (x : Frame k p.d) s => income x (out x s)
  let g := p.d*(k:ℝ)^2/(16*a)
  have hm (x : Frame k p.d) : Measurable (F x) := by
    unfold F income
    apply Finset.measurable_fun_sum _
    intro i _
    unfold score
    have ho := (all x).1
    have hci : Continuous (fun z : Ball p.d => ⟪target x+vec x.1 i,z.val⟫) :=
      continuous_const.inner continuous_subtype_val
    exact measurable_const.mul ((hci.measurable.comp ho).sub measurable_const)
  have hi (x : Frame k p.d) : Integrable (F x) P :=
    Integrable.of_bound (hm x).aestronglyMeasurable ((p.d:ℝ)*k)
      (Filter.Eventually.of_forall fun s => PowerMarginReward.small hd x (out x s))
  have ht (x : Frame k p.d) : prize hd x - g*p.ε ≤ ∫ s, F x s ∂P := by
    obtain ⟨u,hu,hiu,hpr⟩ := (all x).2
    let gap := fun s => goal a x (out x s).val - goal a x u.val
    change Integrable gap P at hiu
    change (∫ s, gap s ∂P) ≤ p.ε at hpr
    have h (s) : prize hd x - g*gap s ≤ F x s := by
      have hu' : goal a x u.val ≤ goal a x (witness hd x).val := hu (witness hd x).property
      apply le_trans _ (full x (out x s))
      unfold gap g prize goal
      unfold goal at hu'
      field_simp
      have hv : level x (witness hd x).val ≤ level x u.val := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left hv
        (by positivity : (0:ℝ) ≤ (k:ℝ)^2)]
    have h' := integral_mono ((integrable_const _).sub (hiu.const_mul g)) (hi x) h
    change (∫ s, prize hd x - g*gap s ∂P) ≤ _ at h'
    rw [integral_sub (integrable_const _) (hiu.const_mul g),integral_const_mul,
      integral_const,probReal_univ,one_smul] at h'
    exact le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hpr (by unfold g; positivity))) h'
  let T := fun s => ∑ x, F x s
  have hit : Integrable T P := integrable_finsetSum _ fun x _ => hi x
  have hlow := (lower hd hk hc ha he).trans (sum_le_sum fun x _ => ht x)
  rw [← integral_finsetSum _ (fun x _ => hi x)] at hlow
  let U := Fintype.card (Frame k p.d)*(3*(p.d:ℝ)*k/512)
  have hu (s : A.Seed) : (∫ ξ : ℕ → I, T (s,ξ) ∂(uniforms : Measure _)) ≤ U := by
    have his (x : Frame k p.d) :
        Integrable (fun ξ => F x (s,ξ)) (uniforms : Measure (ℕ → I)) :=
      Integrable.of_bound ((hm x).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((p.d:ℝ)*k) (Filter.Eventually.of_forall fun ξ => PowerMarginReward.small hd x (out x (s,ξ)))
    unfold T
    rw [integral_finsetSum _ (fun x _ => his x)]
    apply le_trans _ (PowerMarginLedger.upper H A δ ha hβ hη hl hδ N (A.initial s) hn)
    exact sum_le_sum fun x _ => (payment A (chance H.transfer (goal a x)) (income x)
      (PowerMarginReward.small hd x) N s).le
  have hh := integral_mono hit.integral_prod_left (integrable_const U) hu
  rw [← integral_prod _ hit,integral_const,probReal_univ,one_smul] at hh
  have hk' := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos k)
  exact (not_lt.mpr (hlow.trans hh)) (mul_lt_mul_of_pos_left
    (by have : 0 < (p.d:ℝ)*k := by positivity
        linarith) (Nat.cast_pos.mpr Fintype.card_pos))

end LongTails.Proofs.PowerMarginRecovery

import LongTails.Proofs.CorruptedSharpTranscript
import Mathlib.Analysis.Convex.Jensen

open OracleTemplate OracleTemplate.ComponentEnvelope
open LongTails.Setups.CorruptedSharpConvex LongTails.Algorithms.CorruptedSharpRestart
open LongTails.Proofs.CorruptedSharpTranscript
open scoped RealInnerProductSpace

namespace LongTails.Proofs.CorruptedSharpTraining

variable {d : ℕ} {f : Space d → ℝ} {G r : ℝ} {c : Space d}

lemma support_norm_le (hG : 0 ≤ G) (hl : ∀ x y, |f x - f y| ≤ G * ‖x - y‖)
    {x v} (hs : Supports f x v) : ‖v‖ ≤ G := by
  by_cases h : 0 < ‖v‖
  · have h₁ := hs (x+v)
    have h₂ := (abs_le.mp (hl (x+v) x)).2
    simp only [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h₁ h₂
    exact le_of_mul_le_mul_right (by nlinarith : ‖v‖ * ‖v‖ ≤ G * ‖v‖) h
  · linarith

lemma project_mem (hr : 0 ≤ r) (x : Space d) : ‖project c r x - c‖ ≤ r := by
  simpa [project] using norm_clip_le hr (x-c)

lemma project_dist (hr : 0 ≤ r) {u : Space d} (hu : ‖u-c‖ ≤ r) (x : Space d) :
    ‖project c r x - u‖ ≤ ‖x-u‖ := by
  have hh := norm_clip_sub_le hr hu (x-c)
  unfold project
  convert hh using 2 <;> abel

lemma regret_step (hr : 0 ≤ r) (hG : 0 ≤ G) (hl : ∀ x y, |f x - f y| ≤ G * ‖x - y‖)
    {x u : Space d} (hx : ‖x-c‖ ≤ r) (hu : ‖u-c‖ ≤ r) (v : Space d) {η : ℝ} (hη : 0 ≤ η) :
    2*η*(f x-f u) + ‖project c r (x - η • clip G v) - u‖^2 ≤
      ‖x-u‖^2 + η^2*G^2 + 2*η*(4*G*r)*(charge f x v : ℝ) := by
  classical
  have hdist : ‖x-u‖ ≤ 2*r := by
    have h := norm_sub_le_norm_sub_add_norm_sub x c u
    rw [norm_sub_rev c u] at h
    linarith
  have hnorm := norm_clip_le hG v
  have hlocal : f x - f u ≤ ⟪clip G v, x-u⟫ + (4*G*r)*(charge f x v : ℝ) := by
    by_cases hs : Supports f x v
    · have hh := hs u
      rw [← neg_sub x u, inner_neg_right] at hh
      simp [charge, hs, clip_eq_self (support_norm_le hG hl hs)]
      linarith
    · have h₁ := (abs_le.mp (hl x u)).2
      have h₂ := (abs_le.mp (abs_real_inner_le_norm (clip G v) (x-u))).1
      have h₃ := mul_le_mul hnorm hdist (norm_nonneg _) hG
      have h₄ := mul_le_mul_of_nonneg_left hdist hG
      simp [charge, hs]
      linarith
  have hproj := pow_le_pow_left₀ (norm_nonneg _) (project_dist hr hu (x-η • clip G v)) 2
  rw [show x-η • clip G v-u = (x-u)-η • clip G v by abel,
    norm_sub_sq_real (x-u) (η • clip G v), real_inner_smul_right, real_inner_comm (clip G v) (x-u), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hη] at hproj
  nlinarith [mul_le_mul_of_nonneg_left hlocal (show 0 ≤ 2*η by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg η)]

lemma train_samples (hr : 0 ≤ r) (hG : 0 ≤ G) (hl : ∀ x y, |f x - f y| ≤ G * ‖x - y‖)
    (m n : ℕ) (x total : Space d) (hx : ‖x-c‖ ≤ r) {calls e y}
    (hp : Path f (train G r m c n x total) calls e y) :
    calls = n ∧ ∃ a : Fin n → Space d, (∀ i, ‖a i-c‖ ≤ r) ∧
      y = (m : ℝ)⁻¹ ^ 2 • (total + ∑ i, a i) ∧
      ∀ u, ‖u-c‖ ≤ r →
        let η := r / (G*m)
        2*η*(∑ i, (f (a i)-f u)) ≤ ‖x-u‖^2 + (n : ℝ)*η^2*G^2 + 2*η*(4*G*r)*e := by
  induction n generalizing calls e y x total with
  | zero =>
    cases hp
    refine ⟨rfl, Fin.elim0, (fun i => i.elim0), by simp, ?_⟩
    intro u hu
    simp
  | succ n ih =>
    cases hp with
    | ask v tail =>
      let η := r / (G*m)
      let w := project c r (x - η • clip G v)
      obtain ⟨ht, a, ha, hy, hb⟩ := ih w (total+x) (project_mem hr _) tail
      refine ⟨by omega, Fin.cons x a, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hx (fun j => ?_) i
        simpa using ha j
      · rw [hy, Fin.sum_univ_succ]
        simp [add_assoc]
      · intro u hu
        have hstep := regret_step hr hG hl hx hu v (η := η) (by dsimp [η]; positivity)
        have hsum := hb u hu
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_succ, Nat.cast_add]
        change 2*η*((f x-f u) + _) ≤ ‖x-u‖^2 + ((n : ℝ)+1)*η^2*G^2 + _
        change 2*η*_ ≤ ‖w-u‖^2 + (n : ℝ)*η^2*G^2 + _ at hsum
        change 2*η*(f x-f u) + ‖w-u‖^2 ≤ _ at hstep
        dsimp only [η, w] at *
        linarith only [hsum, hstep]

lemma trial_bound (hr : 0 < r) (hG : 0 < G) (hl : ∀ x y, |f x-f y| ≤ G*‖x-y‖)
    (hc : ConvexOn ℝ Set.univ f) {m : ℕ} (hm : 0 < m) {calls e y}
    (hp : Path f (trial G r m c) calls e y) :
    calls = m^2 ∧ ‖y-c‖ ≤ r ∧ ∀ u, ‖u-c‖ ≤ r →
      f y - f u ≤ G*r/m + 4*G*r*e/(m : ℝ)^2 := by
  obtain ⟨hn, a, ha, hy, hb⟩ := train_samples hr.le hG.le hl m (m^2) c 0 (by simpa using hr.le) hp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let w : Fin (m^2) → ℝ := fun _ => (m : ℝ)⁻¹^2
  have hw (i : Fin (m^2)) (_ : i ∈ Finset.univ) : 0 ≤ w i := by dsimp [w]; positivity
  have hw1 : ∑ i, w i = 1 := by simp [w, hm.ne']
  have heq : y = ∑ i, w i • a i := by simpa [w, ← Finset.smul_sum] using hy
  have hball := (convex_closedBall c r).sum_mem hw hw1 (fun i _ => (Metric.mem_closedBall.mpr (dist_eq_norm (a i) c ▸ ha i)))
  have hj := hc.map_sum_le hw hw1 (fun i _ => Set.mem_univ (a i))
  rw [← heq] at hball hj
  refine ⟨hn, by simpa [Metric.mem_closedBall, dist_eq_norm] using hball, ?_⟩
  intro u hu
  have hh := hb u hu
  simp only [Nat.cast_pow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hh
  simp only [w, smul_eq_mul, ← Finset.mul_sum] at hj
  have hdist := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [norm_sub_rev u c] at hdist
  have he : (m : ℝ)^2*f y ≤ ∑ i, f (a i) := by
    rw [inv_pow] at hj
    exact (le_inv_mul_iff₀ (by positivity)).mp hj

  field_simp at hh ⊢
  apply le_of_mul_le_mul_left (a := 2*r) _ (by positivity)
  nlinarith only [hh, mul_le_mul_of_nonneg_left hdist (show 0 ≤ G*m by positivity),
    mul_le_mul_of_nonneg_left he (show 0 ≤ 2*r by positivity)]

end LongTails.Proofs.CorruptedSharpTraining

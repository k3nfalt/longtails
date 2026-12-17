import LongTails.Proofs.RelativeRootBudget
import LongTails.Proofs.RelativeRootHiding
import LongTails.Setups.RelativeQuasiStrongRoot

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeRootLowerBound

open LongTails.Setups.RelativeQuasiStrongRoot
open RelativeRootEmbedding RelativeRootField RelativeRootOracle

noncomputable section

variable {k : ℕ}

def normalize (p : Params) (t : ℝ) (x : E p.d) := t • (x - p.x0)

def target (p : Params) (π : Fin (k+2) ↪ Fin p.d) := p.x0 + p.R • axis π

def instancePair (p : Params) (M δ t s : ℝ) (π : Fin (k+2) ↪ Fin p.d) :=
  (fun x => s • field M δ π (normalize p t x), target p π)

def oracle (p : Params) (M δ t s : ℝ) (π : Fin (k+2) ↪ Fin p.d) :
    Oracle (E p.d) (E p.d) where
  answer _ q _ := s • reply M δ π (normalize p t q.2)

lemma centered (p : Params) (M t : ℝ) (ht : t * p.R = M) (π : Fin (k+2) ↪ Fin p.d)
    (x : E p.d) : normalize p t x - M • axis π = t • (x - target p π) := by
  unfold normalize target
  rw [← ht, mul_smul, ← smul_sub]
  congr 1
  abel

lemma admissible (p : Params) (M δ t s : ℝ) (π : Fin (k+2) ↪ Fin p.d)
    (hm : 4096 ≤ M) (hα : 4096 / M = p.α) (hR : 0 < p.R) (ht : 0 < t)
    (hs : 0 < s) (htR : t * p.R = M) (hst : s*t = M^2 * p.μ)
    (hL : 128 * M^2 * p.μ ≤ p.L) :
    spec.admissible p (instancePair p M δ t s π) (oracle p M δ t s π) := by
  refine ⟨?_, ?_, ?_, ?_, fun x => s • reply M δ π (normalize p t x), ?_,
    fun _ _ _ => rfl⟩
  · have he := centered p M t htR π (target p π)
    rw [sub_self, smul_zero, sub_eq_zero] at he
    change s • field M δ π (normalize p t (target p π)) = 0
    rw [he, root, smul_zero]
  · change ‖p.x0 - target p π‖ ≤ p.R
    rw [norm_sub_rev, target, add_sub_cancel_left, norm_smul, axis_norm, Real.norm_eq_abs,
      abs_of_pos hR, mul_one]
  · intro x y
    change ‖s • field M δ π (normalize p t x) - s • field M δ π (normalize p t y)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left (field_lip hm δ π _ _) hs.le).trans ?_
    rw [normalize, normalize, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    have he : 128 * (s*t) ≤ p.L := by rw [hst]; linarith
    linarith [mul_le_mul_of_nonneg_right he (norm_nonneg (x-y))]
  · intro x
    change p.μ * ‖x - target p π‖ ^ 2 ≤
      ⟪s • field M δ π (normalize p t x), x - target p π⟫
    have he := field_qsm hm δ π (normalize p t x)
    rw [centered p M t htR, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      real_inner_smul_right] at he
    rw [real_inner_smul_left]
    apply le_of_mul_le_mul_left _ ht
    have hp : 0 < M := by linarith
    have ha : t * (p.μ * ‖x - target p π‖ ^ 2) =
        s * (1 / M ^ 2 * (t * ‖x - target p π‖) ^ 2) := by
      field_simp
      linear_combination -‖x - target p π‖ ^ 2 * hst
    rw [ha, mul_left_comm t s]
    exact mul_le_mul_of_nonneg_left he hs.le
  · intro x
    change ‖s • reply M δ π (normalize p t x) - s • field M δ π (normalize p t x)‖ ≤
      p.α * ‖s • field M δ π (normalize p t x)‖
    rw [← smul_sub, norm_smul, norm_smul, mul_left_comm p.α, ← hα]
    exact mul_le_mul_of_nonneg_left (reply_error hm δ π _) (norm_nonneg _)

lemma failure (p : Params) (hp : spec.valid p) (k : ℕ)
    (hk : let M := 4096 / p.α
          k ≤ ⌊min (Real.sqrt (p.d / (8192 * M ^ 2)))
            (((p.d : ℝ) / 524288) ^ (1 / 3 : ℝ))⌋₊ - 2)
    (A : Algorithm (E p.d) (E p.d) (E p.d)) :
    ∃ (I : (E p.d → E p.d) × E p.d) (O : Oracle (E p.d) (E p.d)),
      spec.admissible p I O ∧
        ¬ spec.successful p I
          (fun w : A.Seed × ((j : ℕ) → O.Seed j) => execute O A (fun _ => k) w.1 w.2)
          ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  obtain ⟨hμ, ha, ha1, hε, hgap, hL, hd⟩ := hp
  let M := 4096 / p.α
  have hm : 4096 ≤ M := by unfold M; rw [le_div_iff₀ ha]; linarith
  have hα : 4096 / M = p.α := by unfold M; field_simp
  obtain ⟨δ, D, hδ, hu, hsig, hD, hDs, hsize⟩ := RelativeRootBudget.bounds M hm p.d k hd hk
  have hR : 0 < p.R := by linarith
  have hM : 0 < M := by linarith
  let t := M / p.R
  let s := M^2 * p.μ / t
  have ht : 0 < t := by unfold t; positivity
  have hs : 0 < s := by unfold s; positivity
  have htR : t * p.R = M := div_mul_cancel₀ _ hR.ne'
  have hst : s * t = M^2 * p.μ := div_mul_cancel₀ _ ht.ne'
  have hg : 4 * (t * p.ε) ≤ M := by linarith [mul_le_mul_of_nonneg_left hgap ht.le]
  let P : ProbabilityMeasure (A.Seed × (ℕ → Unit)) :=
    ⟨(A.law : Measure A.Seed).prod (Measure.dirac (fun _ : ℕ => ())), inferInstance⟩
  obtain ⟨π, hbad⟩ := RelativeRootHiding.exists_failure (d := p.d) (k := k)
    M δ D (t * p.ε) hm hδ hu hsig hD hDs hsize (by positivity) hg
    (fun a => normalize p t (A.query a).2) (fun a => normalize p t (A.output a))
    (fun a v => A.update a (s • v)) (fun w : A.Seed × (ℕ → Unit) => A.initial w.1) P
  let O := oracle p M δ t s π
  refine ⟨instancePair p M δ t s π, O, admissible p M δ t s π hm hα hR ht hs htR hst hL, ?_⟩
  let dist := fun w : A.Seed × (ℕ → Unit) =>
    ‖execute O A (fun _ => k) w.1 w.2 - target p π‖
  have he : (fun w : A.Seed × (ℕ → Unit) => ‖RelativeRootHiding.lossAt M π
      (normalize p t (A.output ((fun a => A.update a
        (s • reply M δ π (normalize p t (A.query a).2)))^[k] (A.initial w.1))))‖) =
      fun w => t * dist w := by
    funext w
    unfold dist RelativeRootHiding.lossAt
    rw [centered p M t htR, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    erw [
      OracleTemplate.execute_eq_of_answer_eq O (fun x => s • reply M δ π (normalize p t x))
        (fun _ _ _ => rfl),
      OracleTemplate.execute_iterate (fun x => s • reply M δ π (normalize p t x)) A k w.1]
  rintro ⟨hi, hi'⟩
  change Integrable dist (P : Measure _) at hi
  change (∫ w, dist w ∂(P : Measure _)) ≤ p.ε at hi'
  apply hbad
  dsimp only
  rw [he]
  refine ⟨hi.const_mul t, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hi' ht.le

end

end LongTails.Proofs.RelativeRootLowerBound

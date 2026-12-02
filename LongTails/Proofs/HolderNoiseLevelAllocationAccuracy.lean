import LongTails.Proofs.HolderNoiseLevelAllocation
import LongTails.Proofs.HolderNoiseLevelAllocationMoments
import Mathlib.Probability.ProbabilityMassFunction.Integrals

open MeasureTheory ProbabilityTheory

namespace OracleTemplate.LevelAllocation

open DyadicHolder

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]
  {p : Measure Ω} [IsProbabilityMeasure p] {F : E → ℝ} {g : E → Ω → E} {L M ν σ Δ ε : ℝ}

local notation "P" => Measure.infinitePi fun _ : ℕ => p

lemma accuracy (H : CenteredDyadic.Hyp p F g L M ν σ) (hε : 0 < ε) (x0 : E)
    (hgap : ∀ x, F x0 - F x ≤ Δ) :
    let cfg := config L M ν σ Δ ε
    ∫⁻ ω, ENNReal.ofReal ‖gradient F (X cfg g x0 0 ω.2 ω.1.val)‖
      ∂((PMF.uniformOfFintype (Fin (cfg.K + 1))).toMeasure.prod P) ≤ ENNReal.ofReal ε := by
  intro cfg
  let η := ε/(4*L)
  let n := cfg.K+1
  have hη : 0 < η := by dsimp [η]; have := H.L_pos; positivity
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have hT : 16*(L*Δ/ε^2) ≤ (n : ℝ) := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) ⌈16*(L*Δ/ε^2)⌉₊
    have he : n = 2^depth L Δ ε := config_steps ..
    rw [he]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  let G := fun k (ξ : ℕ → Ω) => ‖gradient F (X cfg g x0 0 ξ k)‖
  let R := fun k (ξ : ℕ → Ω) => ‖err cfg g F x0 ξ k‖
  have hiG (k) : Integrable (G k) P := H.integrable_grad cfg x0 hη.le k
  have hR (k) : Integrable (R k) P ∧ ∫ ξ, R k ξ ∂P ≤ ε/4 := by
    obtain ⟨hi, he⟩ := error_moment H cfg x0 hη.le (size_pos ..) (fun _ => size_pos ..) k
    have hm := (H.measurable_err cfg x0 k).aestronglyMeasurable (μ := P)
    refine ⟨((TwoSidedPL.memLp_two_iff_sq hm).mpr hi |>.integrable one_le_two).norm, ?_⟩
    apply (NormalizedStorm.integral_norm_le_sqrt hm hi).trans
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, he.trans ?_⟩
    have hsub (u) : Finset.Ico u cfg.J ⊆ Finset.range cfg.J :=
      fun _ hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    apply le_trans (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (hsub _) (fun j _ _ =>
      div_nonneg (variance_nonneg hη.le H.M_nn ν σ j) (Nat.cast_nonneg _))) _)
    exact (allocated_error cfg.J hη.le H.M_nn (ν := ν) (σ := σ)
      (by positivity : 0 < ε^2/16)).trans_eq (by ring)
  let C := L/2*η^2
  let B := fun k (ξ : ℕ → Ω) => 2*η*R k ξ + C
  have hiB (k) : Integrable (B k) P := ((hR k).1.const_mul _).add (integrable_const _)
  have hB (k) : ∫ ξ, B k ξ ∂P ≤ 2*η*(ε/4) + C := by
    dsimp only [B]
    rw [integral_add ((hR k).1.const_mul _) (integrable_const _), integral_const_mul, integral_const]
    simpa using add_le_add_right (mul_le_mul_of_nonneg_left (hR k).2 (by positivity : 0 ≤ 2*η)) C
  have hmono := integral_mono
    ((integrable_finsetSum (Finset.range n) (f := G) (fun k _ => hiG k)).const_mul η)
    ((integrable_const Δ).add (integrable_finsetSum (Finset.range n) (f := B) (fun k _ => hiB k)))
    (fun ξ => H.path_sum cfg x0 hη.le hgap ξ n)
  change (∫ ξ, η * ∑ k ∈ Finset.range n, G k ξ ∂P) ≤
    ∫ ξ, Δ + ∑ k ∈ Finset.range n, B k ξ ∂P at hmono
  rw [integral_const_mul, integral_finsetSum _ (fun k _ => hiG k),
    integral_add (integrable_const _) (integrable_finsetSum _ (fun k _ => hiB k)),
    integral_const, integral_finsetSum _ (fun k _ => hiB k)] at hmono
  have hs := Finset.sum_le_sum (s := Finset.range n) (fun k _ => hB k)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  simp only [probReal_univ, one_smul] at hmono
  have hbudget : Δ ≤ (n : ℝ) * η * (ε/4) := by
    have hL := H.L_pos
    have ht := (div_le_iff₀ (by positivity : 0 < ε^2)).mp (show (16*(L*Δ))/ε^2 ≤ (n : ℝ) by simpa only [mul_div_assoc] using hT)
    dsimp [η]
    field_simp
    nlinarith
  have hC : C = η*(ε/8) := by dsimp [C,η]; field_simp [H.L_pos.ne']; ring
  have hsum : ∑ k ∈ Finset.range n, ∫ ξ, G k ξ ∂P ≤ (n:ℝ)*ε := by
    apply le_of_mul_le_mul_left (a := η) _ hη
    rw [hC] at hs
    nlinarith only [hs,hmono,hbudget,mul_nonneg (mul_nonneg hn.le hη.le) hε.le]
  let Y := fun (z : Fin n × (ℕ → Ω)) => G z.1.val z.2
  have hm : Measurable Y := measurable_from_prod_countable_right fun i =>
    (H.grad_continuous.measurable.comp (measurable_X H.meas x0 0 i.val)).norm
  have hiY : Integrable Y ((PMF.uniformOfFintype (Fin n)).toMeasure.prod P) :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun i => hiG i.val, Integrable.of_finite⟩
  change ∫⁻ ω, ENNReal.ofReal (Y ω) ∂_ ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hiY (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_prod Y hiY, PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, Y]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∫ ξ, G k ξ ∂P), ← div_eq_inv_mul]
  exact (div_le_iff₀ hn).mpr (hsum.trans_eq (mul_comm ..))

end OracleTemplate.LevelAllocation

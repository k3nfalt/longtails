import LongTails.Proofs.EmpiricalLogisticEnvelope

open Filter Set Topology
open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Setups.EmpiricalLogisticExcessGD (optimum)

open LongTails.Setups.EmpiricalLogisticExcessGDLower (Rows dataset logistic risk Certificate Compatible envelope)

namespace LongTails.Proofs.EmpiricalLogisticExcess

lemma radius_eq_norm {p : Params} (z : Rows p) : radius (dataset z) = ‖z‖ := by
  apply le_antisymm (ciSup_le (fun i => norm_le_pi_norm z i))
  apply (pi_norm_le_iff_of_nonempty z).mpr
  intro i
  exact le_ciSup (Finite.bddAbove_range (fun i => ‖z i‖)) i

lemma nearby_scores {p : Params} (z : Rows p) (hR : 0 < ‖z‖)
    {s a : Fin p.n → ℝ} (ha : Certificate z a) (hs : ∑ i, a i * s i = 0)
    {U : Set (Rows p)} (hU : U ∈ 𝓝 z) :
    ∃ y ∈ U, radius (dataset y) = radius (dataset z) ∧ margin (dataset y) = 0 ∧
      ∃ w : Point p, ∀ i, ⟪w, y i⟫ = s i := by
  obtain ⟨u, hu, hx⟩ := certificate_normal ha
  let v : Rows p := fun i => s i • u
  let r (t : ℝ) := z + t • v
  let k (t : ℝ) := ‖z‖ / ‖r t‖
  let y (t : ℝ) := k t • r t
  have hr : Continuous r := by dsimp [r]; fun_prop
  have hr₀ : r 0 = z := by simp [r]
  have hk : ContinuousAt k 0 := continuousAt_const.div hr.norm.continuousAt (by simpa [hr₀] using hR.ne')
  have hy : ContinuousAt y 0 := hk.smul hr.continuousAt
  have hy₀ : y 0 = z := by simp [y, k, hr₀, hR.ne']
  have hrpos : ∀ᶠ t in 𝓝 0, 0 < ‖r t‖ :=
    hr.norm.continuousAt (Ioi_mem_nhds (by simpa [hr₀] using hR))
  have hn : ∀ᶠ t in 𝓝 0, y t ∈ U := hy.tendsto (hy₀.symm ▸ hU)
  obtain ⟨t, ⟨hUt, htR⟩, ht⟩ := (((hn.and hrpos).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have ht' : 0 < t := ht
  have hk' : 0 < k t := div_pos hR htR
  refine ⟨y t, hUt, ?_, ?_, ((k t * t)⁻¹ • u), ?_⟩
  · rw [radius_eq_norm, radius_eq_norm]
    change ‖k t • r t‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk']
    exact div_mul_cancel₀ _ htR.ne'
  · apply certificate_margin (a := a)
    refine ⟨ha.1, ha.2.1, ?_⟩
    change (∑ i, a i • (k t • (z i + t • (s i • u)))) = 0
    simp only [smul_comm (a _) (k t), ← Finset.smul_sum, smul_add, Finset.sum_add_distrib,
      ha.2.2]
    rw [show (∑ i, a i • t • s i • u) = t • ((∑ i, a i * s i) • u) by
      simp only [Finset.sum_smul, ← Finset.smul_sum, smul_comm (a _) t, mul_smul]]
    simp [hs]
  · intro i
    change ⟪(k t * t)⁻¹ • u, k t • (z i + t • s i • u)⟫ = s i
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_right, hx,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    field_simp
    ring

lemma envelope_approached {p : Params} (z : Rows p) (hR : 0 < ‖z‖)
    (hz : margin (dataset z) = 0) {b : ℝ} (hb : envelope z < b)
    {U : Set (Rows p)} (hU : U ∈ 𝓝 z) :
    ∃ y ∈ U, radius (dataset y) = radius (dataset z) ∧ margin (dataset y) = 0 ∧
      optimum (dataset y) < b := by
  obtain ⟨a₀, ha₀⟩ := exists_certificate z hz
  have hne : (risk (p := p) '' {s | Compatible z s}).Nonempty :=
    ⟨_, (fun _ => 0), ⟨a₀, ha₀, by simp⟩, rfl⟩
  obtain ⟨_, ⟨s, ⟨a, ha, hs⟩, rfl⟩, hsb⟩ := exists_lt_of_csInf_lt hne hb
  let m := ∑ i, a i * s i
  have hb' : ∑ i, a i * (s i - m) = 0 := by
    simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha.2.1, m]
  obtain ⟨y, hU', hRy, hmy, w, hw⟩ := nearby_scores z hR ha hb' hU
  refine ⟨y, hU', hRy, hmy, (optimum_le _ w).trans_lt (lt_of_le_of_lt ?_ hsb)⟩
  rw [loss_eq_risk]
  apply div_le_div_of_nonneg_right _ (npos p).le
  apply Finset.sum_le_sum
  intro i _
  dsimp only
  rw [signed_dataset, hw]
  exact logistic_antitone (by dsimp [m]; linarith)

end LongTails.Proofs.EmpiricalLogisticExcess

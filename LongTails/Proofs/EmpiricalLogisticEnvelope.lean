import LongTails.Proofs.EmpiricalLogisticGeometry
import Mathlib.Topology.Maps.Proper.Basic

open Filter Set Topology
open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Setups.EmpiricalLogisticExcessGD (optimum excess)

open LongTails.Setups.EmpiricalLogisticExcessGDLower (Rows dataset logistic risk Certificate Compatible envelope)

namespace LongTails.Proofs.EmpiricalLogisticExcess

lemma envelope_le {p : Params} {z : Rows p} {s : Fin p.n → ℝ}
    (hs : Compatible z s) : envelope z ≤ risk (p := p) s :=
  csInf_le ⟨0, by rintro _ ⟨a, _, rfl⟩; exact risk_nonneg _⟩ ⟨s, hs, rfl⟩

lemma below_envelope_near {p : Params} (z : Rows p) {b : ℝ} (hb : b < envelope z) :
    ∀ᶠ y in 𝓝 z, margin (dataset y) = 0 → b ≤ optimum (dataset y) := by
  classical
  let d := (envelope z - b) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let B := max 0 (-Real.log d)
  let C := (p.n : ℝ) * max b 0
  have hB : logistic B ≤ d := by
    apply (logistic_antitone (le_max_right ..)).trans
    simp only [logistic, neg_neg, Real.exp_log hd]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + d by linarith)]
  let W := (Fin p.n → Icc (0 : ℝ) 1) × (Fin p.n → Icc (-C) B)
  let K : Set (Rows p × W) := {v |
    (∑ i, (v.2.1 i : ℝ)) = 1 ∧ (∑ i, (v.2.1 i : ℝ) • v.1 i) = 0 ∧
    (∑ i, (v.2.1 i : ℝ) * (v.2.2 i : ℝ)) ≤ 0 ∧
    risk (p := p) (fun i => (v.2.2 i : ℝ)) ≤ b + d}
  have hK : IsClosed K := by
    dsimp only [K, W]
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    apply IsClosed.inter
    · exact isClosed_le (f := fun v : Rows p × W => ∑ i, (v.2.1 i : ℝ) * (v.2.2 i : ℝ))
        (by dsimp [W]; fun_prop) (g := fun _ => (0 : ℝ)) continuous_const
    exact isClosed_le (f := fun v : Rows p × W => risk (p := p) (fun i => (v.2.2 i : ℝ)))
      (by dsimp [W, risk, logistic]; fun_prop (disch := first | positivity | intro x; positivity))
      (g := fun _ => b + d) continuous_const
  have hz : z ∉ Prod.fst '' K := by
    rintro ⟨⟨y, u⟩, hu, hy⟩
    change y = z at hy
    subst y
    obtain ⟨hw, hsum, hscore, hrisk⟩ := hu
    have h := envelope_le (z := z) (s := fun i => (u.2 i : ℝ))
      ⟨fun i => (u.1 i : ℝ), ⟨fun i => (u.1 i).property.1, hw, hsum⟩, hscore⟩
    change risk (p := p) (fun i => (u.2 i : ℝ)) ≤ b + d at hrisk
    dsimp [d] at hrisk
    linarith
  have hh := (isClosedMap_fst_of_compactSpace K hK).isOpen_compl.mem_nhds hz
  filter_upwards [hh] with y hy hm
  apply le_ciInf
  intro w
  by_contra! h
  obtain ⟨a, ha⟩ := exists_certificate y hm
  let s := fun i => ⟪w, y i⟫
  change loss (dataset y) w < b at h
  have hr : risk (p := p) s < b := by simpa [loss_eq_risk, s] using h
  have sum_lt : (∑ i, logistic (s i)) < b * p.n := (div_lt_iff₀ (npos p)).mp hr
  have hl (i) : -C ≤ s i := by
    have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => logistic (s j))
      (fun j _ => logistic_nonneg _) (Finset.mem_univ i)
    have hj : -(s i) ≤ logistic (s i) := by
      calc
        -s i = Real.log (Real.exp (-s i)) := (Real.log_exp _).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos _) (by linarith)
    have hc : b * p.n ≤ C := by
      dsimp [C]
      rw [mul_comm b]
      gcongr
      exact le_max_left ..
    linarith
  let v : W := (fun i => ⟨a i, ha.1 i, by
    have hh := Finset.single_le_sum (s := Finset.univ) (fun j _ => ha.1 j) (Finset.mem_univ i)
    simpa [ha.2.1] using hh⟩, fun i => ⟨min (s i) B, le_min (hl i)
      ((neg_nonpos.mpr (mul_nonneg (npos p).le (le_max_right ..))).trans (le_max_left ..)), min_le_right ..⟩)
  apply hy
  refine ⟨(y, v), ⟨ha.2.1, ha.2.2, ?_, ?_⟩, rfl⟩
  · change (∑ i, a i * min (s i) B) ≤ 0
    calc
      _ ≤ ∑ i, a i * s i := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (min_le_left ..) (ha.1 i)
      _ = ⟪w, ∑ i, a i • y i⟫ := by simp [s, inner_sum, real_inner_smul_right]
      _ = 0 := by rw [ha.2.2, inner_zero_right]
  · change risk (p := p) (fun i => min (s i) B) ≤ b + d
    apply (div_le_iff₀ (npos p)).mpr
    have hi (i) : logistic (min (s i) B) ≤ logistic (s i) + d := by
      rcases le_total (s i) B with hh | hh
      · rw [min_eq_left hh]; linarith
      · rw [min_eq_right hh]; linarith [logistic_nonneg (s i)]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hh
    linarith only [sum_lt, hh, mul_comm (p.n : ℝ) d, add_mul b d (p.n : ℝ)]

end LongTails.Proofs.EmpiricalLogisticExcess

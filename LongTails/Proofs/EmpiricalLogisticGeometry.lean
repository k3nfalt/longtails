import LongTails.Setups.EmpiricalLogisticExcessGDLower
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Setups.EmpiricalLogisticExcessGD (optimum excess)

open LongTails.Setups.EmpiricalLogisticExcessGDLower (Rows dataset logistic risk Certificate Compatible envelope)

namespace LongTails.Proofs.EmpiricalLogisticExcess

@[simp] lemma signed_dataset {p : Params} (z : Rows p) (i : Fin p.n) :
    signed (dataset z) i = z i := by simp [signed, dataset]

lemma logistic_nonneg (s : ℝ) : 0 ≤ logistic s :=
  Real.log_nonneg (by linarith [Real.exp_pos (-s)])

lemma logistic_antitone : Antitone logistic := by
  intro x y h
  exact Real.log_le_log (by positivity) (by gcongr)

lemma npos (p : Params) : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos

lemma risk_nonneg {p : Params} (s : Fin p.n → ℝ) : 0 ≤ risk (p := p) s :=
  div_nonneg (Finset.sum_nonneg fun i _ => logistic_nonneg (s i)) (npos p).le

lemma loss_eq_risk {p : Params} (D : Data p) (w : Point p) :
    loss D w = risk (p := p) (fun i => ⟪w, signed D i⟫) := rfl

lemma optimum_le {p : Params} (D : Data p) (w : Point p) : optimum D ≤ loss D w :=
  ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact risk_nonneg (p := p) _⟩ w

lemma loss_zero {p : Params} (D : Data p) : loss D 0 = Real.log 2 := by
  have hn := (npos p).ne'
  norm_num [loss, hn]

lemma min_score_le_margin {p : Params} (D : Data p) (u : Point p) (hu : ‖u‖ = 1) :
    (⨅ i, ⟪u, signed D i⟫) ≤ margin D := by
  apply le_ciSup (f := fun v : {v : Point p // ‖v‖ = 1} => ⨅ i, ⟪v.val, signed D i⟫) _ ⟨u, hu⟩
  refine ⟨‖signed D 0‖, ?_⟩
  rintro _ ⟨v, rfl⟩
  refine (ciInf_le (Finite.bddBelow_range _) (0 : Fin p.n)).trans ?_
  simpa [v.property] using real_inner_le_norm v.val (signed D 0)

lemma positive_margin {p : Params} (D : Data p) (w : Point p)
    (h : ∀ i, 0 < ⟪w, signed D i⟫) : 0 < margin D := by
  have hw : w ≠ 0 := by rintro rfl; simpa using h 0
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hw]
  have hp (i : Fin p.n) : 0 < ⟪u, signed D i⟫ := by
    simpa [u, real_inner_smul_left] using mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw)) (h i)
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => ⟪u, signed D i⟫)
    Finset.univ_nonempty
  exact (hp i).trans_le ((le_ciInf (fun j => hi j (Finset.mem_univ _))).trans
    (min_score_le_margin D u hu))

lemma zero_floor {p : Params} (D : Data p) (h : margin D = 0) :
    Real.log 2 / p.n ≤ optimum D := by
  apply le_ciInf
  intro w
  have hf : ¬∀ i, 0 < ⟪w, signed D i⟫ := fun ha => by
    simpa [h] using positive_margin D w ha
  push Not at hf
  obtain ⟨i, hi⟩ := hf
  apply div_le_div_of_nonneg_right _ (npos p).le
  have one := Finset.single_le_sum (f := fun j => logistic ⟪w, signed D j⟫)
    (fun j _ => logistic_nonneg _) (Finset.mem_univ i)
  exact (show Real.log 2 ≤ logistic ⟪w, signed D i⟫ by
    simpa [logistic, ← one_add_one_eq_two] using logistic_antitone hi).trans one

lemma exists_certificate {p : Params} (z : Rows p) (hz : margin (dataset z) = 0) :
    ∃ a, Certificate z a := by
  classical
  let K := convexHull ℝ (Set.range z)
  have hc : Convex ℝ K := convex_convexHull ..
  have inside (i : Fin p.n) : z i ∈ K := subset_convexHull ℝ _ (Set.mem_range_self i)
  obtain ⟨v, hv, hm⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨_, inside 0⟩ ((Set.finite_range z).isCompact_convexHull ℝ).isComplete hc 0
  have hv₀ : v = 0 := by
    by_contra hn
    have vari := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp hm
    have hip (i : Fin p.n) : 0 < ⟪v, signed (dataset z) i⟫ := by
      have h := vari _ (inside i)
      rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
      rw [signed_dataset]
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hn)]
    simpa [hz] using positive_margin (dataset z) v hip
  change v ∈ convexHull ℝ (Set.range z) at hv
  rw [convexHull_range_eq_exists_affineCombination] at hv
  obtain ⟨s, a, ha, hs, hsum⟩ := hv
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs, hv₀] at hsum
  refine ⟨fun i => if i ∈ s then a i else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · exact ha i hi
    · exact le_rfl
  · simpa only [Finset.sum_ite_mem, Finset.univ_inter] using hs
  · simpa only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using hsum

lemma certificate_normal {p : Params} {z : Rows p} {a : Fin p.n → ℝ}
    (ha : Certificate z a) : ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, ⟪u, z i⟫ = 0 := by
  let S := Submodule.span ℝ (Set.range z)
  have hS : S ≠ ⊤ := by
    intro h
    have hi : LinearIndependent ℝ z := linearIndependent_of_top_le_span_of_card_eq_finrank
      (show ⊤ ≤ S from h.ge) (by simp)
    have hz := Fintype.linearIndependent_iff.mp hi a ha.2.2
    simpa [hz] using ha.2.1
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt S.orthogonal_eq_bot_iff.mp hS)
  refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, norm_ne_zero_iff.mpr hn], fun i => ?_⟩
  have hi := (S.mem_orthogonal' w).mp hw (z i) (Submodule.subset_span (Set.mem_range_self i))
  simp [real_inner_smul_left, hi]

lemma certificate_margin {p : Params} {z : Rows p} {a : Fin p.n → ℝ} (ha : Certificate z a) :
    margin (dataset z) = 0 := by
  obtain ⟨u, hu, hx⟩ := certificate_normal ha
  have : Nonempty {v : Point p // ‖v‖ = 1} := ⟨⟨u, hu⟩⟩
  apply le_antisymm
  · apply ciSup_le
    intro v
    simp only [signed_dataset]
    let g := ⨅ i, ⟪v.val, z i⟫
    have h : g ≤ ∑ i, a i * ⟪v.val, z i⟫ := calc
      g = ∑ i, a i * g := by rw [← Finset.sum_mul, ha.2.1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range _) i) (ha.1 i)
    rwa [← show ⟪v.val, ∑ i, a i • z i⟫ = ∑ i, a i * ⟪v.val, z i⟫ by
      simp [inner_sum, real_inner_smul_right], ha.2.2, inner_zero_right] at h
  · simpa [hx] using min_score_le_margin (dataset z) u hu

lemma positive_optimum {p : Params} (D : Data p) (h : 0 < margin D) : optimum D = 0 := by
  have : Nonempty {v : Point p // ‖v‖ = 1} :=
    ⟨⟨EuclideanSpace.single (0 : Fin p.n) (1 : ℝ), by simp⟩⟩
  obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup h
  let g := ⨅ i, ⟪u.val, signed D i⟫
  change 0 < g at hu
  apply le_antisymm _ (show 0 ≤ optimum D from le_ciInf fun (w : Point p) =>
    show 0 ≤ loss D w from risk_nonneg (p := p) _)
  apply le_of_forall_pos_le_add
  intro ε he
  let t := max 0 (-Real.log ε) / g
  have ht : 0 ≤ t := div_nonneg (le_max_left ..) hu.le
  have score (i : Fin p.n) : -Real.log ε ≤ ⟪t • u.val, signed D i⟫ := by
    rw [real_inner_smul_left]
    calc
      -Real.log ε ≤ max 0 (-Real.log ε) := le_max_right ..
      _ = t * g := (div_mul_cancel₀ _ hu.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range _) i) ht
  have bound (i : Fin p.n) : logistic ⟪t • u.val, signed D i⟫ ≤ ε := by
    apply (logistic_antitone (score i)).trans
    simp only [logistic, neg_neg, Real.exp_log he]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ε by linarith)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  have hh' : loss D (t • u.val) ≤ ε := by
    apply (div_le_iff₀ (npos p)).mpr
    simpa [loss, logistic, mul_comm] using hh
  simpa using (optimum_le D _).trans hh'

lemma zero_radius {p : Params} (D : Data p) (h : radius D = 0) (w : Point p) :
    excess D w = 0 := by
  have hi (i : Fin p.n) : D.x i = 0 := by
    have hn : ‖D.x i‖ ≤ radius D := le_ciSup (Finite.bddAbove_range (fun j => ‖D.x j‖)) i
    exact norm_le_zero_iff.mp (h ▸ hn)
  have hl (v : Point p) : loss D v = Real.log 2 := by
    norm_num [loss, signed, hi, (npos p).ne']
  simp [excess, optimum, hl]

end LongTails.Proofs.EmpiricalLogisticExcess

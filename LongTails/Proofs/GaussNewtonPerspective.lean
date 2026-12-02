import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Filter.Extr
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

namespace LongTails.Proofs.GaussNewtonPerspective

variable {Y : Type*} [NormedAddCommGroup Y]

noncomputable def perspective (z : Y) (τ : ℝ) : ℝ := ‖z‖ ^ 2 / (2 * τ) + τ / 2

lemma perspective_gap (z : Y) {τ : ℝ} (hτ : 0 < τ) :
    perspective z τ - ‖z‖ = (‖z‖ - τ) ^ 2 / (2 * τ) := by
  unfold perspective
  field_simp
  ring

lemma norm_le_perspective (z : Y) {τ : ℝ} (hτ : 0 < τ) : ‖z‖ ≤ perspective z τ := by
  have h := div_nonneg (sq_nonneg (‖z‖ - τ)) (by positivity : 0 ≤ 2 * τ)
  rw [← perspective_gap z hτ] at h
  linarith

lemma perspective_eq_norm_iff (z : Y) {τ : ℝ} (hτ : 0 < τ) :
    perspective z τ = ‖z‖ ↔ τ = ‖z‖ := by
  rw [← sub_eq_zero, perspective_gap z hτ]
  rw [div_eq_zero_iff, sq_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exfalso
      nlinarith
  · intro h
    exact Or.inl (by linarith)

lemma perspective_zero {τ : ℝ} : perspective (0 : Y) τ = τ / 2 := by
  simp [perspective]

lemma perspective_zero_not_attained {τ : ℝ} (hτ : 0 < τ) :
    perspective (0 : Y) τ ≠ 0 := by
  rw [perspective_zero]
  positivity

noncomputable def closedPerspective (z : Y) (τ : ℝ) : EReal := by
  classical
  exact if 0 < τ then (perspective z τ : EReal) else if τ = 0 ∧ z = 0 then 0 else ⊤

lemma closedPerspective_pos (z : Y) {τ : ℝ} (hτ : 0 < τ) :
    closedPerspective z τ = (perspective z τ : EReal) := by
  simp [closedPerspective, hτ]

lemma closedPerspective_zero : closedPerspective (0 : Y) 0 = 0 := by
  simp [closedPerspective]

lemma closedPerspective_zero_nonzero {z : Y} (hz : z ≠ 0) :
    closedPerspective z 0 = ⊤ := by
  simp [closedPerspective, hz]

lemma closedPerspective_negative (z : Y) {τ : ℝ} (hτ : τ < 0) :
    closedPerspective z τ = ⊤ := by
  simp [closedPerspective, not_lt.mpr hτ.le, hτ.ne]

lemma norm_le_closedPerspective (z : Y) (τ : ℝ) :
    (‖z‖ : EReal) ≤ closedPerspective z τ := by
  unfold closedPerspective
  split_ifs with hτ hz
  · exact EReal.coe_le_coe_iff.mpr (norm_le_perspective z hτ)
  · simp [hz.2]
  · exact le_top

lemma closedPerspective_at_norm (z : Y) : closedPerspective z ‖z‖ = (‖z‖ : EReal) := by
  by_cases hz : z = 0
  · simp [hz, closedPerspective_zero]
  · rw [closedPerspective_pos z (norm_pos_iff.mpr hz),
      (perspective_eq_norm_iff z (norm_pos_iff.mpr hz)).mpr rfl]

lemma closedPerspective_eq_norm_iff (z : Y) (τ : ℝ) :
    closedPerspective z τ = (‖z‖ : EReal) ↔ τ = ‖z‖ := by
  constructor
  · intro h
    by_cases hτ : 0 < τ
    · rw [closedPerspective_pos z hτ] at h
      exact (perspective_eq_norm_iff z hτ).mp (EReal.coe_injective h)
    · unfold closedPerspective at h
      simp only [ite_eq_right hτ] at h
      split_ifs at h with hz
      · simp [hz.1, hz.2]
      · exact False.elim ((EReal.coe_ne_top _).symm h)
  · rintro rfl
    exact closedPerspective_at_norm z

lemma closedPerspective_le_coe_iff (z : Y) (τ a : ℝ) :
    closedPerspective z τ ≤ (a : EReal) ↔
      0 ≤ τ ∧ 0 ≤ a ∧ ‖z‖ ^ 2 ≤ 2 * τ * a - τ ^ 2 := by
  by_cases hτ : 0 < τ
  · rw [closedPerspective_pos z hτ, EReal.coe_le_coe_iff]
    have hp : perspective z τ * (2 * τ) = ‖z‖ ^ 2 + τ ^ 2 := by
      unfold perspective
      field_simp
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2 * τ)
      exact ⟨hτ.le, (norm_nonneg z).trans ((norm_le_perspective z hτ).trans h), by nlinarith⟩
    · rintro ⟨_, _, h⟩
      apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * τ)).mp
      nlinarith
  · by_cases ht : τ = 0
    · subst τ
      by_cases hz : z = 0
      · simp [hz, closedPerspective_zero]
      · rw [closedPerspective_zero_nonzero hz]
        constructor
        · intro h
          exact False.elim ((not_le.mpr (EReal.coe_lt_top a)) h)
        · intro h
          have hp := sq_pos_of_pos (norm_pos_iff.mpr hz)
          have hh := h.2.2
          exfalso
          nlinarith
    · rw [closedPerspective_negative z (lt_of_le_of_ne (le_of_not_gt hτ) ht)]
      constructor
      · intro h
        exact False.elim ((not_le.mpr (EReal.coe_lt_top a)) h)
      · intro h
        exact False.elim (ht (le_antisymm (le_of_not_gt hτ) h.1))

lemma closedPerspective_epigraph_closed :
    IsClosed {p : Y × ℝ × ℝ | closedPerspective p.1 p.2.1 ≤ (p.2.2 : EReal)} := by
  have ht : Continuous (fun p : Y × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have ha : Continuous (fun p : Y × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
  have hz : Continuous (fun p : Y × ℝ × ℝ ↦ ‖p.1‖ ^ 2) := continuous_fst.norm.pow 2
  have hp := (isClosed_le (continuous_const (y := (0 : ℝ))) ht).inter
    ((isClosed_le (continuous_const (y := (0 : ℝ))) ha).inter
      (isClosed_le hz ((((continuous_const (y := (2 : ℝ))).mul ht).mul ha).sub (ht.pow 2))))
  convert hp using 1
  ext p
  exact closedPerspective_le_coe_iff p.1 p.2.1 p.2.2

lemma closedPerspective_iInf (z : Y) :
    (⨅ τ : ℝ, closedPerspective z τ) = (‖z‖ : EReal) := by
  apply le_antisymm
  · calc
      _ ≤ closedPerspective z ‖z‖ := iInf_le _ _
      _ = _ := closedPerspective_at_norm z
  · exact le_iInf (norm_le_closedPerspective z)

lemma perspective_positive_iInf (z : Y) :
    (⨅ τ : {τ : ℝ // 0 < τ}, (perspective z τ : EReal)) = (‖z‖ : EReal) := by
  apply le_antisymm
  · by_cases hz : z = 0
    · subst z
      apply EReal.le_of_forall_lt_iff_le.mp
      intro a ha
      have ha' : 0 < a := by simpa using ha
      calc
        _ ≤ (perspective (0 : Y) (⟨a, ha'⟩ : {τ : ℝ // 0 < τ}) : EReal) :=
          iInf_le (fun τ : {τ : ℝ // 0 < τ} ↦ (perspective (0 : Y) τ : EReal)) ⟨a, ha'⟩
        _ ≤ (a : EReal) := by
          rw [perspective_zero]
          exact EReal.coe_le_coe_iff.mpr (by linarith)
    · calc
        _ ≤ (perspective z (⟨‖z‖, norm_pos_iff.mpr hz⟩ : {τ : ℝ // 0 < τ}) : EReal) :=
          iInf_le (fun τ : {τ : ℝ // 0 < τ} ↦ (perspective z τ : EReal))
            ⟨‖z‖, norm_pos_iff.mpr hz⟩
        _ = _ := congrArg (fun x : ℝ ↦ (x : EReal))
          ((perspective_eq_norm_iff z (norm_pos_iff.mpr hz)).mpr rfl)
  · exact le_iInf fun τ ↦ EReal.coe_le_coe_iff.mpr (norm_le_perspective z τ.2)

lemma penalized_lower (z : Y) (τ p : ℝ) :
    ((‖z‖ + p : ℝ) : EReal) ≤ closedPerspective z τ + (p : EReal) := by
  rw [EReal.coe_add]
  exact add_le_add (norm_le_closedPerspective z τ) le_rfl

lemma penalized_at_norm (z : Y) (p : ℝ) :
    closedPerspective z ‖z‖ + (p : EReal) = ((‖z‖ + p : ℝ) : EReal) := by
  rw [closedPerspective_at_norm, EReal.coe_add]

lemma penalized_iInf (z : Y) (p : ℝ) :
    (⨅ τ : ℝ, closedPerspective z τ + (p : EReal)) = ((‖z‖ + p : ℝ) : EReal) := by
  apply le_antisymm
  · calc
      _ ≤ closedPerspective z ‖z‖ + (p : EReal) :=
        iInf_le (fun τ : ℝ ↦ closedPerspective z τ + (p : EReal)) ‖z‖
      _ = _ := penalized_at_norm z p
  · exact le_iInf fun τ ↦ penalized_lower z τ p

lemma joint_iInf {H : Type*} (z : H → Y) (p : H → ℝ) :
    (⨅ h : H, ⨅ τ : ℝ, closedPerspective (z h) τ + (p h : EReal)) =
      ⨅ h : H, ((‖z h‖ + p h : ℝ) : EReal) := by
  exact iInf_congr fun h ↦ penalized_iInf (z h) (p h)

lemma joint_minimum_iff {H : Type*} (z : H → Y) (p : H → ℝ) (Q : Set H) (h : H) :
    IsMinOn (fun q : H × ℝ ↦ closedPerspective (z q.1) q.2 + (p q.1 : EReal))
      (Q ×ˢ Set.univ) (h, ‖z h‖) ↔ IsMinOn (fun v ↦ ‖z v‖ + p v) Q h := by
  constructor
  · intro hm v hv
    have h := hm (show (v, ‖z v‖) ∈ Q ×ˢ Set.univ from ⟨hv, Set.mem_univ _⟩)
    change closedPerspective (z _) ‖z _‖ + (p _ : EReal) ≤
      closedPerspective (z v) ‖z v‖ + (p v : EReal) at h
    rw [penalized_at_norm, penalized_at_norm, EReal.coe_le_coe_iff] at h
    exact h
  · intro hm q hq
    calc
      _ = ((‖z h‖ + p h : ℝ) : EReal) := penalized_at_norm (z h) (p h)
      _ ≤ ((‖z q.1‖ + p q.1 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (hm hq.1)
      _ ≤ _ := penalized_lower (z q.1) q.2 (p q.1)

lemma weighted_penalized_lower (z : Y) (τ d : ℝ) {w : ℝ} (hw : 0 < w) :
    ((w * (‖z‖ + d) : ℝ) : EReal) ≤
      (w : EReal) * (closedPerspective z τ + (d : EReal)) := by
  by_cases hτ : 0 < τ
  · rw [closedPerspective_pos z hτ, ← EReal.coe_add, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left (add_le_add (norm_le_perspective z hτ) le_rfl) hw.le
  · unfold closedPerspective
    rw [ite_eq_right hτ]
    split_ifs with hz
    · simp [hz.2, ← EReal.coe_mul]
    · rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hw]
      exact le_top

lemma coe_finset_sup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    ((s.sup' hs f : ℝ) : EReal) = s.sup' hs (fun i ↦ (f i : EReal)) := by
  exact Finset.apply_sup'_eq_sup'_comp hs (fun a : ℝ ↦ (a : EReal))
    EReal.coe_strictMono.monotone.map_sup

lemma grouped_lower {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (z : ι → Y) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (d : ℝ) (τ : ι → ℝ) :
    ((s.sup' hs (fun i ↦ w i * (‖z i‖ + d)) : ℝ) : EReal) ≤
      s.sup' hs (fun i ↦ (w i : EReal) * (closedPerspective (z i) (τ i) + (d : EReal))) := by
  rw [coe_finset_sup]
  apply Finset.sup'_le
  intro i hi
  exact (weighted_penalized_lower (z i) (τ i) d (hw i hi)).trans (Finset.le_sup'
    (fun i ↦ (w i : EReal) * (closedPerspective (z i) (τ i) + (d : EReal))) hi)

lemma grouped_at_norm {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (z : ι → Y) (w : ι → ℝ) (d : ℝ) :
    s.sup' hs (fun i ↦ (w i : EReal) * (closedPerspective (z i) ‖z i‖ + (d : EReal))) =
      ((s.sup' hs (fun i ↦ w i * (‖z i‖ + d)) : ℝ) : EReal) := by
  rw [coe_finset_sup]
  apply Finset.sup'_congr hs rfl
  intro i _
  rw [penalized_at_norm, ← EReal.coe_mul]

lemma grouped_iInf {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (z : ι → Y) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (d : ℝ) :
    (⨅ τ : ι → ℝ,
      s.sup' hs (fun i ↦ (w i : EReal) * (closedPerspective (z i) (τ i) + (d : EReal)))) =
      ((s.sup' hs (fun i ↦ w i * (‖z i‖ + d)) : ℝ) : EReal) := by
  apply le_antisymm
  · calc
      _ ≤ s.sup' hs
          (fun i ↦ (w i : EReal) * (closedPerspective (z i) ‖z i‖ + (d : EReal))) :=
        iInf_le (fun τ : ι → ℝ ↦ s.sup' hs
          (fun i ↦ (w i : EReal) * (closedPerspective (z i) (τ i) + (d : EReal))))
          (fun i ↦ ‖z i‖)
      _ = _ := grouped_at_norm s hs z w d
  · exact le_iInf (grouped_lower s hs z w hw d)

end LongTails.Proofs.GaussNewtonPerspective

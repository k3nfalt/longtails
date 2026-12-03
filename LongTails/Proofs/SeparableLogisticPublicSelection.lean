import LongTails.Proofs.SeparableLogisticPublicSeparation
import LongTails.Proofs.SeparableLogisticPublicExistence
import Mathlib.Analysis.Complex.ExponentialBounds

open Set
open LongTails.Setups.SeparableLogisticLossGDPublicData
open LongTails.Algorithms.SeparableLogisticPublicCertificate
open LongTails.Proofs.SeparableLogisticPublicExistence
open LongTails.Proofs.SeparableLogisticPublicSeparation

namespace LongTails.Proofs.SeparableLogisticPublicSelection

private lemma mem_window {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ+, η ∈ Icc (m : ℝ)⁻¹ (m : ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max η η⁻¹)
  have hm' : 0 < (m : ℝ) := hη.trans ((le_max_left _ _).trans_lt hm)
  have hw : (m : ℝ)⁻¹ ≤ η := by
    rw [inv_le_comm₀ hm' hη]
    exact ((le_max_right _ _).trans_lt hm).le
  exact ⟨⟨m,by exact_mod_cast hm'⟩,hw,((le_max_left _ _).trans_lt hm).le⟩

lemma count_as_inf (p : Params) :
    (⨅ k : {k : ℕ // ∃ η : ℝ, 0 < η ∧ η ∉ excluded p k}, k.val) = count p := by
  unfold iInf count
  apply congrArg sInf
  ext k
  constructor
  · rintro ⟨⟨k,η,hη,he⟩,rfl⟩
    obtain ⟨m,hm⟩ := mem_window hη
    exact ⟨m,fun h => he (h hm)⟩
  · rintro ⟨m,hm⟩
    obtain ⟨η,hη,he⟩ := not_subset.mp hm
    have hp : 0 < (m:ℝ) := by exact_mod_cast m.pos
    exact ⟨⟨k,η,(inv_pos.mpr hp).trans_le hη.1,he⟩,rfl⟩

lemma uncovered_window (p : Params) {η : ℝ} (hη : 0 < η) (k : ℕ)
    (hh : ∃ j ≤ k, loss p ((next p η)^[j] 0) ≤ p.ε) : ∃ m, ¬ covered p k m := by
  obtain ⟨m,hm⟩ := mem_window hη
  refine ⟨m,fun h => ?_⟩
  have he := h hm
  obtain ⟨j,hj,hv⟩ := hh
  exact (miss_of_excluded p k he j hj).not_ge hv

lemma count_le_of_hit (p : Params) {η : ℝ} (hη : 0 < η) {j : ℕ}
    (hh : loss p ((next p η)^[j] 0) ≤ p.ε) : count p ≤ j :=
  Nat.sInf_le (s := {k | ∃ m, ¬ covered p k m}) (uncovered_window p hη j ⟨j,le_rfl,hh⟩)

lemma valid_accuracy (p : Params) (hv : spec.valid p) : 0 < p.ε ∧ p.ε < loss p 0 := by
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hz : loss p 0 = Real.log 2 := by
    simp [loss, one_add_one_eq_two, ne_of_gt hn]
  rw [hz]
  exact ⟨lt_of_lt_of_le (by positivity) hv.2.2.2.1, by linarith only [hv.2.2.2.2,Real.log_two_gt_d9]⟩

lemma selected (p : Params) (hv : spec.valid p) :
    0 < rate p ∧ ∃ j ≤ count p, loss p ((next p (rate p))^[j] 0) ≤ p.ε := by
  obtain ⟨t, ht⟩ := unit_step_hits p (valid_accuracy p hv).1 hv.2.1
  obtain ⟨m,hm⟩ : ∃ m, ¬ covered p (count p) m :=
    Nat.sInf_mem (s := {k | ∃ m, ¬ covered p k m}) ⟨t,uncovered_window p zero_lt_one t ⟨t,le_rfl,ht⟩⟩
  obtain ⟨hw,hw'⟩ : ∃ hn : 0 < window p, ¬ covered p (count p) ⟨window p, hn⟩ :=
    Nat.sInf_mem (s := {n : ℕ | ∃ hn : 0 < n, ¬ covered p (count p) ⟨n,hn⟩}) ⟨m.val,m.pos,hm⟩
  let W := Icc (window p : ℝ)⁻¹ (window p)
  let E := excluded p (count p)
  have hE : IsOpen E := isOpen_iUnion fun a => isOpen_iUnion fun b => isOpen_iUnion fun _ => isOpen_Ioo
  have hne : (W \ E).Nonempty := by
    obtain ⟨η,hmem,hex⟩ := not_subset.mp hw'
    exact ⟨η,hmem,hex⟩
  have hsel : rate p ∈ W \ E :=
    (isClosed_Icc.inter hE.isClosed_compl).csInf_mem hne ⟨_,fun _ h => h.1.1⟩
  have hp : 0 < rate p := (inv_pos.mpr (Nat.cast_pos.mpr hw)).trans_le hsel.1.1
  refine ⟨hp,?_⟩
  by_contra! h
  exact hsel.2 (excluded_of_miss p _ hp h)

lemma count_pos (p : Params) (hv : spec.valid p) : 0 < count p := by
  obtain ⟨_,j,hj,hh⟩ := selected p hv
  by_contra! h
  obtain rfl : j = 0 := by omega
  exact (valid_accuracy p hv).2.not_ge (by simpa using hh)

end LongTails.Proofs.SeparableLogisticPublicSelection

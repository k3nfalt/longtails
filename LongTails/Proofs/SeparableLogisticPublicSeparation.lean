import LongTails.Proofs.SeparableLogisticPublicGeometry
import LongTails.Proofs.SeparableLogisticPublicQuadratics

open Set
open LongTails.Setups.SeparableLogisticLossGDPublicData
open LongTails.Algorithms.SeparableLogisticPublicCertificate
open LongTails.Proofs.SeparableLogisticPublicGeometry
open LongTails.Proofs.SeparableLogisticPublicQuadratics

namespace LongTails.Proofs.SeparableLogisticPublicSeparation

private lemma fixed_test (p : Params) (η : ℝ) {K : Set (Point p)} (hK : IsCompact K)
    (k : ℕ) (z : Point p) (h : ℝ)
    (hm : ∀ j ≤ k, p.ε < loss p ((next p η)^[j] z)) :
    ∃ q : ℕ → Quadratic (Point p), h < (q 0).value z ∧
      (∀ j ≤ k, 0 ≤ (q j).curvature ∧ ∀ w ∈ K, loss p w ≤ p.ε → (q j).value w < 0) ∧
      ∀ j < k, ∀ w ∈ K, (q j).value w < (q (j+1)).value (next p η w) := by
  have hs : IsCompact (K ∩ {w | loss p w ≤ p.ε}) :=
    hK.inter_right (isClosed_le (continuous_loss p) continuous_const)
  induction k generalizing z h with
  | zero =>
    obtain ⟨c, hc, hcap⟩ := supporting_cap hs z (h+1) (fun _ => 0) continuous_const
      (fun hz => False.elim ((not_le.mpr (by simpa using hm 0 le_rfl)) hz.2))
    refine ⟨fun _ => cap z (h+1) c, ?_, ?_, by simp⟩
    · simp [cap_value]
    · exact fun _ _ => ⟨hc, fun w hw hl => hcap w ⟨hw, hl⟩⟩
  | succ k ih =>
    obtain ⟨r, hstart, hneg, hstep⟩ := ih (next p η z) (h+2) (fun j hj => by
      simpa only [Function.iterate_succ_apply] using hm (j+1) (Nat.succ_le_succ hj))
    obtain ⟨c, hc, hcap⟩ := supporting_cap hs z (h+1) (fun _ => 0) continuous_const
      (fun hz => False.elim ((not_le.mpr (by simpa using hm 0 (Nat.zero_le _))) hz.2))
    have hn : Continuous (next p η) := (continuous_next p).comp (continuous_const.prodMk continuous_id)
    obtain ⟨d, hd, hnext⟩ := supporting_cap hK z (h+1) (fun w => (r 0).value (next p η w))
      ((continuous_value _).comp hn) (fun _ => by linarith)
    let q₀ := cap z (h+1) (max c d)
    have hle (w : Point p) {x : ℝ} (hx : x ≤ max c d) :
        q₀.value w ≤ (cap z (h+1) x).value w := by
      simp only [q₀, cap_value]
      linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg ‖w-z‖)]
    refine ⟨(fun j => Nat.casesOn j q₀ r), ?_, ?_, ?_⟩
    · simp [q₀, cap_value]
    · rintro (_ | j) hj
      · exact ⟨hc.trans (le_max_left _ _), fun w hw hl =>
          (hle w (le_max_left _ _)).trans_lt (hcap w ⟨hw,hl⟩)⟩
      · exact hneg j (by omega)
    · rintro (_ | j) hj
      · exact fun w hw => (hle w (le_max_right _ _)).trans_lt (hnext w hw)
      · exact hstep j (by omega)

lemma excluded_of_miss (p : Params) (k : ℕ) {η : ℝ} (hη : 0 < η)
    (hm : ∀ j ≤ k, p.ε < loss p ((next p η)^[j] 0)) : η ∈ excluded p k := by
  classical
  let K := domain p k (η + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨q, hpos, hneg, hstep⟩ := fixed_test p η hK k 0 0 hm
  let S : Set (ℝ × Point p) := ⋂ j : Fin k,
    {x | (q j.val).value x.2 < (q (j.val+1)).value (next p x.1 x.2)}
  have ho : IsOpen S := isOpen_iInter_of_finite fun j =>
    isOpen_lt ((continuous_value _).comp continuous_snd) ((continuous_value _).comp (continuous_next p))
  have hi : ({η} : Set ℝ) ×ˢ K ⊆ S := by
    rintro ⟨u,w⟩ ⟨hu,hw⟩
    obtain rfl : u = η := hu
    exact mem_iInter.mpr fun j => hstep j j.isLt w hw
  obtain ⟨U,V,hu,_,hU,hV,hs⟩ := generalized_tube_lemma isCompact_singleton hK ho hi
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds (hU (mem_singleton η)))
  obtain ⟨a, ha, haη⟩ := exists_rat_btwn (max_lt hlr.1 hη : max l 0 < η)
  obtain ⟨b, hηb, hb⟩ := exists_rat_btwn (lt_min hlr.2 (show η < η+1 by linarith))
  have hbox : domain p k b ⊆ K := by
    apply Metric.closedBall_subset_closedBall
    have hbr := hb.trans_le (min_le_right _ _)
    gcongr
    exact rowBound_nonneg p
  have ht {s : ℝ} (hs' : s ∈ U) (j : ℕ) (hj : j < k) (w : Point p) (hw : w ∈ domain p k b) :
      (q j).value w < (q (j+1)).value (next p s w) :=
    mem_iInter.mp (hs (show (s,w) ∈ U ×ˢ V from ⟨hs',hV (hbox hw)⟩)) ⟨j,hj⟩
  have hcert : LocalTest p k a b q :=
    ⟨(le_max_right _ _).trans_lt ha, haη.trans hηb, hpos,
      fun j hj => ⟨(hneg j hj).1,fun w hw => (hneg j hj).2 w (hbox hw)⟩,
      fun j hj w hw =>
        ⟨ht (hsub ⟨(le_max_left _ _).trans_lt ha,haη.trans hlr.2⟩) j hj w hw,
         ht (hsub ⟨hlr.1.trans hηb,hb.trans_le (min_le_left _ _)⟩) j hj w hw⟩⟩
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨⟨q,hcert⟩,haη,hηb⟩⟩⟩

lemma miss_of_excluded (p : Params) (k : ℕ) {η : ℝ} (he : η ∈ excluded p k) :
    ∀ j ≤ k, p.ε < loss p ((next p η)^[j] 0) := by
  obtain ⟨a, ha⟩ := mem_iUnion.mp he
  obtain ⟨b, hb⟩ := mem_iUnion.mp ha
  obtain ⟨⟨q,hq⟩,hη⟩ := mem_iUnion.mp hb
  obtain ⟨ha₀, _, hpos, hneg, hstep⟩ := hq
  have hmem {j : ℕ} (hj : j ≤ k) := path_mem p (ha₀.trans hη.1).le hη.2.le hj
  have hval (j : ℕ) (hj : j ≤ k) : 0 < (q j).value ((next p η)^[j] 0) := by
    induction j with
    | zero => simpa using hpos
    | succ j ih =>
      have hw := hstep j (by omega) _ (hmem (show j ≤ k by omega))
      rw [Function.iterate_succ_apply']
      exact (ih (by omega)).trans (lower_on_segment _ (hneg _ hj).1 _ _ hη.1.le hη.2.le hw.1 hw.2)
  intro j hj
  by_contra! hl
  exact (hval j hj).asymm ((hneg j hj).2 _ (hmem hj) hl)

end LongTails.Proofs.SeparableLogisticPublicSeparation

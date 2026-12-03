import LongTails.Proofs.SeparableLogisticPublicShadow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter Topology
open LongTails.Proofs.SeparableLogisticPublicRotation
open LongTails.Proofs.SeparableLogisticPublicShadow

namespace LongTails.Proofs.SeparableLogisticPublicDynamics

noncomputable def risk (g θ η : ℝ) (t : ℕ) : ℝ :=
  let v := state g θ η t
  (Real.log (1+Real.exp (-(η*plus g θ v))) + Real.log (1+Real.exp (-(η*minus g θ v))))/2

lemma large_scores {x y : ℝ}
    (h : (Real.log (1+Real.exp (-x))+Real.log (1+Real.exp (-y)))/2 ≤ 1/512) :
    Real.log 2 ≤ x ∧ Real.log 2 ≤ y := by
  have hlog (s : ℝ) : 0 ≤ Real.log (1+Real.exp (-s)) := Real.log_nonneg (by linarith [Real.exp_pos (-s)])
  have hx {s : ℝ} (hs : Real.log (1+Real.exp (-s)) ≤ 1/256) : Real.log 2 ≤ s := by
    by_contra! hh
    have he := Real.exp_le_exp.mpr (neg_le_neg hh.le)
    rw [Real.exp_neg (Real.log 2),Real.exp_log (by norm_num : (0:ℝ)<2)] at he
    have hi := Real.log_le_log (by norm_num : (0:ℝ) < 1+(2:ℝ)⁻¹) (add_le_add_right he 1)
    have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<1+2⁻¹)
    norm_num at hb
    linarith
  exact ⟨hx (by linarith only [h,hlog y]),hx (by linarith only [h,hlog x])⟩

lemma required_scale {g θ η : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hη : 0 < η) {t : ℕ}
    (hr : risk g θ η t ≤ 1/512) : Real.log 2 ≤ η*g^2*t := by
  let v := state g θ η t
  obtain ⟨ha,hb⟩ := large_scores hr
  change Real.log 2 ≤ η*plus g θ v at ha
  change Real.log 2 ≤ η*minus g θ v at hb
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ'.le))
    (mul_le_mul_of_nonneg_left hb hθ.le)
  unfold plus minus at hcomb
  have hv : v.1 ≤ t := axial_le g θ η t
  nlinarith only [hcomb,mul_le_mul_of_nonneg_left hv (mul_nonneg hη.le (sq_nonneg g))]

private lemma score_limits {α : Type*} {l : Filter α} {g η : α → ℝ} {g₀ θ : ℝ} {k : ℕ}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l atTop) (hs : ∀ j < k, compatible g₀ θ j) :
    Tendsto (fun i => plus (g i) θ (state (g i) θ (η i) (k+1))) l (𝓝 (plus g₀ θ (reference θ k))) ∧
    Tendsto (fun i => minus (g i) θ (state (g i) θ (η i) (k+1))) l (𝓝 (minus g₀ θ (reference θ k))) := by
  have hv := hard_limit hg hη k hs
  have h₁ := (continuous_fst.tendsto (reference θ k)).comp hv
  have h₂ := (continuous_snd.tendsto (reference θ k)).comp hv
  exact ⟨((hg.pow 2).mul h₁).add (tendsto_const_nhds.mul h₂),
    ((hg.pow 2).mul h₁).sub (tendsto_const_nhds.mul h₂)⟩

lemma eventually_misses {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (k : ℕ)
    (hn : ∀ j ≤ k, transverse θ j ≠ 0) :
    ∀ᶠ g in 𝓝 (0:ℝ), ∀ η > 0, 1/512 < risk g θ η (k+1) := by
  let l : Filter (ℝ × ℝ) := 𝓝 (0:ℝ) ×ˢ atTop
  have hg : Tendsto Prod.fst l (𝓝 (0:ℝ)) := tendsto_fst
  have hη : Tendsto Prod.snd l atTop := tendsto_snd
  obtain ⟨ha,hb⟩ := score_limits hg hη (fun j hj => compatible_zero hθ hθ' (hn j hj.le))
  have he : ∀ᶠ p : ℝ × ℝ in l, 0 < p.2 → 1/512 < risk p.1 θ p.2 (k+1) := by
    rcases compatible_zero hθ hθ' (hn k le_rfl) with ⟨_,hn',_⟩ | ⟨_,_,hn'⟩
    · filter_upwards [ha.eventually_lt_const hn'] with p hp hpos
      by_contra! hh
      exact ((large_scores hh).1.trans_lt (mul_neg_of_pos_of_neg hpos hp)).not_ge (Real.log_nonneg (by norm_num))
    · filter_upwards [hb.eventually_lt_const hn'] with p hp hpos
      by_contra! hh
      exact ((large_scores hh).2.trans_lt (mul_neg_of_pos_of_neg hpos hp)).not_ge (Real.log_nonneg (by norm_num))
  obtain ⟨G,hG,H,hH,hGH⟩ := eventually_prod_iff.mp he
  obtain ⟨M,hM⟩ := eventually_atTop.mp hH
  have ht : Tendsto (fun g : ℝ => M*g^2*((k+1:ℕ):ℝ)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun g : ℝ => M*g^2*((k+1:ℕ):ℝ)) := by fun_prop
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] using hc.tendsto 0
  filter_upwards [hG,ht.eventually_lt_const (Real.log_pos (by norm_num : (1:ℝ)<2))] with g hG' hs η hp
  by_cases h : M ≤ η
  · exact hGH hG' (hM η h) hp
  · by_contra! hh
    have hl := required_scale hθ hθ' hp hh
    have hle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg g)) (Nat.cast_nonneg (k+1))
    exact hs.not_ge (hl.trans hle)

lemma eventually_hits {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) {k : ℕ}
    (hn : ∀ j < k, transverse θ j ≠ 0) (hz : transverse θ k = 0) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), ∃ η > 0, risk g θ η (k+1) ≤ 1/512 := by
  have he : ∀ᶠ g in 𝓝 (0:ℝ), ∀ j : Fin k, compatible g θ j.val :=
    eventually_all.mpr fun j => compatible_near (compatible_zero hθ hθ' (hn j j.isLt))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with g hcomp hg
  change 0 < g at hg
  have hc : ∀ j < k, compatible g θ j := fun j hj => hcomp ⟨j,hj⟩
  obtain ⟨ha,hb⟩ := score_limits (η := id) (l := atTop)
    (tendsto_const_nhds (x := g)) tendsto_id hc
  have hp : 0 < plus g θ (reference θ k) := by simp [plus,reference,hz]; positivity
  have hm : 0 < minus g θ (reference θ k) := by simp [minus,reference,hz]; positivity
  have hlog {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) :
      Tendsto (fun η => Real.log (1+Real.exp (-(u η)))) atTop (𝓝 0) := by
    have h₀ := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)
    simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num : (1:ℝ)+0 ≠ 0)).tendsto.comp
      ((tendsto_const_nhds (x := (1:ℝ))).add h₀)
  have hr : Tendsto (fun η => risk g θ η (k+1)) atTop (𝓝 0) := by
    simpa only [risk,id_eq,zero_add,zero_div] using
      ((hlog (tendsto_id.atTop_mul_pos hp ha)).add (hlog (tendsto_id.atTop_mul_pos hm hb))).div_const 2
  obtain ⟨η,hη,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hr.eventually_lt_const (by norm_num : (0:ℝ)<1/512))).exists
  exact ⟨η,hη,hh.le⟩

end LongTails.Proofs.SeparableLogisticPublicDynamics

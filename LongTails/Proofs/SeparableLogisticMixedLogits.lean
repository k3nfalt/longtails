import LongTails.Proofs.SeparableLogisticCenteredInverse

namespace LongTails.Proofs.SeparableLogisticMixedLogits

open SeparableLogisticBoxInverse

lemma symmetric_lip {m x y : ℝ} (hm : 0<m) (hx : x∈Set.Icc m (1-m)) (hy : y∈Set.Icc m (1-m)) :
    |odds x-odds y| ≤ (2/m)*|x-y| := by
  have symm (w : ℝ) (hw : w∈Set.Icc m (1-m)) : odds (1-w)= -odds w := by
    have wp := hm.trans_le hw.1
    have up : 0<1-w := by linarith only [hm,hw.2]
    rw [odds,odds,sub_sub_cancel,Real.log_div wp.ne' up.ne',Real.log_div up.ne' wp.ne'];ring
  have rev {v : ℝ} (h : v∈Set.Icc m (1-m)) (hf : 1/2 ≤ v) : 1-v∈Set.Icc m (1/2:ℝ) :=
    ⟨by linarith only [h.2],by linarith only [hf]⟩
  have opp {u v : ℝ} (hu : u∈Set.Icc m (1-m)) (hv : v∈Set.Icc m (1-m))
      (uu : 1/2≤u) (vv : 1/2≤v) :
      |odds u-odds v| ≤ (2/m)*|u-v| := by
    have h := odds_lip hm (rev hu uu) (rev hv vv)
    rwa [symm u hu,symm v hv,show -odds u- -odds v= -(odds u-odds v) by ring,
      show (1-u)-(1-v)= -(u-v) by ring,abs_neg,abs_neg] at h
  have mid : (1/2:ℝ)∈Set.Icc m (1-m) := by constructor <;> linarith only [hx.1,hx.2]
  have cross {u v : ℝ} (hu : u∈Set.Icc m (1-m)) (hv : v∈Set.Icc m (1-m))
      (uu : u≤1/2) (vv : 1/2≤v) : |odds u-odds v| ≤ (2/m)*|u-v| := by
    have a := odds_lip hm ⟨hu.1,uu⟩ (show (1/2:ℝ) ∈ Set.Icc m (1/2) from ⟨mid.1,le_rfl⟩)
    have b := opp mid hv le_rfl vv
    have t := abs_sub_le (odds u) (odds (1/2)) (odds v)
    rw [abs_of_nonpos (sub_nonpos.mpr uu)] at a
    rw [abs_of_nonpos (sub_nonpos.mpr vv)] at b
    rw [abs_of_nonpos (sub_nonpos.mpr (uu.trans vv))]
    linarith only [a,b,t]
  rcases le_total x (1/2) with hh|hh <;> rcases le_total y (1/2) with hk|hk
  · exact odds_lip hm ⟨hx.1,hh⟩ ⟨hy.1,hk⟩
  · exact cross hx hy hh hk
  · rw [abs_sub_comm,abs_sub_comm x y];exact cross hy hx hk hh
  · exact opp hx hy hh hk

end LongTails.Proofs.SeparableLogisticMixedLogits

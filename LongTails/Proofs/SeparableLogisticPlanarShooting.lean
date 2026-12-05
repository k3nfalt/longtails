import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

namespace LongTails.Proofs.SeparableLogisticPlanarShooting

open Set

lemma increasing_crossing (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (ha : f a ≤ 0) (hb : 1 ≤ f b) :
    ∃ c d : ℝ,a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ f c=0 ∧ f d=1 ∧
      ∀ x ∈ Icc c d,f x ∈ Icc 0 1 := by
  let T := Icc a b ∩ f ⁻¹' {1}
  have hT : IsCompact T := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hne : T.Nonempty := by
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab hf.continuousOn
      (show (1:ℝ) ∈ Icc (f a) (f b) from ⟨ha.trans zero_le_one,hb⟩)
    exact ⟨x,hx,he⟩
  obtain ⟨d,hd⟩ := hT.exists_isLeast hne
  obtain ⟨⟨had,hdb⟩,hd'⟩ := hd.1
  change f d=1 at hd'
  let S := Icc a d ∩ f ⁻¹' {0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hne' : S.Nonempty := by
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc had hf.continuousOn
      (show (0:ℝ) ∈ Icc (f a) (f d) from ⟨ha,hd' ▸ zero_le_one⟩)
    exact ⟨x,hx,he⟩
  obtain ⟨c,hc⟩ := hS.exists_isGreatest hne'
  obtain ⟨⟨hac,hcd⟩,hc'⟩ := hc.1
  change f c=0 at hc'
  refine ⟨c,d,hac,hcd,hdb,hc',hd',?_⟩
  intro x hx
  obtain ⟨hcx,hxd⟩ := hx
  constructor
  · by_contra! hn
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc hxd hf.continuousOn
      (show (0:ℝ) ∈ Icc (f x) (f d) from ⟨hn.le,hd' ▸ zero_le_one⟩)
    have hzc : z ≤ c := hc.2 ⟨⟨(hac.trans hcx).trans hz.1,hz.2⟩,he⟩
    have hxc := le_antisymm (hz.1.trans hzc) hcx
    exact hn.ne (hxc ▸ hc')
  · by_contra! hn
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc hcx hf.continuousOn
      (show (1:ℝ) ∈ Icc (f c) (f x) from ⟨hc' ▸ zero_le_one,hn.le⟩)
    have hdz : d ≤ z := hd.2 ⟨⟨hac.trans hz.1,(hz.2.trans hxd).trans hdb⟩,he⟩
    have hdx := le_antisymm (hdz.trans hz.2) hxd
    exact hn.ne' (hdx ▸ hd')

lemma crossing (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : (f a ≤ 0 ∧ 1 ≤ f b) ∨ (1 ≤ f a ∧ f b ≤ 0)) :
    ∃ c d : ℝ,a ≤ c ∧ c ≤ d ∧ d ≤ b ∧
      ((f c=0 ∧ f d=1) ∨ (f c=1 ∧ f d=0)) ∧ ∀ x ∈ Icc c d, f x ∈ Icc 0 1 := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨c,d,hac,hcd,hdb,hc,hd,hall⟩ := increasing_crossing f hf hab ha hb
    exact ⟨c,d,hac,hcd,hdb,Or.inl ⟨hc,hd⟩,hall⟩
  · obtain ⟨c,d,hac,hcd,hdb,hc,hd,hall⟩ := increasing_crossing (fun x => 1-f x)
      (continuous_const.sub hf) hab (by linarith) (by linarith)
    refine ⟨c,d,hac,hcd,hdb,Or.inr ⟨by linarith,by linarith⟩,?_⟩
    intro x hx
    obtain ⟨h₁,h₂⟩ := hall x hx
    constructor <;> linarith

def span (f : ℝ → ℝ) (ok : ℝ → Prop) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ ((f a=0 ∧ f b=1) ∨ (f a=1 ∧ f b=0)) ∧
    ∀ x ∈ Icc a b,ok x ∧ f x ∈ Icc 0 1

lemma make_span (f : ℝ → ℝ) (hf : Continuous f) (ok : ℝ → Prop) {a b : ℝ} (hab : a ≤ b)
    (h : (f a ≤ 0 ∧ 1 ≤ f b) ∨ (1 ≤ f a ∧ f b ≤ 0)) (hall : ∀ x ∈ Icc a b,ok x) :
    span f ok := by
  obtain ⟨c,d,hac,hcd,hdb,he,hval⟩ := crossing f hf hab h
  exact ⟨c,d,hcd,he,fun x hx => ⟨hall x ⟨hac.trans hx.1,hx.2.trans hdb⟩,hval x hx⟩⟩

lemma transfer {f g : ℝ → ℝ} {ok next : ℝ → Prop} (hf : span f ok) (hg : Continuous g)
    (hall : ∀ x,ok x → f x ∈ Icc 0 1 → next x)
    (hedge : (∀ x,ok x → (f x=0 → g x ≤ 0) ∧ (f x=1 → 1 ≤ g x)) ∨
      (∀ x,ok x → (f x=0 → 1 ≤ g x) ∧ (f x=1 → g x ≤ 0))) : span g next := by
  obtain ⟨a,b,hab,he,hvals⟩ := hf
  apply make_span g hg next hab _ (fun x hx => hall x (hvals x hx).1 (hvals x hx).2)
  have ha := (hvals a (left_mem_Icc.mpr hab)).1
  have hb := (hvals b (right_mem_Icc.mpr hab)).1
  rcases hedge with h|h <;> rcases he with ⟨he,he'⟩|⟨he,he'⟩
  · exact Or.inl ⟨(h a ha).1 he,(h b hb).2 he'⟩
  · exact Or.inr ⟨(h a ha).2 he,(h b hb).1 he'⟩
  · exact Or.inr ⟨(h a ha).1 he,(h b hb).2 he'⟩
  · exact Or.inl ⟨(h a ha).2 he,(h b hb).1 he'⟩

end LongTails.Proofs.SeparableLogisticPlanarShooting

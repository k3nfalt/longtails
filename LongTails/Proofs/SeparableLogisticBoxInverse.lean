import LongTails.Proofs.SeparableLogisticShadow
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace LongTails.Proofs.SeparableLogisticBoxInverse

variable {ι : Type*} [Fintype ι]

lemma box_fixed (l u : ι → ℝ) (hlu : l ≤ u) (F : (ι → ℝ) → (ι → ℝ))
    (hmap : Set.MapsTo F (Set.Icc l u) (Set.Icc l u))
    {ρ : ℝ} (hp : 0 ≤ ρ) (hlt : ρ < 1)
    (hlip : ∀ v ∈ Set.Icc l u, ∀ w ∈ Set.Icc l u, ∀ i,
      |F v i-F w i| ≤ ρ*‖v-w‖) :
    ∃ q ∈ Set.Icc l u, F q = q := by
  let S := Set.Icc l u
  let f : S → S := fun q => ⟨F q,hmap q.property⟩
  have : Nonempty S := ⟨⟨l,le_rfl,hlu⟩⟩
  have : CompleteSpace S := isClosed_Icc.completeSpace_coe
  let k : NNReal := ⟨ρ,hp⟩
  have hf : ContractingWith k f := by
    refine ⟨by exact_mod_cast hlt,LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (F v.val) (F w.val) ≤ ρ*dist v.val w.val
    rw [dist_eq_norm,dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hp (norm_nonneg _))).2
    exact hlip v v.property w w.property
  let q := hf.fixedPoint f
  exact ⟨q,q.property,congrArg Subtype.val hf.fixedPoint_isFixedPt.eq⟩

noncomputable def odds (t : ℝ) : ℝ := Real.log ((1-t)/t)

lemma odds_lip {d x y : ℝ} (hd : 0 < d) (hx : x ∈ Set.Icc d (1/2 : ℝ))
    (hy : y ∈ Set.Icc d (1/2 : ℝ)) :
    |odds x-odds y| ≤ (2/d)*|x-y| := by
  let f := fun t : ℝ => Real.log (1-t)-Real.log t
  let f' := fun t : ℝ => (-1)/(1-t)-1/t
  have h (t : ℝ) (ht : t ∈ Set.Icc d (1/2 : ℝ)) : 0 < t ∧ 0 < 1-t :=
    ⟨hd.trans_le ht.1,by linarith [ht.2]⟩
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc d (1/2 : ℝ)) : HasDerivAt f (f' t) t := by
    have h₁ := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).log (h t ht).2.ne'
    have h₂ := Real.hasDerivAt_log (h t ht).1.ne'
    convert! h₁.sub h₂ using 1; first | rfl | (dsimp [f,f']; ring)
  have hb (t : ℝ) (ht : t ∈ Set.Icc d (1/2 : ℝ)) : ‖f' t‖ ≤ 2/d := by
    obtain ⟨h₁,h₂⟩ := h t ht
    have hlow : d ≤ 1-t := by linarith [ht.1,ht.2]
    have ha := one_div_le_one_div_of_le hd hlow
    have hc := one_div_le_one_div_of_le hd ht.1
    dsimp only [f']; rw [Real.norm_eq_abs,neg_div,abs_of_nonpos (by linarith [one_div_pos.mpr h₁,one_div_pos.mpr h₂] : -(1/(1-t))-1/t ≤ 0)]
    linarith [show 2/d=1/d+1/d by ring]
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (s := Set.Icc d (1/2 : ℝ))
    (fun t ht => (hdiff t ht).hasDerivWithinAt) hb (convex_Icc ..) hy hx
  simpa [f,odds,Real.log_div (h x hx).2.ne' (h x hx).1.ne',
      Real.log_div (h y hy).2.ne' (h y hy).1.ne',Real.norm_eq_abs] using hh

lemma sigmoid_tail_lip {a x y : ℝ} (hx : x ≤ -a) (hy : y ≤ -a) :
    |Real.sigmoid x-Real.sigmoid y| ≤ Real.exp (-a)*|x-y| := by
  have hb (t : ℝ) (ht : t ∈ Set.Iic (-a)) : ‖Real.sigmoid t*(1-Real.sigmoid t)‖ ≤ Real.exp (-a) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg t) (sub_nonneg.mpr (Real.sigmoid_le_one t)))]
    have hh : Real.sigmoid t ≤ Real.exp t := by
      rw [Real.sigmoid_def,inv_eq_one_div,div_le_iff₀ (by positivity),mul_add,mul_one,← Real.exp_add]
      simp [le_of_lt (Real.exp_pos t)]
    calc
      _ ≤ Real.sigmoid t := by nlinarith [sq_nonneg (Real.sigmoid t)]
      _ ≤ Real.exp (-a) := hh.trans (Real.exp_le_exp.mpr ht)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sigmoid)
    (f' := fun t => Real.sigmoid t*(1-Real.sigmoid t)) (s := Set.Iic (-a))
    (fun t _ => (Real.hasDerivAt_sigmoid t).hasDerivWithinAt) hb (convex_Iic _) hy hx
  simpa [Real.norm_eq_abs] using hh

end LongTails.Proofs.SeparableLogisticBoxInverse

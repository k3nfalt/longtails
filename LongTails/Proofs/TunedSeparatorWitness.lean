import LongTails.Proofs.TunedSeparatorHorizon
import LongTails.Proofs.TunedSeparatorEmbedding
import LongTails.Proofs.TunedSeparatorGDUpper
import LongTails.Proofs.StartFrame

open LongTails.Setups.TunedSeparatorGD
open LongTails.Proofs.TunedSeparatorGeometry
open LongTails.Proofs.TunedSeparatorEmbedding
open LongTails.Proofs.TunedSeparatorHorizon
open LongTails.Proofs.TunedSeparatorDynamics
open MeasureTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TunedSeparatorWitness

lemma frozen_agrees {p : Params} (D : Data p) (η : ℝ) (t : ℕ)
    (h : ∀ j < t, ¬ Separates D ((step D η)^[j] 0)) :
    (TunedSeparatorGDUpper.step η D)^[t] 0 = (step D η)^[t] 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj => h j (by omega)),
      TunedSeparatorGDUpper.step_of_not (h t (by omega)), Function.iterate_succ_apply']
    rfl

lemma hard_zero (p : Params) (hd : 3 ≤ (p.d : ℕ)) (hn : 128 ≤ (p.n : ℕ))
    (hγ : 0 < p.γ) (hγR : 8*p.γ ≤ p.R) :
    ∃ D : Instance p, (∀ u : Point p, (∀ a : Fin 3, u (Fin.castLE hd a) = 0) → ∀ i, ⟪u, D.val i⟫ = 0) ∧
      ∀ η : ℝ, 0 < η → ∀ t : ℕ,
      (t : ℝ) ≤ p.n * (p.R/p.γ)^2 * max (1/2097152) (Real.log (p.n/32)/(16*η*p.R^2)) →
      ¬ Separates D.val ((TunedSeparatorGDUpper.step η D.val)^[t] 0) := by
  classical
  let g := p.γ/p.R
  let k := ((p.n : ℕ)-1)/2
  let r := (p.n : ℕ)-2*k
  have hk : 0 < k := by dsimp [k]; omega
  have hr : 0 < r := by dsimp [r,k]; omega
  have hr' : r ≤ 2 := by dsimp [r,k]; omega
  have hsum : k+k+r = (p.n : ℕ) := by dsimp [r,k]; omega
  have hR : 0 < p.R := by linarith
  have hg : 0 < g := div_pos hγ hR
  have hratio : g ≤ 1/8 := by dsimp [g]; rw [div_le_iff₀ hR]; linarith
  have hn' : (128 : ℝ) ≤ p.n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < p.n := by linarith
  let e : Fin 3 ↪ Fin p.d := Fin.castLEEmb hd
  let index : Groups k r ≃ Fin p.n := Fintype.equivOfCardEq (by simp [Groups]; omega)
  let D : Data p := data index (first e p.R g) (second e p.R g) (rare e p.R g)
  have hmg : margin D = p.γ := by
    rw [show margin D = p.R*g from rare_margin index hk hr e hR.le hg.le]
    dsimp [g]; field_simp
  have hrad : radius D = p.R := rare_radius index hk e hR hg.le hratio
  let m := (k : ℝ)/p.n
  let α := (r : ℝ)/p.n
  let c := m*slope g^2
  have hsum' : (k : ℝ)+k+r = p.n := by exact_mod_cast hsum
  have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr'
  have hm : 1/3 ≤ m := by dsimp [m]; rw [le_div_iff₀ hn₀]; linarith
  have hα : 0 < α := div_pos (by exact_mod_cast hr) hn₀
  have hα' : α ≤ 1/64 := by dsimp [α]; rw [div_le_iff₀ hn₀]; linarith
  have hαn : α * p.n ≤ 2 := by simpa [α,hn₀.ne'] using hr2
  have hs := slope_sq hg.le hratio
  have hs' : (3:ℝ)/16 ≤ slope g^2 := by nlinarith [pow_le_pow_left₀ hg.le hratio 2]
  have hc : 1/16 ≤ c := by
    dsimp [c]
    nlinarith [mul_le_mul hm hs' (by norm_num : (0:ℝ) ≤ 3/16) (by linarith : 0 ≤ m)]
  have hc' : c ≠ 0 := by linarith
  have invg : (p.R/p.γ)^2 * g^2 = 1 := by dsimp [g]; field_simp
  refine ⟨⟨D,hmg,hrad⟩, ?_, ?_⟩
  · intro u hu i
    have he (x y z : ℝ) : ⟪u, embed e x y z⟫ = 0 := by
      simp [embed, inner_add_right, EuclideanSpace.inner_single_right, e, hu]
    change ⟪u, row (first e p.R g) (second e p.R g) (rare e p.R g) (index.symm i)⟫ = 0
    rcases index.symm i with _ | _ | _ <;> simp only [row, Sum.elim_inl, Sum.elim_inr, first, second, rare, he]
  intro η hη t ht
  let s := η*p.R^2
  have hs₀ : 0 < s := mul_pos hη (sq_pos_of_pos hR)
  have hmiss (j : ℕ) (hj : j ≤ t) : ¬ Separates D ((step D η)^[j] 0) := by
    have hcost := (Nat.cast_le.mpr hj : (j : ℝ) ≤ t).trans ht
    have hg' : (j : ℝ)*α*g^2 ≤ 1/1048576 ∨ 8*s*g^2*α*j ≤ Real.log (1/(16*α)) := by
      have hng : 0 ≤ (p.n : ℝ)*(p.R/p.γ)^2 := by positivity
      rw [mul_max_of_nonneg _ _ hng] at hcost
      have trans (X : ℝ) (hX : 0 ≤ X) (h : (j : ℝ) ≤ p.n*(p.R/p.γ)^2*X) :
          (j : ℝ)*α*g^2 ≤ 2*X := by
        calc
          _ ≤ (p.n*(p.R/p.γ)^2*X)*α*g^2 := by gcongr
          _ = (α*p.n)*X := by linear_combination α*p.n*X*invg
          _ ≤ 2*X := mul_le_mul_of_nonneg_right hαn hX
      rcases le_max_iff.mp hcost with h|h
      · left
        convert trans (1/2097152) (by norm_num) h using 1
        norm_num
      · right
        have hL := Real.log_nonneg (show 1 ≤ (p.n : ℝ)/32 by linarith)
        have hlog : Real.log (p.n/32) ≤ Real.log (1/(16*α)) := by
          apply Real.log_le_log (by positivity)
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hg' := trans (Real.log (p.n/32)/(16*s)) (by positivity) (by simpa [s,mul_assoc] using h)
        have HH := mul_le_mul_of_nonneg_left hg' (show 0 ≤ 8*s by positivity)
        have ee : 8*s*(2*(Real.log (p.n/32)/(16*s))) = Real.log (p.n/32) := by field_simp; ring
        rw [ee] at HH
        linarith
    have fail := fails hc (by linarith : 1/4 ≤ m) hα hα' hs₀ j hg'
    intro sep
    change Separates (data index _ _ _) ((step (data index _ _ _) η)^[j] 0) at sep
    rw [path_eq index e p.R g η j hc'] at sep
    have hz := sep (index (.inr (.inr ⟨0,hr⟩)))
    rw [data_at] at hz
    change 0 < ⟪weights e p.R g m η (path g c m α s j), rare e p.R g⟫ at hz
    rw [(scores e p.R g m η (path g c m α s j) hc').2.2] at hz
    exact fail.not_gt hz
  change ¬ Separates D ((TunedSeparatorGDUpper.step η D)^[t] 0)
  rw [frozen_agrees D η t (fun j hj => hmiss j hj.le)]
  exact hmiss t le_rfl

lemma rotate_step {p : Params} (ρ : Point p ≃ₗᵢ[ℝ] Point p) (z : Data p) (η : ℝ) (w : Point p) :
    TunedSeparatorGDUpper.step η (fun i => ρ.symm (z i)) (ρ.symm w) =
      ρ.symm (TunedSeparatorGDUpper.step η z w) := by
  have hs : Separates (fun i => ρ.symm (z i)) (ρ.symm w) ↔ Separates z w := by
    simp only [Separates, LinearIsometryEquiv.inner_map_map]
  by_cases h : Separates z w
  · rw [TunedSeparatorGDUpper.step_of_separates (hs.mpr h), TunedSeparatorGDUpper.step_of_separates h]
  · rw [TunedSeparatorGDUpper.step_of_not (mt hs.mp h), TunedSeparatorGDUpper.step_of_not h]
    simp [gradient, LinearIsometryEquiv.inner_map_map, map_sum, map_smul]

lemma shift_step {p : Params} (u : Point p) (z : Data p) (hu : ∀ i, ⟪u, z i⟫ = 0) (η : ℝ)
    (w : Point p) :
    TunedSeparatorGDUpper.step η z (u + w) = u + TunedSeparatorGDUpper.step η z w := by
  have hi (i : Fin p.n) : ⟪u + w, z i⟫ = ⟪w, z i⟫ := by rw [inner_add_left, hu, zero_add]
  have hs : Separates z (u + w) ↔ Separates z w := by simp only [Separates, hi]
  by_cases h : Separates z w
  · rw [TunedSeparatorGDUpper.step_of_separates (hs.mpr h), TunedSeparatorGDUpper.step_of_separates h]
  · rw [TunedSeparatorGDUpper.step_of_not (mt hs.mp h), TunedSeparatorGDUpper.step_of_not h]
    simp only [gradient, hi]
    abel

lemma rotate_iterate {p : Params} (ρ : Point p ≃ₗᵢ[ℝ] Point p) (z : Data p) (η : ℝ) (t : ℕ)
    (w : Point p) :
    (TunedSeparatorGDUpper.step η (fun i => ρ.symm (z i)))^[t] (ρ.symm w) =
      ρ.symm ((TunedSeparatorGDUpper.step η z)^[t] w) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rotate_step]

lemma shift_iterate {p : Params} (u : Point p) (z : Data p) (hu : ∀ i, ⟪u, z i⟫ = 0) (η : ℝ)
    (t : ℕ) (w : Point p) :
    (TunedSeparatorGDUpper.step η z)^[t] (u + w) = u + (TunedSeparatorGDUpper.step η z)^[t] w := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, shift_step u z hu]

lemma margin_rotate {p : Params} (ρ : Point p ≃ₗᵢ[ℝ] Point p) (z : Data p) :
    margin (fun i => ρ.symm (z i)) = margin z := by
  let E : {u : Point p // ‖u‖ = 1} ≃ {u : Point p // ‖u‖ = 1} :=
    Equiv.subtypeEquiv ρ.symm.toEquiv (fun u => by simp)
  have h : (fun u : {u : Point p // ‖u‖ = 1} => ⨅ i, ⟪u.val, z i⟫) =
      fun u => ⨅ i, ⟪(E u).val, ρ.symm (z i)⟫ := by
    funext u
    show _ = ⨅ i, ⟪ρ.symm u.val, ρ.symm (z i)⟫
    simp only [LinearIsometryEquiv.inner_map_map]
  unfold margin
  rw [h, E.iSup_comp (g := fun u => ⨅ i, ⟪u.val, ρ.symm (z i)⟫)]

lemma radius_rotate {p : Params} (ρ : Point p ≃ₗᵢ[ℝ] Point p) (z : Data p) :
    radius (fun i => ρ.symm (z i)) = radius z := by
  simp [radius]

lemma hard_instance (p : Params) (hd : 3 ≤ (p.d : ℕ)) (hn : 128 ≤ (p.n : ℕ))
    (hγ : 0 < p.γ) (hγR : 8*p.γ ≤ p.R) (w₀ : Point p) (hw : 3 < (p.d : ℕ) ∨ w₀ = 0) :
    ∃ D : Instance p, ∀ η : ℝ, 0 < η → ∀ t : ℕ,
      (t : ℝ) ≤ p.n * (p.R/p.γ)^2 * max (1/2097152) (Real.log (p.n/32)/(16*η*p.R^2)) →
      ¬ Separates D.val ((TunedSeparatorGDUpper.step η D.val)^[t] w₀) := by
  obtain ⟨D₀, hsupp, hD₀⟩ := hard_zero p hd hn hγ hγR
  obtain ⟨ρ, hρ⟩ := StartFrame.frame hd w₀ hw
  have horth := hsupp (ρ w₀) hρ
  refine ⟨⟨fun i => ρ.symm (D₀.val i), (margin_rotate ρ D₀.val).trans D₀.2.1,
    (radius_rotate ρ D₀.val).trans D₀.2.2⟩, fun η hη t ht hsep => hD₀ η hη t ht fun i => ?_⟩
  have hw₀ : w₀ = ρ.symm (ρ w₀ + 0) := by simp
  have h := hsep i
  change 0 < ⟪(TunedSeparatorGDUpper.step η (fun i => ρ.symm (D₀.val i)))^[t] w₀, ρ.symm (D₀.val i)⟫ at h
  rw [hw₀, rotate_iterate, shift_iterate _ _ horth, LinearIsometryEquiv.inner_map_map, inner_add_left,
    horth, zero_add] at h
  exact h

noncomputable def exactOracle {p : Params} (D : Data p) : OracleTemplate.Oracle (Point p) (Point p × Bool) where
  answer _ q _ := answer D q.2

lemma fails_constant {p : Params} {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (D : Data p) (out : Ω → Point p) (w : Point p) (hw : ∀ ω, out ω = w)
    (hn : ¬ Separates D w) : ¬ ∀ᵐ ω ∂(P : Measure Ω), Separates D (out ω) := by
  intro hs
  obtain ⟨ω, hω⟩ := hs.exists
  exact hn (hw ω ▸ hω)

lemma fails_execution {p : Params} (D : Instance p) (η : ℝ) (w₀ : Point p) (b : Fin 1 → ℕ)
    (hn : ¬ Separates D.val ((TunedSeparatorGDUpper.step η D.val)^[b 0] w₀)) :
    ¬ spec.successful p D (fun ω : (gd p η w₀).Seed × ((k : ℕ) → (exactOracle D.val).Seed k) =>
        OracleTemplate.execute (exactOracle D.val) (gd p η w₀) b ω.1 ω.2)
      ⟨((gd p η w₀).law : MeasureTheory.Measure _).prod ((exactOracle D.val).law : MeasureTheory.Measure _),
        inferInstance⟩ := by
  have hb : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  apply fails_constant _ D.val _ _ _ hn
  intro ω
  rw [hb]
  exact TunedSeparatorGDUpper.execute_eq D.val (exactOracle D.val) (fun _ _ _ => rfl) (b 0) w₀ ω.1 ω.2

end LongTails.Proofs.TunedSeparatorWitness

import LongTails.Proofs.TunedSeparatorHorizon
import LongTails.Proofs.TunedSeparatorEmbedding
import LongTails.Proofs.TunedSeparatorGDUpper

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

lemma hard_instance (p : Params) (hd : 3 ≤ (p.d : ℕ)) (hn : 128 ≤ (p.n : ℕ))
    (hγ : 0 < p.γ) (hγR : 8*p.γ ≤ p.R) :
    ∃ D : Instance p, ∀ η : ℝ, 0 < η → ∀ t : ℕ,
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
  have hm' : m ≤ 1/2 := by dsimp [m]; rw [div_le_iff₀ hn₀]; linarith [Nat.cast_nonneg r (α := ℝ)]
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
  refine ⟨⟨D,hmg,hrad⟩, ?_⟩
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
    have fail := fails hg hc (by linarith : 1/4 ≤ m) hm' hα hα' hs₀ j hg'
    intro sep
    change Separates (data index _ _ _) ((step (data index _ _ _) η)^[j] 0) at sep
    rw [path_eq index e p.R g η j hc'] at sep
    have hx := sep (index (.inl ⟨0,hk⟩))
    have hy := sep (index (.inr (.inl ⟨0,hk⟩)))
    have hz := sep (index (.inr (.inr ⟨0,hr⟩)))
    rw [data_at] at hx hy hz
    obtain ⟨h₁,h₂,h₃⟩ := scores e p.R g m η (path g c m α s j) hc'
    change 0 < ⟪weights e p.R g m η (path g c m α s j), first e p.R g⟫ at hx
    change 0 < ⟪weights e p.R g m η (path g c m α s j), second e p.R g⟫ at hy
    change 0 < ⟪weights e p.R g m η (path g c m α s j), rare e p.R g⟫ at hz
    rw [h₁] at hx
    rw [h₂] at hy
    rw [h₃] at hz
    rcases fail with (hh|hh)|hh
    · exact hh.not_gt hx
    · exact hh.not_gt hy
    · exact hh.not_gt hz
  change ¬ Separates D ((TunedSeparatorGDUpper.step η D)^[t] 0)
  rw [frozen_agrees D η t (fun j hj => hmiss j hj.le)]
  exact hmiss t le_rfl

noncomputable def exactOracle {p : Params} (D : Data p) : OracleTemplate.Oracle (Point p) (Point p × Bool) where
  answer _ q _ := answer D q.2

lemma fails_constant {p : Params} {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (D : Data p) (out : Ω → Point p) (w : Point p) (hw : ∀ ω, out ω = w)
    (hn : ¬ Separates D w) : ¬ ∀ᵐ ω ∂(P : Measure Ω), Separates D (out ω) := by
  intro hs
  obtain ⟨ω, hω⟩ := hs.exists
  exact hn (hw ω ▸ hω)

lemma fails_execution {p : Params} (D : Instance p) (η : ℝ) (b : Fin 1 → ℕ)
    (hn : ¬ Separates D.val ((TunedSeparatorGDUpper.step η D.val)^[b 0] 0)) :
    ¬ spec.successful p D (fun ω : (gd p η).Seed × ((k : ℕ) → (exactOracle D.val).Seed k) =>
        OracleTemplate.execute (exactOracle D.val) (gd p η) b ω.1 ω.2)
      ⟨((gd p η).law : MeasureTheory.Measure _).prod ((exactOracle D.val).law : MeasureTheory.Measure _),
        inferInstance⟩ := by
  have hb : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  apply fails_constant _ D.val _ _ _ hn
  intro ω
  rw [hb]
  exact TunedSeparatorGDUpper.execute_eq D.val (exactOracle D.val) (fun _ _ _ => rfl) (b 0) ω.1 ω.2

end LongTails.Proofs.TunedSeparatorWitness

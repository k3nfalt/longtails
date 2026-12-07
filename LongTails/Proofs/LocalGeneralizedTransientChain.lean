import LongTails.Proofs.LocalOracleHardFamily
import LongTails.Proofs.TailEntropyHardOracle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory OracleTemplate

namespace LongTails.Proofs.LocalGeneralizedTransientChain

open Setups
open LocalGeneralizedSmoothConvex (Space Reply)
open GeneralizedSmoothConvexFull (Params)
open TailEntropyParameters TailEntropyLocalizedChain TailEntropySmoothedChain
open GeneralizedSmoothChainPrefix TailEntropyChainPrefix FiniteSumNondualLowerComponents
open AdaptivePolynomialLocalization LocalOracleHardFamily

noncomputable def partialValue {d m : ℕ} (φ : ContDiffBump (0 : Space m))
    (L0 L1 ε h : ℝ) (n : ℕ) (a B : ℝ) (π : Fin m ↪ Fin d) (r : ℕ) (x : Space d) : ℝ :=
  if 4*B ≤ ‖x‖ then wall a B x - (a*B^2) * (n : ℝ)/(n+2 : ℕ)
  else value (fun y => smoothObjective φ L0 L1 ε h (truncate r (coordinateMap π y)))
    n a B (a*B^2) x

lemma exterior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : AdaptiveGeneralizedSmoothLocalization.Seed (E := E)) (n : ℕ) (a B : ℝ)
    (ha : 0 < a) (hB : 0 < B) (hrB : 2*s.r ≤ B) (hGa : s.G ≤ a*B)
    (x : E) (hx : 4*B ≤ ‖x‖) :
    value s.f n a B (a*B^2) x = wall a B x - (a*B^2)*(n:ℝ)/(n+2:ℕ) := by
  have hw : 0 < a*B^2 := by positivity
  have hh := AdaptiveLocalizationBounds.exterior_separation a B s.r s.G ‖x‖ (s.f x)
    ha hB s.r_pos.le hrB hGa (AdaptiveGeneralizedSmoothLocalization.seed_upper s x) hx
  have ht : 1 ≤ (wall a B x - s.f x)/(a*B^2) := (one_le_div hw).mpr hh
  have hramp {v : ℝ} (hv : 1 ≤ v) :
      AdaptivePolynomialHinge.ramp n v = v - (n:ℝ)/(n+2:ℕ) := by
    rcases hv.eq_or_lt with he | h
    · rw [← he]
      simp [AdaptivePolynomialHinge.ramp, AdaptivePolynomialHinge.primitive_one]
    · simp [AdaptivePolynomialHinge.ramp, not_le.mpr h, not_le.mpr (lt_trans zero_lt_one h)]
  unfold value
  rw [hramp ht]
  field_simp
  ring

lemma failure (p : Params) (hv : LocalGeneralizedSmoothConvex.spec.valid p)
    (hq : 16777216 ≤ p.L1*p.R) (N : ℕ) (hN : N+1 ≤ links p)
    (A : Algorithm (Space p.d) (Reply p.d) (Space p.d)) : Failure p N A := by
  have hp : Valid p := ⟨LocalOraclePrefix.valid_old p hv,hq⟩
  let m := N+1
  have hm : 0 < m := Nat.succ_pos _
  let B := width p
  let a := coefficient p m
  let n := degree p
  let φ := kernel p hp m hm
  let f := objective p hp m hm hN
  let z := fun π => (seed p hp m hm hN π).z
  let V := partialValue (d := p.d) φ (p.L0/4) (p.L1/4) p.ε (ratio m) n a B
  let θ := threshold (p.L1/4)
  have hB : 0 < B := width_pos p hp
  have ha : 0 < a := coefficient_pos p hp m
  have ht : 0 < θ := TailEntropyHardOracle.thresh_pos p hp
  have hε := ε_pos p hp
  have h0 := L0_pos p hp
  have h1 := L1_pos p hp
  have hred : Valid (LocalOraclePrefix.reduced p) := ⟨LocalOraclePrefix.valid_reduced p hv,hq⟩
  have dim := dimension_sufficient (LocalOraclePrefix.reduced p) hred m hm hN
  have hd : (m : ℝ) + 2*(m:ℝ)^2*((4*B)^2/θ^2) ≤ p.d/16 :=
    dim.trans (Nat.cast_div_le ..)
  apply family p N A (4*B) θ (3*p.ε) (by positivity) ht hε (by linarith) hd f V z
  · intro π x _
    change f π (z π) ≤ f π x
    rw [show f π (z π) = 0 from objective_zero p hp m hm hN π]
    exact objective_nonnegative p hp m hm hN π x
  · intro π
    exact LocalOraclePrefix.admissible p hp.1 _ _ (TailEntropyLocalizedChain.admissible p hp m hm hN π)
  · intro π ρ r h
    funext x
    dsimp [V, partialValue, value]
    rw [truncate_prefix π ρ r h x]
  · intro π r x hr hx
    dsimp only [V, partialValue]
    split_ifs with hfar
    · symm
      apply exterior (seed p hp m hm hN π) n a B ha hB (half_width p hp) _ x hfar
      change KnownGapChainWeights.peak m (p.L1/4) p.ε (ratio m) ≤ coefficient p m * width p
      rw [coefficient_tuning p hp m]
      linarith [div_nonneg (mul_nonneg h0.le hB.le) (show 0 ≤ (1000:ℝ) by norm_num)]
    · let j : Fin m := ⟨r, by dsimp [m]; omega⟩
      have hh := truncated_objective_eq φ (p.L0/4) (p.L1/4) p.ε (ratio m) (by positivity)
        (by positivity) hε (ratio_pos m hm) (ratio_le_one m hm) (kernel_le_threshold p hp m hm)
        j (coordinateMap π x) (fun i hi => hx (lt_of_not_ge hfar) i hi)
      change smoothObjective φ _ _ _ _ (truncate j.val (coordinateMap π x)) = _ at hh
      change value _ n a B (a*B^2) x = value _ n a B (a*B^2) x
      dsimp only [value]
      rw [hh]
      rfl
  · intro π x hx
    rw [show f π (z π) = 0 from objective_zero p hp m hm hN π, sub_zero]
    exact TailEntropyHardOracle.objective_near_gap p hp m hm hN π (Fin.last N) x hx
  · intro π x hx
    rw [show f π (z π) = 0 from objective_zero p hp m hm hN π, sub_zero]
    exact TailEntropyHardOracle.objective_far_gap p hp m hm hN π x hx

end LongTails.Proofs.LocalGeneralizedTransientChain

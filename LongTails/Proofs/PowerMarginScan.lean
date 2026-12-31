import LongTails.Proofs.PowerMarginMild
import LongTails.Proofs.PowerMarginCross

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginDual PowerMarginSpin.Auxiliary PowerMarginMellin

variable {p q : ℝ → ℝ} {a : E → ℝ} {s b₁ b₂ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma scan {u : E} {g : E → ℝ} (hg : Flow u a g) (hp : ∀ t, HasDerivAt p (q t) t) :
    Flow u (fun x => p (a x)) (fun x => q (a x) * g x) := by
  intro x
  obtain ⟨D,hD,hd⟩ := hg x
  refine ⟨_,(hp _).comp_hasFDerivAt x hD,?_⟩
  simp [hd]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma ridge (u v : E) (c : ℝ) : Flow u (fun x => ⟪v,x⟫+c) (fun _ => ⟪v,u⟫) :=
  ((Flow.linear u (innerSL ℝ v)).add (Flow.const u c)).eq fun _ => by simp

lemma double_scan (u v : V) {k : ℕ} (hk : k ≤ n) (t : Tape n)
    (hs : 0 < s) (hp : ∀ z, HasDerivAt p (q z) z) (hp' : Mild p) (hq : Mild q)
    {a y : E → ℝ} (h₁ : Flow (S.J v) a (fun _ => b₁))
    (h₂ : Flow (S.J v) y (fun _ => b₁)) (h₃ : Flow (Z.I u) a (fun _ => 0))
    (h₄ : Flow (Z.I u) y (fun _ => b₂)) (h₅ : Flow (Z.I u) (fun x => q (a x)) (fun _ => 0)) :
    (∫ x, F.likelihood k t x * (⟪v,Auxiliary.residual S k t x⟫ *
      (⟪u,Z.noise x⟫*(p (a x)*wave s (y x)))) ∂stdGaussian E) =
    b₁*b₂ * ∫ x, F.likelihood k t x *
      (p (a x)*bend s (y x)+q (a x)*PowerMarginMellin.slope s (y x)) ∂stdGaussian E := by
  let d := fun x => b₁*(p (a x)*PowerMarginMellin.slope s (y x)+q (a x)*wave s (y x))
  let e := fun x => b₁*b₂*(p (a x)*bend s (y x)+q (a x)*PowerMarginMellin.slope s (y x))
  have hd : Flow (S.J v) (fun x => p (a x)*wave s (y x)) d :=
    ((scan h₁ hp).mul (scan h₂ (wave_diff s))).eq fun x => by unfold d; ring
  have he : Flow (Z.I u) d e := by
    refine ((Flow.const _ b₁).mul
      (((scan h₃ hp).mul (scan h₄ (slope_diff s))).add (h₅.mul (scan h₄ (wave_diff s))))).eq ?_
    intro x; unfold e; ring
  have hP := hp'.comp h₁.cont
  have hQ := hq.comp h₁.cont
  have hW := (wave_mild hs).comp h₂.cont
  have hS := (slope_mild hs.le).comp h₂.cont
  have hB := (bend_mild hs.le).comp h₂.cont
  have hD : Mild d := (Mild.const _).mul ((hP.mul hS).add (hQ.mul hW))
  have hE : Mild e := (Mild.const _).mul ((hP.mul hB).add (hQ.mul hS))
  rw [cross Z u v hk t hd he (hP.mul hW).2 hD.lp hE.int,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => mul_left_comm _ _ _

end LongTails.Proofs.PowerMarginBand

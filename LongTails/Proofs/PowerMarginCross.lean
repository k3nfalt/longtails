import LongTails.Proofs.PowerMarginPrism

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginDensity PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginDual PowerMarginSpin.Auxiliary

variable {k : ℕ} {a d e : E → ℝ}

lemma against (S : Shelf F V) (v : V) (hk : k ≤ n) (t : Tape n)
    (ha : Flow (S.J v) a d) (hi : MemLp a 2 (stdGaussian E))
    (hd : Integrable d (stdGaussian E)) :
    (∫ x, F.likelihood k t x * (⟪v,residual S k t x⟫ * a x) ∂stdGaussian E) =
    ∫ x, F.likelihood k t x * d x ∂stdGaussian E := by
  have hq := weighted F (((S.nice k t).const_inner v).integrable_mul hi) k hk t
  have hx := weighted F (((prior S).const_inner v).integrable_mul hi) k hk t
  have hb := weighted F hd k hk t
  simp only [Pi.mul_apply] at hq hx
  have hm : Flow (S.J v) (F.likelihood k t)
      (fun x => F.likelihood k t x * ⟪v,S.row k t x⟫) := by
    intro x
    refine ⟨_,F.derivative k hk t x,?_⟩
    dsimp only
    rw [real_inner_comm (S.row k t x) v,S.compress]
    rfl
  let L := F.likelihood k t
  have he (x : E) : L x*d x + L x * ⟪v,S.row k t x⟫*a x =
      L x*d x + L x * (⟪v,S.row k t x⟫*a x) := by ring
  have ht (x : E) : ⟪S.J v,x⟫ * (L x*a x) =
      L x*(⟪v,latent S x⟫*a x) := by rw [PowerMarginDual.coord]; ring
  unfold L at he ht
  have hh := (hm.mul ha).stein (weighted F (hi.integrable (by norm_num)) k hk t)
    (by simp_rw [he]; exact hb.add hq) (by simp_rw [ht]; exact hx)
  simp_rw [he,ht] at hh
  rw [integral_add hb hq] at hh
  simp_rw [Auxiliary.residual,inner_sub_right,sub_mul,mul_sub]
  rw [integral_sub hx hq,hh,add_sub_cancel_right]

lemma cross (u v : V) (hk : k ≤ n) (t : Tape n)
    (ha : Flow (S.J v) a d) (hd : Flow (Z.I u) d e)
    (hc : ∃ C, ∀ x, |a x| ≤ C) (hi : MemLp d 2 (stdGaussian E))
    (he : Integrable e (stdGaussian E)) :
    (∫ x, F.likelihood k t x * (⟪v,residual S k t x⟫ * (⟪u,Z.noise x⟫*a x)) ∂stdGaussian E) =
    ∫ x, F.likelihood k t x * e x ∂stdGaussian E := by
  have hz : Flow (S.J v) (fun x => ⟪u,Z.noise x⟫) (fun _ => 0) := by
    simp_rw [Z.coord]
    exact (Flow.linear (S.J v) (innerSL ℝ (Z.I u))).eq fun _ => Z.perp u v
  have hg : Flow (S.J v) (fun x => ⟪u,Z.noise x⟫ * a x)
      (fun x => ⟪u,Z.noise x⟫ * d x) := (hz.mul ha).eq (fun _ => by simp)
  have hn : MemLp (fun x => ⟪u,Z.noise x⟫) 2 (stdGaussian E) := Z.finite.const_inner u
  obtain ⟨C,hC⟩ := hc
  have hm : MemLp (fun x => ⟪u,Z.noise x⟫ * a x) 2 (stdGaussian E) := by
    refine (hn.norm.const_smul C).mono (hg.cont.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Real.norm_eq_abs,abs_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self _)) (abs_nonneg _)
  rw [against S v hk t hg hm (hn.integrable_mul hi)]
  have ht := Z.tilted 0 u hk t (a:=d) (b:=e)
    (by simpa only [Auxiliary.shift,zero_smul,sub_zero] using hd) hi he
  simpa only [zero_mul,add_zero] using ht

end LongTails.Proofs.PowerMarginBand

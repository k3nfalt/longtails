import LongTails.Proofs.SeparableLogisticStableDescent
import LongTails.Proofs.SeparableLogisticEntrance

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticStable
open LongTails.Proofs.SeparableLogisticStableDescent
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticEntrance

namespace LongTails.Proofs.SeparableLogisticStableTail

lemma reciprocal_step {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ c)
    (h : y ≤ x-c*x^2) : 1/x+c ≤ 1/y := by
  have hyx : y ≤ x := by linarith [mul_nonneg hc (sq_nonneg x)]
  have hxy := mul_le_mul_of_nonneg_left hyx (mul_nonneg hc hx.le)
  field_simp
  nlinarith only [h,hxy]

lemma after {p : Params} (D : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ) (hε : 0 < p.ε)
    {w : Point p} {h : ℝ} (hp : 0 < h) (hlarge : (p.n : ℝ) ≤ h)
    (hw : h*loss D.val w ≤ 1/8) :
    let η := h/p.R^2
    let K := ⌈32*(p.R/p.γ)^2/(h*p.ε)⌉₊
    loss D.val ((step D.val η)^[K] w) ≤ p.ε := by
  let η := h/p.R^2
  let c := η*p.γ^2/32
  let K := ⌈32*(p.R/p.γ)^2/(h*p.ε)⌉₊
  let f := fun t : ℕ => loss D.val ((step D.val η)^[t] w)
  have hη : 0 < η := div_pos hp (sq_pos_of_pos hR)
  have hc : 0 < c := by dsimp [c]; positivity
  have hv (t : ℕ) : 0 < f t := loss_pos _ _
  have he : η*p.R^2 = h := by dsimp [η]; field_simp
  have hrec (t : ℕ) (ht : h*f t ≤ 1/8) : f (t+1) ≤ f t-c*(f t)^2 := by
    have hh := stable_decrease D (w := (step D.val η)^[t] w) hη hγ hR (by rwa [he]) (by rwa [he])
    simpa only [f,Function.iterate_succ_apply',c] using hh
  have hind (t : ℕ) : h*f t ≤ 1/8 ∧ 1/f 0 + t*c ≤ 1/f t := by
    induction t with
    | zero => exact ⟨hw,by simp⟩
    | succ t ih =>
      have hh := hrec t ih.1
      have hdec : f (t+1) ≤ f t := by linarith [mul_nonneg hc.le (sq_nonneg (f t))]
      refine ⟨(mul_le_mul_of_nonneg_left hdec hp.le).trans ih.1,?_⟩
      have hinv := reciprocal_step (hv t) (hv (t+1)) hc.le hh
      rw [Nat.cast_succ]; linarith [ih.2]
  have hK : 1/p.ε ≤ (K : ℝ)*c := by
    have h' := Nat.le_ceil (32*(p.R/p.γ)^2/(h*p.ε))
    calc
      _ = (32*(p.R/p.γ)^2/(h*p.ε))*c := by dsimp [c,η]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h' hc.le
  change f K ≤ p.ε
  rw [← one_div_le_one_div hε (hv K)]
  linarith [(hind K).2,one_div_pos.mpr (hv 0)]

lemma stable_horizon {p : Params} (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) :
    let h := max (p.n : ℝ) (1/Real.sqrt p.ε)
    let η := h/p.R^2
    ∃ j ≤ ⌈2144*(p.R/p.γ)^2*h⌉₊, loss D.val ((step D.val η)^[j] 0) ≤ p.ε := by
  obtain ⟨hR,_⟩ := rows_scaled D hγ
  let h := max (p.n : ℝ) (1/Real.sqrt p.ε)
  let η := h/p.R^2
  let K := ⌈32*(p.R/p.γ)^2/(h*p.ε)⌉₊
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hlarge : (p.n : ℝ) ≤ h := le_max_left _ _
  have hp := hn.trans_le hlarge
  obtain ⟨j,hj,hgood⟩ := enters D hγ h hlarge
  have htail := after D hR hγ hε hp hlarge hgood
  change loss D.val ((step D.val η)^[K] ((step D.val η)^[j] 0)) ≤ p.ε at htail
  refine ⟨K+j,?_,by simpa only [Function.iterate_add_apply] using htail⟩
  have hroot := Real.sqrt_pos.mpr hε
  have h₂ := (div_le_iff₀ hroot).mp (show 1/Real.sqrt p.ε ≤ h from le_max_right _ _)
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h₂ 2
  rw [mul_pow,Real.sq_sqrt hε.le] at hsq
  have hfrac : 32*(p.R/p.γ)^2/(h*p.ε) ≤ 32*(p.R/p.γ)^2*h := by
    rw [div_le_iff₀ (mul_pos hp hε)]
    nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (p.R/p.γ))]
  have hj' : (j : ℝ) ≤ 2112*(p.R/p.γ)^2*h :=
    (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
  rw [Nat.add_comm]
  calc
    j+K = ⌈(j : ℝ)+32*(p.R/p.γ)^2/(h*p.ε)⌉₊ := by
      dsimp only [K]; rw [add_comm (j : ℝ), Nat.ceil_add_natCast (by positivity),Nat.add_comm]
    _ ≤ _ := Nat.ceil_mono (by linarith)

end LongTails.Proofs.SeparableLogisticStableTail

import LongTails.Proofs.SeparableLogisticThermalReturn

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalReturnCharge

open SeparableLogisticTriplePair SeparableLogisticTripleScores SeparableLogisticTrajectory

lemma charge {p V s₀ s₁ s₂ w₀ w₁ w₂ W τ M : ℝ} (pp : 0<p) (pu : p≤1)
    (wn : 0≤w₀ ∧ 0≤w₁ ∧ 0≤w₂) (sum : W=w₀+w₁+w₂) (xv : V=w₀*s₀+w₁*s₁+w₂*s₂)
    (sn : 0≤s₀ ∧ 0≤s₁) (tn : 0≤τ) (mn : 0≤M)
    (low : 8*W*(s₀+s₁)≤p*V) (cut : 8*W*τ≤p*V)
    (fall : p*s₂≤p*τ+s₁+(p+1)*M) : p*V≤4*W*M := by
  have wp : 0≤W := by linarith only [sum,wn.1,wn.2.1,wn.2.2]
  have w₀u : w₀≤W := by linarith only [sum,wn.2.1,wn.2.2]
  have w₁u : w₁≤W := by linarith only [sum,wn.1,wn.2.2]
  have w₂u : w₂≤W := by linarith only [sum,wn.1,wn.2.1]
  have old : w₀*s₀+w₁*s₁≤W*(s₀+s₁) := by
    linarith only [mul_le_mul_of_nonneg_right w₀u sn.1,mul_le_mul_of_nonneg_right w₁u sn.2]
  have lim : p*τ+s₁+(p+1)*M≤τ+s₁+2*M := by
    nlinarith only [mul_le_mul_of_nonneg_right pu tn,mul_le_mul_of_nonneg_right pu mn]
  have third := (mul_le_mul_of_nonneg_left (fall.trans lim) wn.2.2).trans
    (mul_le_mul_of_nonneg_right w₂u (by positivity [sn.2] : 0≤τ+s₁+2*M))
  have scaled := mul_le_mul_of_nonneg_left old pp.le
  have init := mul_le_mul_of_nonneg_right pu (mul_nonneg wp (add_nonneg sn.1 sn.2))
  nlinarith only [xv,congrArg (fun x : ℝ => p*x) xv,third,scaled,init,low,cut,mul_nonneg wp sn.1,mul_nonneg wp mn]

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B p τ : ℝ}

lemma short_mass (z : Rows x g) (e : Fin 3≃ι) {s t : ℕ} (st : s≤t) (gp : 0≤g) (pp : 0<p)
    (corrPair : ⟪z.e (e 0),z.e (e 1)⟫= -p) (clean : ∀ i,0≤z.score B s i)
    (feas : 0≤z.score B t (e 1)) (tn : 0≤τ) (hit : z.score B t (e 2)≤τ)
    (low : 8*(∑ i,z.w i)*pairScore z e B s≤p*z.potential B s)
    (cut : 8*(∑ i,z.w i)*τ≤p*z.potential B s) :
    p*z.potential B s≤4*(∑ i,z.w i)*(mass z B s t (e 1)+mass z B s t (e 2)) := by
  have fall := SeparableLogisticThermalReturn.drift z e st gp pp corrPair feas hit
  rw [max_eq_right (clean _)] at fall
  have neg := (abs_le.mp (corr z (e 0) (e 1))).1
  rw [corrPair] at neg
  have pos (i : Fin 3) : 0≤mass z B s t (e i) :=
    mul_nonneg (sub_nonneg.mpr (coeff_mono x B _ st)) (gp.trans (z.len _).1)
  apply charge pp (by linarith only [neg]) ⟨z.wn (e 0),z.wn (e 1),z.wn (e 2)⟩
    (sum_three e _) (sum_three e _) ⟨clean (e 0),clean (e 1)⟩ tn (add_nonneg (pos 1) (pos 2)) low cut fall

end LongTails.Proofs.SeparableLogisticThermalReturnCharge

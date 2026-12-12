import LongTails.Proofs.CorruptedSharpClean

open MeasureTheory OracleTemplate
open LongTails.Setups.CorruptedSharpConvex
open LongTails.Proofs.CorruptedSharpMask LongTails.Proofs.CorruptedSharpTesting
open LongTails.Proofs.CorruptedSharpClean

namespace LongTails.Proofs.CorruptedSharpLower

noncomputable section

variable (p : Params) (A : Algorithm (Space p.d) (Space p.d) (Space p.d))

lemma masked_failure {m : ℕ} (π : Fin m ↪ Fin p.d) (hm : 8 ≤ m) (hG : 0 < p.L) (hμ : 0 < p.μ)
    (hD : 0 < p.D) (hε : 0 < p.ε) (hcond : 3*m*p.μ ≤ p.L) (hsep : 4*m*p.ε < p.L*p.D)
    (n : ℕ) (hn : 4*n ≤ m*(p.k+1)) : Failure p A n := by
  have : NeZero m := ⟨by omega⟩
  let P : ProbabilityMeasure (A.Seed × (ℕ → Unit)) :=
    ⟨(A.law : Measure _).prod (Measure.dirac (fun _ : ℕ => ())),inferInstance⟩
  let cost := fun (i : Fin m) (ω : A.Seed × (ℕ → Unit)) =>
    loss p π i (execute (oracle p π i) A (fun _ => n) ω.1 ω.2)
  obtain ⟨i,hi⟩ := finite_risk P cost hε (fun ω => by
    simpa only [Fintype.card_fin] using total_loss p π A hm hG hε hsep n hn ω.1 ω.2)
  refine ⟨_,_,admissible p π (by omega) hD.le hμ.le hG.le hcond i,?_⟩
  rintro ⟨z,hz,g,hg,hdom,hint⟩
  apply hi
  refine ⟨g,hg,?_,hint⟩
  have hmin := isMinOn_univ_iff.mp hz (p.x0+p.D • CorruptedSharpFacets.axis π i)
  rw [zero_target] at hmin
  have he := le_antisymm hmin (loss_nonneg p π hG.le i z)
  change ∀ᵐ ω ∂(P : Measure _), cost i ω - loss p π i z ≤ g ω at hdom
  simpa only [he,sub_zero] using hdom

lemma failure (hp : LongTails.Setups.HighDimensionalCorruptedSharpConvex.spec.valid p)
    (n : ℕ) (hn : n ≤ ⌊((p.L/p.μ)^2*(1+Real.log (p.μ*p.D/p.ε))+(p.L/p.μ)*p.k)/2^13⌋₊) :
    Failure p A n := by
  by_cases hclean : n ≤ ⌊(p.L/p.μ)^2*(1+Real.log (p.μ*p.D/p.ε))/4608⌋₊
  · exact clean_failure p hp n hclean A
  obtain ⟨hμ,hG,hD,hε,hεD,hd⟩ := hp
  let κ := p.L / p.μ
  let m := ⌊κ / 12⌋₊
  let X := κ^2*(1+Real.log (p.μ*p.D/p.ε))
  have hκ : 96 ≤ κ := (le_div_iff₀ hμ).mpr hG
  have hL : 0 < p.L := by linarith
  have hy : 1 ≤ p.μ*p.D/p.ε := (le_div_iff₀ hε).mpr (by linarith)
  have hl := Real.log_nonneg hy
  have hX : 0 ≤ X := mul_nonneg (sq_nonneg _) (by linarith)
  have hQ : κ ≤ p.L*p.D/p.ε := by
    have he : p.L*p.D/p.ε = κ*(p.μ*p.D/p.ε) := by dsimp [κ]; field_simp
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ κ by linarith)]
  have hm : 8 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hmub : (m:ℝ) ≤ κ/12 := Nat.floor_le (by linarith)
  have hmlb := Nat.lt_floor_add_one (κ/12)
  change κ/12 < (m:ℝ)+1 at hmlb
  have hkd : (m:ℝ) ≤ p.d := by
    have hM : 1 ≤ (1+X)^6 := one_le_pow₀ (by linarith)
    have hq : κ ≤ (p.L*p.D/p.ε)^2 := by nlinarith [sq_nonneg (p.L*p.D/p.ε-1)]
    change 2^10*(1+X)^6*(p.L*p.D/p.ε)^2 ≤ p.d at hd
    nlinarith only [hd,hq,hmub,hκ,mul_le_mul_of_nonneg_right hM (sq_nonneg (p.L*p.D/p.ε))]
  have hμκ : κ*p.μ = p.L := div_mul_cancel₀ _ hμ.ne'
  have hcond : 3*(m:ℝ)*p.μ ≤ p.L := by
    nlinarith only [mul_le_mul_of_nonneg_right hmub hμ.le,hμκ,hL]
  have hsep : 4*(m:ℝ)*p.ε < p.L*p.D := by
    have hsmall : 4*(m:ℝ) < κ := by linarith
    have h := mul_lt_mul_of_pos_right hsmall hε
    have h' := mul_le_mul_of_nonneg_left hεD (show 0 ≤ κ by linarith)
    rw [← mul_assoc,hμκ] at h'
    exact h.trans_le h'
  have hcr : X/4608 < (n:ℝ) := lt_of_not_ge (fun h => hclean (Nat.le_floor h))
  have hn' : (n:ℝ) ≤ (X+κ*p.k)/2^13 :=
    (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
  have htest : 4*n ≤ m*(p.k+1) := by
    have hκm : κ ≤ 16*(m:ℝ) := by linarith
    have h := mul_le_mul_of_nonneg_right hκm (Nat.cast_nonneg p.k : (0:ℝ) ≤ p.k)
    have hh : 4*(n:ℝ) ≤ (m:ℝ)*((p.k:ℝ)+1) := by
      nlinarith only [h,hcr,hn',(Nat.cast_nonneg n : (0:ℝ) ≤ n),(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    exact_mod_cast hh
  exact masked_failure p A (Fin.castLEEmb (by exact_mod_cast hkd)) hm hL hμ hD hε hcond hsep n htest

end

end LongTails.Proofs.CorruptedSharpLower

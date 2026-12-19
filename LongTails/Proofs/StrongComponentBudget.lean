import LongTails.Proofs.NestedComponentExecution

namespace LongTails.Proofs.StrongComponentBudget

open LongTails.Setups StrongFiniteSumHessian
open ComponentHessianAveraging StrongComponentReduction NestedComponentGeometry
open NestedComponentTuning

variable {p : Params}

noncomputable def lengthScale (p : Params) :=
  min (ComponentHessianTuning.scale (relaxed p)) ((p.d / (p.n : ℝ)^3) ^ (1 / 10 : ℝ))

open ComponentHessianFamily in
lemma dimension {n k b d : ℕ} (hn : 0 < n) (ht : 8*b ≤ n*k)
    (h : 2^17 * ((k+1 : ℕ) : ℝ) ≤ (d / (n : ℝ)^3) ^ (1 / 10 : ℝ)) :
    ∃ D : ℝ, 0 < D ∧ D + (k+1 : ℕ) ≤ d ∧
      32 * (b+1 : ℕ) * (k+1 : ℕ) * ((2 * radius n (k+1 : ℕ))^2 / (1/80 : ℝ)^2) ≤ D ∧
      k+1 ≤ d := by
  let K : ℝ := (k+1 : ℕ)
  have hk : 1 ≤ K := by simp [K]
  have hk' : 0 < K := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2^17 * ((k+1 : ℕ) : ℝ)) h 10
  rw [← Real.rpow_mul_natCast (by positivity), show (1/10:ℝ) * (↑(10:ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one, le_div_iff₀ (by positivity)] at hpow
  let D := (2:ℝ)^169 * (n:ℝ)^3 * K^10
  have hd : 2*D ≤ d := by
    change (2^17*K)^10 * (n:ℝ)^3 ≤ d at hpow
    unfold D
    linarith
  have hK : K ≤ D := by
    have h₁ := pow_le_pow_right₀ hk (by decide : 1 ≤ 10)
    have h₂ : 1 ≤ (n:ℝ)^3 := one_le_pow₀ hn'
    unfold D
    nlinarith [mul_le_mul_of_nonneg_right h₂ (pow_nonneg hk'.le 10)]
  have hkd : ((k+1 : ℕ) : ℝ) ≤ d := by change K ≤ _; linarith
  refine ⟨D, hk'.trans_le hK, show D + K ≤ d by linarith, ?_, by exact_mod_cast hkd⟩
  have hb : b+1 ≤ n*(k+1) := by rw [Nat.mul_succ]; omega
  have hb' : ((b+1 : ℕ) : ℝ) ≤ n*K := by unfold K; exact_mod_cast hb
  unfold radius
  calc
    _ ≤ 32 * (n*K) * K * ((2*(2^70*n*K^4))^2 / (1/80:ℝ)^2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb' (by norm_num)) hk'.le) (by positivity)
    _ = 2^147 * 6400 * (n:ℝ)^3 * K^10 := by ring
    _ ≤ D := by unfold D; gcongr; norm_num

lemma global_failure (hp : spec.valid p) (A : Method p.toParams) (b : Fin 1 → ℕ)
    (ht : (b 0 : ℝ) ≤ p.n * (1 + lengthScale p) / 2^22) :
    Failure p A b := by
  obtain ⟨hn,hd,hH,hm,hR,he⟩ := hp
  apply transfer hn hm A b
  have he' : 0 < (relaxed p).ε := by change 0 < p.ε + p.μ * p.R^2; positivity
  by_cases hsmall : 4*b 0 ≤ p.n
  · exact ComponentHessianInitialization.failure (p := relaxed p) hn hd hR he' (simulate p A) b hsmall
  have hs : 0 ≤ lengthScale p := by
    simp only [lengthScale, ComponentHessianTuning.scale]
    positivity
  have ht' : (b 0 : ℝ) ≤ p.n * (1 + lengthScale p / 64) / 2^16 := by
    linarith [Nat.cast_nonneg (α := ℝ) p.n]
  obtain ⟨k,hk,hT,hlen,_⟩ := ComponentHessianTuning.choose_length hn (by positivity) ht' (by omega)
  have hk' : 2^17 * ((k+1 : ℕ) : ℝ) ≤ lengthScale p := by linarith
  obtain ⟨D,hD,hdD,hsize,hkd⟩ := dimension hn hT (hk'.trans (min_le_right _ _))
  let d := p.d + 2^170 * p.n^3 * (1 + ⌈ComponentHessianTuning.scale (relaxed p)⌉₊)^12
  let u := { relaxed p with d := d }
  have hv : ConvexFiniteSumMeanSquareHessian.spec.valid u :=
    ⟨hn,hH.le,hR,he',Nat.le_add_left _ _⟩
  have hlen' : 2048 * ((k+1 : ℕ) : ℝ) ≤ ComponentHessianTuning.scale u := by
    change _ ≤ ComponentHessianTuning.scale (relaxed p)
    linarith [hk'.trans (min_le_left _ _), Nat.cast_nonneg (α := ℝ) (k+1)]
  obtain ⟨c,β,hc,hβ,hr,hh,hε⟩ := ComponentHessianTuning.parameters hv hlen'
  have hr' (π : Fin (k+1) ↪ Fin p.d) : ‖ComponentHessianGap.anchorPoint π‖ ≤ β * p.R := by
    let ρ := π.trans (Fin.castLEEmb (show p.d ≤ d from Nat.le_add_right _ _))
    have hnorm : ‖ComponentHessianGap.anchorPoint π‖ = ‖ComponentHessianGap.anchorPoint ρ‖ := by
      nlinarith [ComponentHessianGap.anchor_norm_sq π, ComponentHessianGap.anchor_norm_sq ρ,
        norm_nonneg (ComponentHessianGap.anchorPoint π), norm_nonneg (ComponentHessianGap.anchorPoint ρ)]
    rw [hnorm]
    exact hr ρ
  exact ComponentHessianExecution.failure (p := relaxed p) hn hc hβ hr' hh hε hD hdD hk hkd
    (simulate p A) b hT hsize

lemma failure (hp : spec.valid p) (A : Method p.toParams) (b : Fin 1 → ℕ)
    (ht : (b 0 : ℝ) ≤ p.n * (1 + lengthScale p +
      depth (scale p.n p.μ p.H) (min p.R (scale p.n p.μ p.H)) p.μ p.ε) / 2^24) :
    Failure p A b := by
  by_cases h : (b 0 : ℝ) ≤ p.n * (1 + lengthScale p) / 2^22
  · exact global_failure hp A b h
  obtain ⟨hn,hd,hH,hm,hR,he⟩ := hp
  by_cases hsmall : 4*b 0 ≤ p.n
  · apply transfer hn hm A b
    exact ComponentHessianInitialization.failure (p := relaxed p) hn hd hR
      (by change 0 < p.ε + p.μ * p.R^2; positivity) (simulate p A) b hsmall
  have hs : 0 ≤ lengthScale p := by
    simp only [lengthScale, ComponentHessianTuning.scale]
    positivity
  obtain ⟨hl,k,hk,hb,hk'⟩ := NestedComponentTuning.choose hn hs ht h (by omega)
  have hr : 0 < min p.R (scale p.n p.μ p.H) := by unfold scale; positivity
  exact NestedComponentExecution.local_failure hn hd hm hH hr (min_le_right _ _) (min_le_left _ _)
    A b hk hb (small_target hr (min_le_right _ _) hm he hl hk')

end LongTails.Proofs.StrongComponentBudget

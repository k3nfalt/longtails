import LongTails.Proofs.ExploratoryPrice
import LongTails.Proofs.ExploratoryEnergy

open Matrix LongTails.Setups.AdaptiveNormMixture LongTails.Algorithms.ExploratoryAcceleration
open LongTails.Proofs.BFGSMatrix LongTails.Proofs.BFGSLogPotential LongTails.Proofs.BFGSLogDet

namespace LongTails.Proofs.ExploratoryAcceleration

variable {p : Params} {f : Vec p.d → ℝ} {g : Vec p.d → Vec p.d} {U : Vec p.d}

def Range (p : Params) (T : ℕ) (m : Fin p.k → ℝ) :=
  ∀ i, 0 < m i ∧ m i ≤ p.a i + 2 * Real.sqrt (scale p.toPublic T) * Real.sqrt (p.L i)

lemma pool_cost (hp : Valid p) (h : Model p f g U) {T : ℕ} {m : Fin p.k → ℝ}
    (hm : Range p T m) (G : Vec p.d) (hW : 0 < scale p.toPublic T)
    (hl : 8 * price p ^ 2 ≤ scale p.toPublic T)
    (z : Fin p.k → Vec p.d) (hz : ∀ i, (p.H i).N (z i) ≤ p.r i) :
    G ⬝ᵥ (∑ i, z i) ≤ pool p.toPublic (scale p.toPublic T) m G + scale p.toPublic T := by
  let W := scale p.toPublic T
  let P := pool p.toPublic W m G
  let i₀ : Fin p.k := ⟨0, hp.1⟩
  have hP : 0 ≤ P := (value_nn _ _ _ _ i₀).trans (value_le hW m G i₀)
  let D := price p + 2 * Real.sqrt W
  have hd : 0 ≤ D := add_nonneg (price_nn hp) (by positivity)
  have ht (i : Fin p.k) : W * (G ⬝ᵥ z i) ≤ (factor p.toPublic i * Real.sqrt (p.L i) *
      p.r i) * (D * (P + W)) := by
    have hh : m i ≤ Real.sqrt (p.L i) * D := by
      unfold D W
      linarith [(hm i).2, a_bound hp h i]
    refine (pool_support hW (fun j => (hm j).1) G i (z i)).trans ?_
    have h1 := mul_le_mul hh (hz i) (apply_nonneg _ _)
      (mul_nonneg (Real.sqrt_nonneg _) hd)
    have h2 := mul_le_mul_of_nonneg_left h1 (factor_pos (p := p.toPublic) i).le
    change factor p.toPublic i * m i * _ * (P + W) ≤ _
    linarith [mul_le_mul_of_nonneg_right h2 (add_nonneg hP hW.le)]
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← dotProduct_sum] at h1
  have h2 : listed p * D ≤ W := by
    have hh := mul_le_mul_of_nonneg_right (listed_le hp) hd
    unfold D at *
    change 8 * price p ^ 2 ≤ W at hl
    linarith [Real.sq_sqrt hW.le, sq_nonneg (Real.sqrt W - 2 * price p)]
  apply le_of_mul_le_mul_left _ hW
  refine h1.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (add_nonneg hP hW.le)

lemma extra_cost (hp : Valid p) {T b : ℕ} {A : Mat p.d} {u : Vec p.d}
    (hA : A.PosDef) (ht : 0 < T) (hx : Tracks p f g u T b A)
    (hl : 8 * price p ^ 2 ≤ scale p.toPublic T) (hj : 8 * p.J ≤ T) (G : Vec p.d) :
    G ⬝ᵥ u ≤ charge T b A G + scale p.toPublic T := by
  have hW := scale_pos hp ht
  rcases hx with rfl | ⟨P, hP, _, _, hh⟩
  · rw [dotProduct_zero]
    exact add_nonneg (charge_nn hA _ _ _) hW.le
  let σ := scale p.toPublic T / p.R ^ 2
  have hs : 0 < σ := div_pos hW (sq_pos_of_pos hp.2.2.1)
  have hex := pow_le_pow_left₀ (show 0 ≤ extra p from Real.sqrt_nonneg _) (extra_le hp) 2
  rw [extra_sq hp] at hex
  have hB := hp.2.2.2.2.1
  have hJ := hp.2.2.2.2.2.1
  have hρ : p.ρ ≤ σ := by
    unfold σ
    rw [le_div_iff₀ (sq_pos_of_pos hp.2.2.1)]
    linarith [mul_nonneg hJ hB, sq_nonneg (price p)]
  obtain ⟨hc, hu⟩ := hh σ rfl hρ
  have hv := volume_nonneg hA (hP.smul hs.le)
  have hb : (b : ℝ) ≤ 4 * p.J := by linarith
  have ht' : (0 : ℝ) < T := by exact_mod_cast ht
  have hb' : b < T := by exact_mod_cast (show (b : ℝ) < T by linarith)
  linarith [charge_support hA hb' G u, mul_le_mul_of_nonneg_left hb hB,
    mul_nonneg hp.2.2.2.1 (sq_nonneg p.R), sq_nonneg (price p)]

lemma epoch_gap (hp : Valid p) (h : Model p f g U) {u : Vec p.d}
    {z : Fin p.k → Vec p.d} (hU : U = u + ∑ i, z i) (hz : ∀ i, (p.H i).N (z i) ≤ p.r i)
    (s : State p.toPublic) (ht : 0 < s.T) (hc : s.t = s.T)
    (hm : Range p s.T s.m) (hA : s.F.PosDef) (hx : Tracks p f g u s.T s.b s.F)
    (he : Energy p f U s) (hs : 128 * price p / Real.sqrt p.ε ≤ s.T) :
    f s.y - f U ≤ p.ε := by
  obtain ⟨h1, h2⟩ := scale_large hp hs
  have h3 := pool_cost hp h hm s.G (scale_pos hp ht) h1 z hz
  have h4 := extra_cost hp hA ht hx h1 h2 s.G
  have h5 : s.G ⬝ᵥ U ≤ potential p.toPublic s.T s.b s.m s.F s.G +
      2 * scale p.toPublic s.T := by
    rw [hU, dotProduct_add]
    unfold potential
    linarith
  have h6 : 3 * scale p.toPublic s.T ≤ mass s.t * p.ε := by
    rw [hc]
    unfold scale mass
    have hh := hp.2.1
    linarith [mul_nonneg hh.le (Nat.cast_nonneg (α := ℝ) s.T),
      mul_nonneg hh.le (sq_nonneg (s.T : ℝ))]
  have ht' : 0 < mass s.t := by rw [hc]; unfold mass; positivity
  apply le_of_mul_le_mul_left _ ht'
  unfold Energy at he
  linarith

end LongTails.Proofs.ExploratoryAcceleration

import LongTails.Proofs.ExploratoryCount

open Matrix LongTails.Setups.AdaptiveNormMixture LongTails.Algorithms.ExploratoryAcceleration
open LongTails.Proofs.BFGSMatrix LongTails.Proofs.BFGSLogPotential LongTails.Proofs.BFGSLogDet

namespace LongTails.Proofs.ExploratoryAcceleration

variable {p : Params} {f : Vec p.d → ℝ} {g : Vec p.d → Vec p.d} {U : Vec p.d}
  {u : Vec p.d} {s : State p.toPublic} {n : ℕ}

lemma reject_list (hp : Valid p) (h : Model p f g U) (hg : g 0 ≠ 0)
    (b : Bound p f g U u n s) (x y : Vec p.d) (i : Fin p.k)
    (hv : violation s (g x - g y) ((g x - g y) ⬝ᵥ (x - y)) i) :
    Bound p f g U u (n + 1) {s with m := Function.update s.m i (2 * s.m i)} := by
  have ht := Nat.zero_lt_of_lt b.ht
  have ha := a_pos h hg
  have hm : ∀ j, s.m j ≤ Function.update s.m i (2 * s.m i) j := by
    intro j
    by_cases he : j = i
    · subst j
      rw [Function.update_self]
      linarith [(b.hm i).1]
    · rw [Function.update_of_ne he]
  refine ⟨b.ht, b.hb, range_update hp h ha s b.hm ht x y i hv, b.pd, b.lower,
    b.track, ?_, ?_, b.last⟩
  · have hh := pool_shrink hp.1 (scale_pos hp ht) (fun j => (b.hm j).1) hm s.G
    have he := b.energy
    simp only [Energy, potential] at he ⊢
    linarith
  · simp only [Nat.cast_add, Nat.cast_one]
    linarith [b.count, spent_update ha b.hm i]

lemma reject_extra (hp : Valid p) (h : Model p f g U) (b : Bound p f g U u n s)
    (x y : Vec p.d) (hb : s.b < s.T)
    (hq : 4 * ((g x - g y) ⬝ᵥ (x - y)) < (g x - g y) ⬝ᵥ (s.F⁻¹ *ᵥ (g x - g y))) :
    Bound p f g U u (n + 1) {s with b := s.b + 1, F := learn s.F (g x - g y)} := by
  have hq0 : 0 < (g x - g y) ⬝ᵥ (s.F⁻¹ *ᵥ (g x - g y)) := by
    linarith [secant_nonneg h x y]
  refine ⟨b.ht, hb, b.hm, b.pd.add_posSemidef (learn_psd hq0),
    fun w => (b.lower w).trans (learn_mono hq0 w),
    tracks_learn hp h b.track b.pd b.lower x y hq, ?_, ?_, b.last⟩
  · have he := b.energy
    simp only [Energy, potential] at he ⊢
    linarith [charge_drop b.pd hb s.G _ hq0]
  · simp only [Nat.cast_add, Nat.cast_one]
    linarith [b.count]

lemma accepted (hp : Valid p) (h : Model p f g U) (b : Bound p f g U u n s)
    {z : Fin p.k → Vec p.d} (hU : U = u + ∑ i, z i) (hx : Extra p f g u)
    (hz : ∀ i, (p.H i).N (z i) ≤ p.r i) (v : Vec p.d)
    (he : Energy p f U { s with t := s.t + 1, y := trial s v, G := nextG s v }) :
    Bound p f g U u (n + 1) (accept s v) := by
  have ht := b.ht
  have ht' := Nat.zero_lt_of_lt ht
  unfold accept
  split
  · rename_i hc
    apply restart hp hx (by omega) (range_grow hp b.hm)
    · have h1 : (s.t : ℝ) + 1 = s.T := by exact_mod_cast hc
      have h2 : (s.b : ℝ) ≤ s.T := by exact_mod_cast b.hb
      push_cast
      linarith [b.count]
    intro hT
    have hh : 128 * price p / Real.sqrt p.ε ≤ s.T := by
      push_cast at hT
      rw [mul_div_assoc] at hT ⊢
      linarith
    exact epoch_gap hp h hU hz { s with t := s.t + 1, y := trial s v, G := nextG s v }
      ht' hc b.hm b.pd b.track he hh
  · refine ⟨by dsimp; omega, b.hb, b.hm, b.pd, b.lower, b.track, he, ?_, b.last⟩
    simp only [Nat.cast_add, Nat.cast_one]
    linarith [b.count]

noncomputable def step {P : Public} (G : Vec P.d → Vec P.d) (x : State P) : State P :=
  let v := G (probe x)
  update x v (G (trial x v))

lemma progress (hp : Valid p) (h : Model p f g U) (hg : g 0 ≠ 0)
    {z : Fin p.k → Vec p.d} (hU : U = u + ∑ i, z i) (hx : Extra p f g u)
    (hz : ∀ i, (p.H i).N (z i) ≤ p.r i) (b : Bound p f g U u n s) :
    Bound p f g U u (n + 1) (step g s) := by
  dsimp only [step, update]
  unfold decideTrial
  split
  · rename_i hv
    exact reject_list hp h hg b _ _ _ hv.choose_spec
  · rename_i hn
    split
    · rename_i hb
      exact reject_extra hp h b _ _ hb.1 hb.2
    · rename_i he
      apply accepted hp h b hU hx hz
      exact energy_step hp h s (scale_pos hp (Nat.zero_lt_of_lt b.ht)) (fun i => (b.hm i).1)
        b.pd b.energy _ _ rfl rfl rfl rfl hn he

lemma accuracy (hp : Valid p) (h : Model p f g U) (hg : g 0 ≠ 0) (n : ℕ)
    (hn : 1024 * price p / Real.sqrt p.ε + 2 * corrections p ≤ n) :
    f ((step g)^[n] (initial p.toPublic (g 0))).output - f U ≤ p.ε := by
  obtain ⟨u, z, hU, hx, hz⟩ := h.split
  have hb (j : ℕ) : Bound p f g U u j ((step g)^[j] (initial p.toPublic (g 0))) := by
    induction j with
    | zero => exact init_bound hp h hg hx
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact progress hp h hg hU hx hz ih
  have b := hb n
  generalize (step g)^[n] (initial p.toPublic (g 0)) = s at b ⊢
  apply b.last
  by_contra! ht
  have h1 := spent_bound hp (a_pos h hg) b.hm ht
  have h2 : (s.t : ℝ) < s.T := by exact_mod_cast b.ht
  have h3 : (s.b : ℝ) ≤ s.T := by exact_mod_cast b.hb
  rw [mul_div_assoc] at ht hn
  linarith [b.count]

end LongTails.Proofs.ExploratoryAcceleration

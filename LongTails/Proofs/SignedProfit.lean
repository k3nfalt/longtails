import LongTails.Proofs.SignedMenu

noncomputable section

open Real LongTails.Proofs.SignedGate LongTails.Proofs.SignedPower
open LongTails.Proofs.SignedPair LongTails.Proofs.SignedWindow

namespace LongTails.Proofs.SignedMenu

lemma exp_two (n : ℕ) : (2:ℝ)^n ≤ exp n := by
  rw [← mul_one (n:ℝ), exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _

lemma fast_profit {x : ℝ} (hx : 0 ≤ x) :
    exp (4-x/1000) ≤ 1 / (2 * (choices:ℝ)) * A^2 := by
  have he : exp 4 ≤ (3:ℝ)^4 := by
    rw [show (4:ℝ) = (4:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
  exact (exp_le_exp.mpr (by linarith : 4-x/1000 ≤ (4:ℝ))).trans
    (he.trans (by norm_num [choices,A]))

lemma expenses {x k : ℝ} (hx : 1000000 ≤ x) (hk : k ≤ 103*x) (hp : 0 ≤ k) :
    exp (4-x/1000) * (200000*k^8) ≤ 1 := by
  have hu : 200000 ≤ exp 20 := by
    have := exp_two 20
    norm_num at this
    linarith
  have he : 10300000 ≤ exp 30 := by
    have := exp_two 30
    norm_num at this
    linarith
  have ha : k ≤ exp (30+x/100000) := by
    rw [exp_add]
    refine hk.trans ?_
    have hb : x/100000 ≤ exp (x/100000) := by linarith [add_one_le_exp (x/100000)]
    exact (show 103*x = 10300000*(x/100000) by ring).le.trans
      (mul_le_mul he hb (by linarith) (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hu (pow_le_pow_left₀ hp ha 8)
    (by positivity) (exp_pos _).le) (exp_pos (4-x/1000)).le).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_one_iff]
  push_cast
  linarith

lemma slow_profit {x : ℝ} (hx : 1000000 ≤ x) (i : ℕ) (hk : (i:ℝ)+2 ≤ 103*x) :
    exp (4-x/1000) ≤ ticket i / (2 * slots (i+2)) * (factor (i+2))^2 := by
  let k := (i:ℝ) + 2
  have hk1 : 1 ≤ k := by unfold k; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hk0 : 0 < k := by linarith
  rw [ticket_eq, slots, factor]
  push_cast
  change _ ≤ 1/(((i:ℝ)+1)*k) / (2*(40*k^2+1)) * (1/(40*k^2))^2
  have hs : (i:ℝ) + 1 ≤ k := by unfold k; linarith
  have ht : 40*k^2+1 ≤ 41*k^2 := by nlinarith
  have hb : ((i:ℝ)+1)*k*(2*(40*k^2+1))*(40*k^2)^2 ≤ 200000*k^8 := by
    calc
      _ ≤ k*k*(2*(41*k^2))*(40*k^2)^2 := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ k^8 by positivity]
  have hu := (mul_le_mul_of_nonneg_left hb (exp_pos (4-x/1000)).le).trans
    (expenses hx hk hk0.le)
  generalize exp (4-x/1000) = e at hu ⊢
  field_simp
  linarith

lemma pick (s : Supply) {t : ℝ} (ht : 0 < t) (m : ℕ)
    (b : Block) (hb : fits t b) (hu : price t s.ζ b ≤ 241*m) :
    ∃ i : Options m, (stage s ht i).d.sends b.gap b.jump ∧
      exp (4 - price t s.ζ b/1000) ≤ prob i * (stage s ht i).d.gain^2 := by
  have hp := price_nn (b := b) s.hz (t := t)
  rcases le_or_gt (price t s.ζ b) A with h|h
  · obtain ⟨j,hj⟩ := good_sends s ht hb h
    exact ⟨.inl j,hj,fast_profit hp⟩
  let i := ⌈100*price t s.ζ b⌉₊
  have hs : 100*price t s.ζ b ≤ (i:ℝ) := Nat.le_ceil _
  have hs' : (i:ℝ) < 100*price t s.ζ b + 1 := Nat.ceil_lt_add_one (by positivity)
  have hi : i < tickets m := by
    unfold tickets
    exact_mod_cast (show (i:ℝ) < 24100*m + 1 by linarith)
  have hk : 2 ≤ i+2 := by omega
  have hh := sq_pos_of_pos ht
  have hv : 100 * SignedRelay.variation b.gap ≤ ((i+2:ℕ):ℝ)*t^2 := by
    rw [← div_le_iff₀ hh, mul_div_assoc]
    push_cast
    linarith [(SignedNormalize.invoice ht s.hz hb).1]
  obtain ⟨j,hj⟩ := clock_sends hh hk b.gap b.jump hv hb.2
  unfold A at h
  exact ⟨.inr ⟨⟨i,hi⟩,j⟩,hj,slow_profit h.le i (by linarith)⟩

end LongTails.Proofs.SignedMenu

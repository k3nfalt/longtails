import LongTails.Proofs.SignedWords

noncomputable section

open Real LongTails.Proofs.SignedGate LongTails.Proofs.SignedPower
open LongTails.Proofs.SignedPair LongTails.Proofs.SignedWindow LongTails.Proofs.SignedMenu
open LongTails.Proofs.SignedRelay LongTails.Proofs.SignedMellin
open LongTails.Proofs.SignedWords

namespace LongTails.Proofs.SignedOpen

variable {m k : ℕ} {t : ℝ}

def score (s : Supply) (ht : 0 < t) (hk : 2 ≤ k) (m : ℕ) (h : List ℝ) :=
  ∑ j : Fin (slots k), (1/(slots k : ℝ)) * payout s ht (1/k) m (slow ht hk j) h

lemma score_nn (s : Supply) (ht : 0 < t) (hk : 2 ≤ k) (m : ℕ) (h : List ℝ) :
    0 ≤ score s ht hk m h := by
  have hp : 0 < k := by omega
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (payout_nn _ _ (by positivity) _ _ _)

lemma score_budget (s : Supply) (ht : 0 < t) (hk : 2 ≤ k) (m : ℕ)
    (hc : (m+(1:ℝ)) * (1/t^2 * overhead (L s) (M s)) + (1/k:ℝ)*33 ≤ 1) :
    provides (score s ht hk m) 1 := by
  have hp : 0 < k := by omega
  have hn : (0:ℝ) < slots k := by unfold slots; positivity
  refine provides.mix (fun _ : Fin (slots k) => (1:ℝ)/slots k)
    (fun _ => by positivity) ?_ (fun j => payout s ht (1/k) m (slow ht hk j))
    (fun j => payout_budget s ht (by positivity) _ _ (slow_ok s ht hk j) hc)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']

lemma bonus (hk : 2 ≤ k) (h : 200000*(k:ℝ)^7 ≤ exp (3*m)) :
    1 ≤ (1 : ℝ)/slots k * (exp (3*m) * (factor k^2 * ((1/k:ℝ)/2))) := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : (0:ℝ) < k := by linarith
  have hs : (0:ℝ) < slots k := by unfold slots; positivity
  have hh : (slots k : ℝ) ≤ 41*(k:ℝ)^2 := by unfold slots; push_cast; nlinarith
  have hu := mul_le_mul_of_nonneg_right hh (show 0 ≤ (k:ℝ)^5 by positivity)
  unfold factor
  field_simp
  linarith [show 0 ≤ (k:ℝ)^7 by positivity]

lemma wins (s : Supply) (ht : 1 ≤ t) (hk : 2 ≤ k) (hm : 0 < m)
    (h : List ℝ) (hv : 100*variation h ≤ k) (hr : rich (3/5) (1/20) s.ζ m t h)
    (he : 200000*(k:ℝ)^7 ≤ exp (3*m)) :
    1 ≤ score s (zero_lt_one.trans_le ht) hk m h := by
  have ht0 : 0 < t := by linarith
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  obtain ⟨pre,a,bs,suf,hh,ha,hb,hl,hu⟩ := choose_window s.hz hm h hr
  have hv' : variation h = variation pre + (|a| + (variation (bs.flatMap trace) + variation suf)) := by
    simp [hh, variation]
  have hp : 100*variation pre ≤ k*t^2 := by
    have hu := le_mul_of_one_le_right hk'.le (show 1 ≤ t^2 from one_le_pow₀ ht)
    linarith [abs_nonneg a, variation_nonneg (bs.flatMap trace), variation_nonneg suf]
  obtain ⟨j,hj⟩ := clock_sends (sq_pos_of_pos ht0) hk pre a hp ha
  have hs : paid (1/(k:ℝ)) suf := by
    unfold paid
    field_simp
    linarith [variation_nonneg pre, abs_nonneg a, variation_nonneg (bs.flatMap trace)]
  have hw := payout_wins s ht0 (by positivity : 0 < (1:ℝ)/k) m (slow ht0 hk j)
    pre a hj bs hb hl hu suf hs
  rw [← hh] at hw
  have hx := (bonus hk he).trans (mul_le_mul_of_nonneg_left hw
    (by positivity : (0:ℝ) ≤ 1/slots k))
  exact hx.trans (Finset.single_le_sum (f := fun i =>
    (1:ℝ)/slots k * payout s ht0 (1/k) m (slow ht0 hk i) h)
    (fun i _ => mul_nonneg (by positivity) (payout_nn _ _ (by positivity) _ _ _))
    (Finset.mem_univ j))

end LongTails.Proofs.SignedOpen

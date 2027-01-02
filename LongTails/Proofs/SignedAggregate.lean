import LongTails.Proofs.SignedScalar
import LongTails.Proofs.SignedMoment
import LongTails.Proofs.SignedOpen

noncomputable section

open LongTails.Proofs.SignedGate LongTails.Proofs.SignedPower
open LongTails.Proofs.SignedRates LongTails.Proofs.SignedMellin
open LongTails.Proofs.SignedMoment LongTails.Proofs.SignedTests
open LongTails.Proofs.SignedRelay

namespace LongTails.Proofs.SignedAggregate

variable {s : Supply} {k n : ℕ}

def layer (s : Supply) (n : ℕ) (hk : 1 ≤ k) (i : ℕ) (h : List ℝ) :=
  payment (2*n+1) (width k i) h +
  SignedOpen.score s (zero_lt_one.trans_le (width_ge hk i)) (opening_min k) (duration k) h

lemma layer_nn (s : Supply) (n : ℕ) (hk : 1 ≤ k) (i : ℕ) (h : List ℝ) :
    0 ≤ layer s n hk i h := by
  apply add_nonneg _ (SignedOpen.score_nn _ _ _ _ _)
  have ht := zero_lt_one.trans_le (width_ge hk i)
  unfold payment
  split_ifs
  · exact div_nonneg (energy_nn ht h) ht.le
  · exact le_rfl

def bundle (s : Supply) (n : ℕ) (hk : 1 ≤ k) (h : List ℝ) :=
  upper (n+1) h + lower (k^2) (top k) h + ∑ i ∈ Finset.range k, layer s n hk i h

lemma bundle_budget (hk : cut s ≤ k) (n : ℕ) :
    provides (bundle s n (kpos hk)) (price n k) := by
  have hp := kpos hk
  have h1 := upper_budget (m:=n+1) (by omega)
  have h2 := lower_budget (m:=k^2) (by positivity) (T_ge hp)
  have hi (i : ℕ) (hi : i ∈ Finset.range k) : provides (layer s n hp i) (8*top k+1) := by
    have hu := width_ge hp i
    have hx := band_provides hu (2*n+1)
    have hy := SignedOpen.score_budget s (zero_lt_one.trans_le hu) (opening_min k)
      (duration k) (smooth_budget hk i)
    exact (hx.add hy).relax (by linarith [width_le k (Finset.mem_range.mp hi).le]) fun _ => le_rfl
  have hs := provides.sum (Finset.range k) _ (fun _ => 8*top k + 1) hi
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  exact (h1.add h2).add hs

lemma sqrt_bound (h : List ℝ) (hv : variation h ≤ limit k) : ∀ u ∈ h, √u ≤ limit k := by
  have hh (u : ℝ) (hu : u ∈ h) : |u| ≤ variation h := by
    clear hv
    induction h with
    | nil => simp at hu
    | cons t ts ih =>
      change _ ≤ |t| + variation ts
      rcases List.mem_cons.mp hu with rfl|hs
      · exact le_add_of_nonneg_right (variation_nonneg ts)
      · exact (ih hs).trans (le_add_of_nonneg_left (abs_nonneg _))
  intro u hu
  have hp := one_limit k
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [le_abs_self u, hh u hu]⟩

lemma bundle_wins (hk : cut s ≤ k) (hn : (n:ℝ) ≤ base s^k)
    (h : List ℝ) (hl : h.length = n) : 1 ≤ bundle s n (kpos hk) h := by
  have hp := kpos hk
  have h1 : 0 ≤ upper (n+1) h := grid_nonneg _ _ _ _
  have h2 : 0 ≤ lower (k^2) (top k) h := grid_nonneg _ _ _ _
  have hs : 0 ≤ ∑ i ∈ Finset.range k, layer s n hp i h :=
    Finset.sum_nonneg fun i _ => layer_nn _ _ _ _ _
  by_contra! hfail
  unfold bundle at hfail
  have hv := (upper_pass h (by omega : h.length < n+1)
    (by linarith : upper (n+1) h ≤ 1)).trans (coarse_limit hp hn)
  have he (i : ℕ) (hi : i < k) : layer s n hp i h < 1 := by
    have hx := Finset.single_le_sum (f := fun i => layer s n hp i h)
      (fun j _ => layer_nn _ _ _ _ _) (Finset.mem_range.mpr hi)
    linarith
  have ht : 0 < top k := zero_lt_one.trans_le (T_ge hp)
  have hv' := lower_pass (m:=k^2) (by positivity) ht h
    (by linarith : lower (k^2) (top k) h ≤ 1)
  have hu : (60/s.ζ + 3*duration k) * top k ≤ SignedGrid.volume (top k) h :=
    (mul_le_mul_of_nonneg_right (large_volume hk) ht.le).trans hv'
  have hb (i : ℕ) (hi : i < k) : energy (width k i) h ≤ width k i := by
    have ht' := zero_lt_one.trans_le (width_ge hp i)
    have hh := he i hi
    rw [layer, payment, ite_eq_left (by omega : 2*h.length < 2*n+1)] at hh
    have hx := SignedOpen.score_nn s ht' (opening_min k) (duration k) h
    exact (div_le_one ht').mp (by linarith)
  have hl' : (h.length:ℝ) ≤ base s^k := by rwa [hl]
  obtain ⟨i,hi,hr⟩ := SignedMellin.select (k:=k)
    (by exact_mod_cast hp : (1:ℝ) ≤ k) (one_limit k) s.hz (z1 s)
    (Nat.cast_nonneg (duration k)) h (sqrt_bound h hv) (initial_estimate hk hl') hb hu
  have hw := SignedOpen.wins s (width_ge hp i) (opening_min k)
    (show 0 < duration k by unfold duration; omega) h (by linarith [opening_eq k]) hr (ample hp)
  have hx := he i hi
  rw [layer, payment, ite_eq_left (by omega : 2*h.length < 2*n+1)] at hx
  have ht' := zero_lt_one.trans_le (width_ge hp i)
  linarith [div_nonneg (energy_nn ht' h) ht'.le]

end LongTails.Proofs.SignedAggregate

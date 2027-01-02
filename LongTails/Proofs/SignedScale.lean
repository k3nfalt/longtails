import LongTails.Proofs.SignedLoad
import LongTails.Proofs.SignedBand

noncomputable section

open Real LongTails.Proofs.SignedGrid

namespace LongTails.Proofs.SignedMellin

lemma bill_nonneg (t : ℝ) (h : List ℝ) : 0 ≤ bill t h :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact (fee_range _ _).1

lemma count_nonneg (t : ℝ) (h : List ℝ) : 0 ≤ count t h :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    unfold mark
    split <;> norm_num

lemma pot_nonneg {t : ℝ} (ht : 0 < t) (h : List ℝ) : 0 ≤ potential t h :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact pos ht (sqrt_nonneg _)

lemma pot_change {α t : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (ht : 0 < t) (h : List ℝ) :
    2 * potential t h ≤ potential (2*t) h + 12 * t * load α t h := by
  induction h with
  | nil => simp [potential, load]
  | cons u us ih =>
    have hl := change_F ha ha' ht u
    simp only [potential, load, List.map_cons, List.sum_cons] at *
    linarith

def profile (α δ t : ℝ) (h : List ℝ) : ℝ :=
  potential t h / t + δ * load α t h

structure Scaling (α γ ζ δ w : ℝ) : Prop where
  α0 : 0 ≤ α
  α1 : α ≤ 1
  γ0 : 0 < γ
  ζ0 : 0 < ζ
  δ0 : 0 < δ
  δζ : 15 * δ ≤ ζ
  w2 : 2 < w
  w3 : w ≤ 3
  spend : 6 * (w - 2) ≤ γ * δ
  reserve : w * (4^α)⁻¹ + 2 * γ ≤ 1

def rich (α γ ζ m t : ℝ) (h : List ℝ) : Prop :=
  m + γ / 3 * load α t h + bill t h / ζ < count t h

variable {α γ ζ δ w t : ℝ}

lemma band_charge (s : Scaling α γ ζ δ w) (ht : 0 < t) (h : List ℝ)
    (he : energy t h ≤ t) :
    w * (potential (2*t) h / (2*t)) + bill t h / 5 ≤
    potential t h / t + 2 + γ * δ * load α t h := by
  have hb := (band ht h).trans he
  have hc := pot_change s.α0 s.α1 ht h
  have hl := (load_bounds α t h).1
  have hp := sub_nonneg.mpr s.w2.le
  have hi := mul_le_mul_of_nonneg_right s.spend (mul_nonneg ht.le hl)
  field_simp
  linarith [mul_nonneg ht.le (mul_nonneg hp (bill_nonneg t h)),
    mul_le_mul_of_nonneg_left hb hp, mul_le_mul_of_nonneg_left hc hp,
    mul_le_mul_of_nonneg_right s.w3 ht.le]

lemma flow (s : Scaling α γ ζ δ w) (ht : 0 < t) (h : List ℝ)
    {m : ℝ} (he : energy t h ≤ t) (hc : ¬rich α γ ζ m t h) :
    w * profile α δ (2*t) h ≤ profile α δ t h + (2 + 3*δ*m) := by
  have hw : 0 ≤ w := by linarith [s.w2]
  have hd := s.δ0.le
  have hs := mul_le_mul_of_nonneg_left (decay s.α0 ht h) (mul_nonneg hw hd)
  have hc' := le_of_not_gt hc
  have hn := mul_le_mul_of_nonneg_left hc' (show 0 ≤ 3*δ by positivity)
  have hr := mul_le_mul_of_nonneg_right s.reserve (mul_nonneg hd (load_bounds α t h).1)
  have hu := mul_le_mul_of_nonneg_right s.w3 (mul_nonneg hd (count_nonneg t h))
  have hk : 3*δ*(bill t h / ζ) ≤ bill t h / 5 := by
    have hz := s.ζ0
    field_simp
    linarith [mul_le_mul_of_nonneg_right s.δζ (bill_nonneg t h)]
  unfold profile
  linarith [band_charge s ht h he]

lemma flow_iter (s : Scaling α γ ζ δ w) (ht : 0 < t) (h : List ℝ) {m : ℝ}
    (hm : 0 ≤ m) (k : ℕ)
    (hf : ∀ i < k, energy (t * 2^i) h ≤ t * 2^i ∧ ¬rich α γ ζ m (t*2^i) h) :
    profile α δ (t*2^k) h ≤ profile α δ t h / w^k + (2 + 3*δ*m) := by
  have hw := s.w2
  have hw0 : 0 < w := by linarith
  have hd := s.δ0
  have hb : 0 ≤ 2 + 3*δ*m := by positivity
  induction k with
  | zero => simpa using le_add_of_nonneg_right (a := profile α δ t h) hb
  | succ k ih =>
    have hs := hf k (Nat.lt_succ_self _)
    have hu := flow s (show 0 < t * 2^k by positivity) h hs.1 hs.2
    specialize ih fun i hi => hf i (Nat.lt_succ_of_lt hi)
    rw [pow_succ 2, ← mul_assoc, mul_comm _ (2:ℝ), pow_succ w, ← div_div]
    apply le_of_mul_le_mul_left _ hw0
    rw [mul_add w, mul_div_cancel₀ _ hw0.ne']
    linarith [mul_le_mul_of_nonneg_right hw.le hb]

end LongTails.Proofs.SignedMellin

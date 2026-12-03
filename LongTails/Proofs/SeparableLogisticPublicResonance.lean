import LongTails.Proofs.SeparableLogisticPublicRotation
import Mathlib.NumberTheory.Real.Irrational

open LongTails.Proofs.SeparableLogisticPublicRotation

namespace LongTails.Proofs.SeparableLogisticPublicResonance

def resonant (θ : ℝ) : Prop := ∃ k : ℕ, ∃ m : ℤ, ((k:ℝ)+1)*θ = m+1/2

lemma both_in_interval {a b : ℝ} (h : a < b) :
    (∃ θ ∈ Set.Ioo a b, resonant θ) ∧ (∃ θ ∈ Set.Ioo a b, ¬ resonant θ) := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  let d : ℝ := (n:ℝ)+1
  have hd : 0 < d := by dsimp [d]; positivity
  have hl : 1 < (b-a)*d := (div_lt_iff₀ hd).mp hn
  let m : ℤ := ⌊a*d-1/2⌋ + 1
  have hm₁ : a*d-1/2 < (m:ℝ) := by simp [m]
  have hm₂ : (m:ℝ) ≤ a*d-1/2+1 := by simp [m,Int.floor_le]
  constructor
  · refine ⟨(m+1/2:ℝ)/d,⟨(lt_div_iff₀ hd).mpr (by linarith),(div_lt_iff₀ hd).mpr (by nlinarith)⟩,
      n,m,?_⟩
    change d * (_ / d) = _
    field_simp
  · obtain ⟨θ,hi,ha,hb⟩ := exists_irrational_btwn h
    refine ⟨θ,⟨ha,hb⟩,?_⟩
    rintro ⟨k,m,hm⟩
    apply hi.ne_rational (2*m+1) (2*((k:ℤ)+1))
    push_cast
    apply (eq_div_iff (by positivity)).mpr
    linarith only [hm]

lemma even_period {p s : ℕ} (hs : 0 < s) (hc : Nat.Coprime p (2*s)) :
    (∃ m : ℤ, (s:ℝ)*(p/(2*s):ℝ) = m+1/2) ∧
    ∀ t : ℕ, 0 < t → t < s → ¬ ∃ m : ℤ, (t:ℝ)*(p/(2*s):ℝ) = m+1/2 := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  constructor
  · have hp : Odd p := Nat.coprime_two_right.mp (hc.coprime_dvd_right (dvd_mul_right 2 s))
    obtain ⟨j,hj⟩ := hp
    refine ⟨j,?_⟩
    rw [hj]
    push_cast
    field_simp
  · rintro t ht hts ⟨m,hm⟩
    field_simp at hm
    have he : ((t*p:ℕ):ℤ) = s*(2*m+1) := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      linarith only [hm]
    have hd : s ∣ t*p := Int.natCast_dvd_natCast.mp ⟨_,he⟩
    have hcop : Nat.Coprime s p := hc.symm.coprime_dvd_left (dvd_mul_left s 2)
    exact hts.not_ge (Nat.le_of_dvd ht (hcop.dvd_mul_right.mp hd))

lemma odd_no_return {p s : ℕ} :
    ¬ resonant ((p:ℝ)/(2*s+1)) := by
  rintro ⟨k,m,hm⟩
  have hs : (2*(s:ℝ)+1) ≠ 0 := by positivity
  field_simp at hm
  have he : 2*(((k:ℤ)+1)*p) = 2*((2*m+1)*s+m)+1 := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    nlinarith only [hm]
  omega

end LongTails.Proofs.SeparableLogisticPublicResonance

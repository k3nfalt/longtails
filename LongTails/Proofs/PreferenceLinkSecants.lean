import LongTails.Setups.FlatPreferenceConvex
import Mathlib.Tactic

open LongTails.Setups.FlatPreferenceConvex

namespace LongTails.Proofs.PreferenceLinkSecants

lemma positive_secant (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y-x) * y ^ k ≤ y * y ^ k - x * x ^ k ∧
      y * y ^ k - x * x ^ k ≤ (k+1 : ℝ) * (y-x) * y ^ k := by
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy k) hx]
  · induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 := mul_le_mul_of_nonneg_left ih hx
      have h2 := mul_le_mul_of_nonneg_right hxy
        (show 0 ≤ (k+1 : ℝ) * (y-x) * y ^ k by
          have hy := hx.trans hxy
          have ha := sub_nonneg.mpr hxy
          positivity)
      push_cast
      rw [pow_succ, pow_succ]
      nlinarith only [h1, h2]

lemma signed_secant (k : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    (y-x) * (max |x| |y|) ^ k / 2 ≤ signedPower k y - signedPower k x ∧
      signedPower k y - signedPower k x ≤ (k+1 : ℝ) * (y-x) * (max |x| |y|) ^ k := by
  unfold signedPower
  by_cases hx : 0 ≤ x
  · have hy := hx.trans hxy
    rw [abs_of_nonneg hx, abs_of_nonneg hy, max_eq_right hxy]
    have h := positive_secant k hx hxy
    exact ⟨(half_le_self (mul_nonneg (sub_nonneg.mpr hxy) (pow_nonneg hy k))).trans h.1, h.2⟩
  by_cases hy : y ≤ 0
  · have hx' := hxy.trans hy
    have hyx := neg_le_neg hxy
    rw [abs_of_nonpos hx', abs_of_nonpos hy, max_eq_left hyx]
    have h := positive_secant k (neg_nonneg.mpr hy) hyx
    have h0 := mul_nonneg (sub_nonneg.mpr hxy) (pow_nonneg (neg_nonneg.mpr hx') k)
    constructor <;> linarith only [h.1, h.2, h0]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    have hy' : 0 ≤ y := le_of_not_ge hy
    rw [abs_of_nonpos hx', abs_of_nonneg hy']
    let b := max (-x) y
    have hb : 0 ≤ b := hy'.trans (le_max_right _ _)
    have hxk := pow_le_pow_left₀ (neg_nonneg.mpr hx') (le_max_left (-x) y) k
    have hyk := pow_le_pow_left₀ hy' (le_max_right (-x) y) k
    have hU := add_le_add (mul_le_mul_of_nonneg_left hyk hy')
      (mul_le_mul_of_nonneg_left hxk (neg_nonneg.mpr hx'))
    have hfac := mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (sub_nonneg.mpr hxy) (pow_nonneg hb k))
    refine ⟨?_, by dsimp [b] at hfac; nlinarith only [hU, hfac]⟩
    rcases le_total (-x) y with hil | hil
    · rw [max_eq_right hil]
      nlinarith only [mul_le_mul_of_nonneg_right hil (pow_nonneg hy' k),
        mul_nonneg (neg_nonneg.mpr hx') (pow_nonneg (neg_nonneg.mpr hx') k)]
    · rw [max_eq_left hil]
      nlinarith only [mul_le_mul_of_nonneg_right hil (pow_nonneg (neg_nonneg.mpr hx') k),
        mul_nonneg hy' (pow_nonneg hy' k)]

noncomputable def mixed (ψ : ℝ → ℝ) (a b t : ℝ) : ℝ := (ψ (t-a) + ψ (t-b)) / 2

lemma mixed_lower {p : Params} {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hc : 0 ≤ p.c)
    {a b x y : ℝ} (hab : a ≤ b) (hxy : x ≤ y)
    (hxa : -(p.r) ≤ x-a) (hxb : -(p.r) ≤ x-b) (hya : y-a ≤ p.r) (hyb : y-b ≤ p.r) :
    p.c / 4 * ((b-a)/2) ^ p.k * (y-x) ≤ mixed ψ a b y - mixed ψ a b x := by
  have h (j : ℝ) (hl : -(p.r) ≤ x-j) (hu : y-j ≤ p.r) :
      p.c * ((y-x) * (max |x-j| |y-j|) ^ p.k / 2) ≤ ψ (y-j) - ψ (x-j) := by
    have hlt := sub_le_sub_right hxy j
    have h1 := (hψ.increments _ ⟨hl, hlt.trans hu⟩ _ ⟨hlt, hu⟩).1
    have h2 := (signed_secant p.k hlt).1
    rw [sub_sub_sub_cancel_right] at h2
    exact (mul_le_mul_of_nonneg_left h2 hc).trans h1
  have ha := h a hxa hya
  have hb := h b hxb hyb
  let A := max |x-a| |y-a|
  let B := max |x-b| |y-b|
  have hA : 0 ≤ A := (abs_nonneg _).trans (le_max_left _ _)
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  have hAB : b-a ≤ A+B := by
    have h1 := le_abs_self (x-a)
    have h2 := neg_le_abs (x-b)
    linarith only [h1, h2, (le_max_left |x-a| |y-a| : |x-a| ≤ A),
      (le_max_left |x-b| |y-b| : |x-b| ≤ B)]
  have hpow : ((b-a)/2) ^ p.k ≤ A ^ p.k + B ^ p.k := by
    rcases le_total A B with hle | hle
    · exact (pow_le_pow_left₀ (by linarith) (by linarith : (b-a)/2 ≤ B) p.k).trans
        (le_add_of_nonneg_left (pow_nonneg hA _))
    · exact (pow_le_pow_left₀ (by linarith) (by linarith : (b-a)/2 ≤ A) p.k).trans
        (le_add_of_nonneg_right (pow_nonneg hB _))
  have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hc (sub_nonneg.mpr hxy))
  dsimp [A, B] at hmul
  unfold mixed
  linarith only [ha, hb, hmul]

lemma mixed_upper {p : Params} {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hC : 0 ≤ p.C)
    {a b x y L : ℝ} (hxy : x ≤ y) (hxa : -p.r ≤ x-a) (hxb : -p.r ≤ x-b)
    (hya : y-a ≤ p.r) (hyb : y-b ≤ p.r)
    (ha : max |x-a| |y-a| ≤ L) (hb : max |x-b| |y-b| ≤ L) :
    mixed ψ a b y - mixed ψ a b x ≤ p.C * (p.k+1 : ℝ) * L ^ p.k * (y-x) := by
  have h (j : ℝ) (hx : -p.r ≤ x-j) (hy : y-j ≤ p.r) (hj : max |x-j| |y-j| ≤ L) :
      ψ (y-j) - ψ (x-j) ≤ p.C * ((p.k+1 : ℝ) * (y-x) * L ^ p.k) := by
    have hu := sub_le_sub_right hxy j
    have htr := (hψ.increments _ ⟨hx, hu.trans hy⟩ _ ⟨hu, hy⟩).2
    apply htr.trans
    apply mul_le_mul_of_nonneg_left _ hC
    have hs := (signed_secant p.k hu).2
    rw [sub_sub_sub_cancel_right] at hs
    apply hs.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) hj _)
      (mul_nonneg (by positivity) (sub_nonneg.mpr hxy))
  unfold mixed
  linarith only [h a hxa hya ha, h b hxb hyb hb]

lemma sum_power_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    (x+y)^k ≤ 2^k * (x^k + y^k) := by
  rcases le_total x y with h | h
  · have hh := pow_le_pow_left₀ (add_nonneg hx hy) (by linarith : x+y ≤ 2*y) k
    rw [mul_pow] at hh
    nlinarith only [hh, mul_nonneg (by positivity : 0 ≤ (2:ℝ)^k) (pow_nonneg hx k)]
  · have hh := pow_le_pow_left₀ (add_nonneg hx hy) (by linarith : x+y ≤ 2*x) k
    rw [mul_pow] at hh
    nlinarith only [hh, mul_nonneg (by positivity : 0 ≤ (2:ℝ)^k) (pow_nonneg hy k)]

noncomputable def population {ι : Type*} [Fintype ι] (ψ : ℝ → ℝ) (a : ℝ) (b : ι → ℝ) (t : ℝ) : ℝ :=
  (∑ i, mixed ψ a (b i) t) / Fintype.card ι

noncomputable def widthMoment {ι : Type*} [Fintype ι] (k : ℕ) (a : ℝ) (b : ι → ℝ) : ℝ :=
  (∑ i, |a-b i|^k) / Fintype.card ι

lemma population_lower {ι : Type*} [Fintype ι] [Nonempty ι] {p : Params} {ψ : ℝ → ℝ}
    (hψ : Transfer p ψ) (hc : 0 ≤ p.c) (a : ℝ) (b : ι → ℝ) {x y : ℝ} (hxy : x ≤ y)
    (hxa : -p.r ≤ x-a) (hya : y-a ≤ p.r) (hxb : ∀ i, -p.r ≤ x-b i) (hyb : ∀ i, y-b i ≤ p.r) :
    (p.c/(4*2^p.k)) * widthMoment p.k a b * (y-x) ≤ population ψ a b y - population ψ a b x := by
  have h (i : ι) : (p.c/(4*2^p.k)*(y-x)) * |a-b i|^p.k ≤ mixed ψ a (b i) y - mixed ψ a (b i) x := by
    rcases le_total a (b i) with hab | hba
    · have ht := mixed_lower hψ hc hab hxy hxa (hxb i) hya (hyb i)
      rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      rw [div_pow] at ht
      simp only [div_eq_mul_inv, mul_inv_rev] at ht ⊢
      linarith only [ht]
    · have ht := mixed_lower hψ hc hba hxy (hxb i) hxa (hyb i) hya
      rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      rw [div_pow] at ht
      unfold mixed at ht ⊢
      simp only [div_eq_mul_inv, mul_inv_rev] at ht ⊢
      linarith only [ht]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hs
  have hn : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  unfold widthMoment population
  rw [← sub_div]
  convert div_le_div_of_nonneg_right hs hn.le using 1
  ring

lemma population_upper {ι : Type*} [Fintype ι] [Nonempty ι] {p : Params} {ψ : ℝ → ℝ}
    (hψ : Transfer p ψ) (hC : 0 ≤ p.C) (a : ℝ) (b : ι → ℝ) {x y T : ℝ} (hxy : x ≤ y)
    (hxa : -p.r ≤ x-a) (hya : y-a ≤ p.r) (hxb : ∀ i, -p.r ≤ x-b i) (hyb : ∀ i, y-b i ≤ p.r)
    (hT : max |x-a| |y-a| ≤ T) :
    population ψ a b y - population ψ a b x ≤
      p.C*(p.k+1 : ℝ)*2^p.k*(T^p.k+widthMoment p.k a b)*(y-x) := by
  have hT0 := (abs_nonneg _).trans ((le_max_left |x-a| |y-a|).trans hT)
  let c := p.C*(p.k+1 : ℝ)*(y-x)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hC (by positivity)) (sub_nonneg.mpr hxy)
  have h (i : ι) : mixed ψ a (b i) y - mixed ψ a (b i) x ≤ (c*2^p.k)*(T^p.k + |a-b i|^p.k) := by
    have hb z (hz : |z-a| ≤ T) : |z-b i| ≤ T+|a-b i| := by
      calc |z-b i| = |(z-a)+(a-b i)| := by congr 1; ring
           _ ≤ _ := (abs_add_le _ _).trans (add_le_add hz le_rfl)
    have ht := mixed_upper hψ hC hxy hxa (hxb i) hya (hyb i)
      (hT.trans (le_add_of_nonneg_right (abs_nonneg (a-b i))))
      (max_le (hb x ((le_max_left _ _).trans hT)) (hb y ((le_max_right _ _).trans hT)))
    have he := mul_le_mul_of_nonneg_left (sum_power_le hT0 (abs_nonneg (a-b i)) p.k) hc
    dsimp [c] at *
    linarith only [ht, he]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  have hn : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  unfold population widthMoment
  rw [← sub_div]
  apply (div_le_div_of_nonneg_right hs hn.le).trans_eq
  dsimp [c]
  field_simp

lemma screened_power {c C h t : ℝ} (hc : 0 < c) (hC : c ≤ C) (hh : 0 < h) (ht : 0 ≤ t)
    (k : ℕ) (hcert : c*h^(k+1) ≤ C*t^(k+1)) : c*h^k ≤ C*t^k := by
  rcases le_total h t with h | h
  · exact (mul_le_mul_of_nonneg_right hC (pow_nonneg hh.le k)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le h k) (hc.le.trans hC))
  · rw [pow_succ,pow_succ] at hcert
    exact le_of_mul_le_mul_right (show c*_ * _ ≤ C*t^k*_ by
      nlinarith only [hcert,mul_le_mul_of_nonneg_left h (mul_nonneg (hc.le.trans hC) (pow_nonneg ht k))]) hh

lemma reference_width {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ} {c C h a : ℝ}
    (b : ι → ℝ) (hc : 0 < c) (hC : c ≤ C) (hh : 0 < h) (I : Finset ι)
    (hI : (Fintype.card ι : ℝ)/4 ≤ I.card)
    (hcert : ∀ i ∈ I, 0 ≤ b i-a ∧ c*h^(k+1) ≤ C*(b i-a)^(k+1)) :
    c*h^k ≤ 4*C*widthMoment k a b := by
  have hp (i : ι) (hi : i ∈ I) : c*h^k ≤ C*|a-b i|^k := by
    have hh' := hcert i hi
    rw [abs_sub_comm,abs_of_nonneg hh'.1]
    exact screened_power hc hC hh hh'.1 k hh'.2
  have hs := Finset.sum_le_sum hp
  have he := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ =>
    mul_nonneg (hc.le.trans hC) (pow_nonneg (abs_nonneg (a-b i)) k))
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hu := hs.trans he
  rw [← Finset.mul_sum] at hu
  have hn : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  unfold widthMoment
  rw [← mul_div_assoc, le_div_iff₀ hn]
  nlinarith only [hu, mul_le_mul_of_nonneg_right hI (mul_nonneg hc.le (pow_nonneg hh.le k))]

end LongTails.Proofs.PreferenceLinkSecants

import LongTails.Proofs.CorruptedSharpChord
import LongTails.Proofs.CorruptedSharpPotential

open OracleTemplate OracleTemplate.ComponentEnvelope
open LongTails.Setups.CorruptedSharpConvex LongTails.Algorithms.CorruptedSharpRestart
open LongTails.Proofs.CorruptedSharpTranscript LongTails.Proofs.CorruptedSharpTraining
open LongTails.Proofs.CorruptedSharpChord LongTails.Proofs.CorruptedSharpPotential
open scoped RealInnerProductSpace

namespace LongTails.Proofs.CorruptedSharpEpoch

variable {p : Params} {f : Space p.d → ℝ}

lemma local_drop (hc : ConvexOn ℝ Set.univ f) {μ r : ℝ} (hr : 0 < r)
    {c z : Space p.d} (hs : μ * ‖c-z‖ ≤ f c-f z) :
    ∃ u, ‖u-c‖ ≤ r ∧ min (f c-f z) (μ*r) ≤ f c-f u := by
  by_cases hd : ‖c-z‖ ≤ r
  · exact ⟨z, by rwa [norm_sub_rev], min_le_left _ _⟩
  have hD : 0 < ‖c-z‖ := hr.trans (lt_of_not_ge hd)
  let t := r/‖c-z‖
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h1 : t ≤ 1 := (div_le_one hD).mpr (le_of_not_ge hd)
  let u := (1-t) • c + t • z
  have he : u-c = t • (z-c) := by dsimp [u]; module
  refine ⟨u, ?_, ?_⟩
  · rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, norm_sub_rev, div_mul_cancel₀ r hD.ne']
  · have hh := hc.2 (Set.mem_univ c) (Set.mem_univ z) (sub_nonneg.mpr h1) ht (by ring : 1-t+t=1)
    have hmul : t*‖c-z‖ = r := div_mul_cancel₀ _ hD.ne'
    apply (min_le_right _ _).trans
    change μ*r ≤ f c-f ((1-t) • c+t • z)
    simp only [smul_eq_mul] at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_left hs ht, congrArg (μ*·) hmul]

lemma scaled_trial {r : ℝ} (hr : 0 < r) (hμ : 0 < p.μ) (hG : 0 < p.L) (hκ : 1 ≤ p.L/p.μ)
    (hl : ∀ x y, |f x-f y| ≤ p.L*‖x-y‖) (hc : ConvexOn ℝ Set.univ f)
    {c y : Space p.d} {n e} (hp : Path f (trial p.L r (batch p) c) n e y) :
    n = (batch p)^2 ∧ ‖y-c‖ ≤ r ∧ ∀ u, ‖u-c‖ ≤ r →
      f y - f u ≤ p.μ*r*(1+(e:ℝ)/(p.L/p.μ))/64 := by
  have hm : 64*(p.L/p.μ) ≤ (batch p : ℝ) := by
    simpa [batch, mul_div_assoc] using Nat.le_ceil (64*p.L/p.μ)
  have hm' : (0:ℝ) < batch p := by linarith
  obtain ⟨hn,hy,hb⟩ := trial_bound hr hG hl hc (by exact_mod_cast hm') hp
  refine ⟨hn,hy,fun u hu => (hb u hu).trans ?_⟩
  have hk : 64*p.L ≤ (batch p:ℝ)*p.μ := by
    rw [mul_div_assoc] at *
    exact (div_le_iff₀ hμ).mp (by simpa [mul_div_assoc] using hm : 64*p.L/p.μ ≤ (batch p:ℝ))
  have h0 : p.L*r/(batch p) ≤ p.μ*r/64 := by
    rw [div_le_div_iff₀ hm' (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_right hk hr.le]
  have h1 : 4*p.L*r/(batch p:ℝ)^2 ≤ p.μ*r/(64*(p.L/p.μ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    field_simp
    nlinarith only [pow_le_pow_left₀ (by positivity) hk 2, sq_nonneg p.L]
  calc
    _ ≤ p.μ*r/64 + (p.μ*r/(64*(p.L/p.μ)))*e := by
      convert add_le_add h0 (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg e)) using 1
      ring
    _ = _ := by ring

lemma epoch_bound {c y z : Space p.d} {r t : ℝ} {u v m n : ℕ}
    (hr : 0 < r) (hμ : 0 < p.μ) (hG : 0 < p.L) (hκ : 1 ≤ p.L/p.μ)
    (hl : ∀ x y, |f x-f y| ≤ p.L*‖x-y‖) (hc : ConvexOn ℝ Set.univ f)
    (hz : IsMinOn f Set.univ z)
    (hs : ∀ x, ∃ w, IsMinOn f Set.univ w ∧ p.μ*‖x-w‖ ≤ f x-f w)
    (ht : Path f (trial p.L r (batch p) c) m u y)
    (hv : Path f (chord p.L c y ((batch p)^2) ((batch p)^2)) n v t) :
    m = (batch p)^2 ∧ n = (batch p)^2 ∧
      (if t ≤ -(p.μ*r)/4 then energy (f y-f z) (p.μ*(2*r))
       else energy (f c-f z) (p.μ*(r/2))) ≤
      Real.exp (2*((u+v:ℕ):ℝ)/(p.L/p.μ)-1/20) * energy (f c-f z) (p.μ*r) := by
  obtain ⟨hm,hy,htry⟩ := scaled_trial hr hμ hG hκ hl hc ht
  let κ := p.L/p.μ
  let a := p.μ*r
  let b := ((u+v:ℕ):ℝ)/κ
  have hk : 0 < κ := by dsimp [κ]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbatch : 64*κ ≤ (batch p:ℝ) := by
    simpa [batch, κ, mul_div_assoc] using Nat.le_ceil (64*p.L/p.μ)
  have hbn : 0 < batch p := by exact_mod_cast (by linarith : (0:ℝ) < batch p)
  obtain ⟨hn, hquad⟩ := chord_accuracy hG.le hl hy _ (pow_pos hbn 2) hv
  simp only [Nat.cast_pow] at hquad
  have hcz := sub_nonneg.mpr (isMinOn_univ_iff.mp hz c)
  have hyz := sub_nonneg.mpr (isMinOn_univ_iff.mp hz y)
  have hE : 0 ≤ energy (f c-f z) a := div_nonneg (sq_nonneg _) ha.le
  obtain ⟨w, hw, hsharp⟩ := hs c
  have heqw : f w = f z := le_antisymm (isMinOn_univ_iff.mp hw z) (isMinOn_univ_iff.mp hz w)
  obtain ⟨q,hq,hdrop⟩ := local_drop hc hr hsharp
  rw [heqw] at hdrop
  have hcharge : (u:ℝ)/κ ≤ b := by dsimp [b]; push_cast; gcongr; linarith
  have hd := htry q hq
  have hflat := htry c (by simp [hr.le])
  have hres : f y-f q ≤ a*(1+b)/64 := hd.trans (by dsimp [a,κ,b] at *; gcongr)
  have hany : f y-f z ≤ (f c-f z)+a*(1+b)/64 := by
    have hh := hflat.trans (show p.μ*r*(1+(u:ℝ)/(p.L/p.μ))/64 ≤ a*(1+b)/64 by
      dsimp [a]; gcongr)
    linarith
  refine ⟨hm,hn,?_⟩
  rw [show p.μ*(2*r)=2*a by dsimp [a]; ring, show p.μ*(r/2)=a/2 by dsimp [a]; ring]
  rw [show 2*((u+v:ℕ):ℝ)/(p.L/p.μ) = 2*b by dsimp [b,κ]; ring]
  change _ ≤ Real.exp (2*b-1/20)*energy (f c-f z) a
  by_cases hgood : b ≤ 1
  · have hvk : (v:ℝ) ≤ κ := by
      have h := (div_le_one hk).mp hgood
      push_cast at h
      linarith
    have hbe : 64*p.L ≤ (batch p:ℝ)*p.μ := (div_le_iff₀ hμ).mp (by
      simpa only [κ, mul_div_assoc] using hbatch : 64*p.L/p.μ ≤ (batch p:ℝ))
    have hqsmall : |t-(f y-f c)| ≤ a/64 := hquad.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 1+(v:ℝ) ≤ 2*κ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 128*p.L*r by positivity)
      have h3 := mul_le_mul_of_nonneg_left hbatch (show 0 ≤ (batch p:ℝ)*p.μ*r by positivity)
      have h4 := mul_le_mul_of_nonneg_right hbe (show 0 ≤ 64*κ*r by positivity)
      dsimp only [a]
      nlinarith only [h2,h3,h4,mul_nonneg (show 0 ≤ p.L*r by positivity) hk.le])
    have hdsmall : f y-f q ≤ a/32 := by nlinarith [mul_le_mul_of_nonneg_left hgood ha.le]
    apply le_trans _ (mul_le_mul_of_nonneg_right (good_factor hb) hE)
    split_ifs with hacc
    · apply grow_good ha hyz
      change t ≤ -a/4 at hacc
      linarith [(abs_le.mp hqsmall).1]
    · apply shrink_good ha hcz
      change ¬ t ≤ -a/4 at hacc
      rcases le_total (f c-f z) a with h | h
      · rw [min_eq_left h] at hdrop
        linarith [(abs_le.mp hqsmall).2]
      · rw [min_eq_right h] at hdrop
        linarith [(abs_le.mp hqsmall).2]
  · apply le_trans _ (mul_le_mul_of_nonneg_right (dirty_factor (le_of_not_ge hgood)) hE)
    split_ifs
    · exact grow_any ha hcz hyz hb hany
    · apply (shrink_any ha hcz).trans
      apply mul_le_mul_of_nonneg_right _ hE
      nlinarith [sq_nonneg ((1+b)/64)]

end LongTails.Proofs.CorruptedSharpEpoch

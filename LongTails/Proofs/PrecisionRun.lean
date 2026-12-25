import LongTails.Proofs.PrecisionTests

open LongTails.Setups.ValuePrecisionStationarity
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space)
open LongTails.Algorithms.PrecisionDescent
open LongTails.Proofs.CorruptedFirstOrderEstimates
open LongTails.Proofs.CorruptedFirstOrderWalk (root)

namespace LongTails.Proofs.PrecisionLedger

open PrecisionBlocks Classical

lemma run_step (p : Params) (f : Space p.d → ℝ) (g : Space p.d → Space p.d)
    (hL : 0 < p.L) (he : 0 < p.ε)
    (hg : ∀ z, HasGradientAt f (gradient f z) z)
    (hl : ∀ z w, ‖gradient f z - gradient f w‖ ≤ p.L * ‖z - w‖)
    (gap : ∃ l, (∀ x, l ≤ f x) ∧ f p.x0 - l ≤ p.Δ)
    (herr : ∀ x, ‖g x - gradient f x‖ ≤ p.ε / 8)
    {t e d n v : ℕ} {r : ℝ × Space p.d} (a : ℝ) (parents : List (Space p.d)) (y : Space p.d)
    (hd : e+d ≤ p.k) (hr : d = 0 → accurate p f g y r)
    (hi : Run p f g t e a parents y n v) :
    Inv p f g (t+1) (e+d) (advance p (.run a parents y n v) r) := by
  obtain ⟨x,ps,c,b,rfl,ha,hroot,hpass,hw,hn,hv,hlarge,ht⟩ := hi
  have hc (u : ℕ) (hu : vote p g y v ≤ vote p g y u + 1)
      (hz : d = 0 → vote p g y v + 1 ≤ vote p g y u) :
      ((t+1:ℕ):ℝ) + price p * ((c:ℝ)+b) ≤
        funds p f a ps x (e+d) + checks p + n + vote p g y u := by
    unfold funds at *
    push_cast
    by_cases h : d = 0
    · have := hz h
      rw [h, Nat.cast_zero]
      linarith
    · have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      linarith [show 0 ≤ price p * d by unfold price; positivity]
  simp only [advance]
  split
  · rename_i hsmall
    have hf (h : 3*p.ε/4 < ‖g y‖) : v+1 ≤ e+d := by
      have hne : d ≠ 0 := by
        intro hz
        rw [(hr hz).2] at hsmall
        linarith
      have := hlarge h
      omega
    split
    · rename_i hkv
      have h : ‖g y‖ ≤ 3*p.ε/4 := by by_contra! hh; have := hf hh; omega
      change ‖gradient f y‖ ≤ p.ε
      linarith [herr y, norm_sub_norm_le (gradient f y) (g y), norm_sub_rev (gradient f y) (g y)]
    · refine ⟨x,ps,c,b,rfl,ha,hroot,hpass,hw,hn,by omega,hf,hc _ ?_ ?_⟩
      · unfold vote
        split <;> push_cast <;> linarith
      · intro hz
        rw [(hr hz).2] at hsmall
        simp [vote, hsmall]
  · rename_i hbig
    split
    · rename_i hvpos
      have hm : ((v-1:ℕ):ℝ) = (v:ℝ)-1 := by rw [Nat.cast_sub hvpos, Nat.cast_one]
      refine ⟨x,ps,c,b,rfl,ha,hroot,hpass,hw,hn,by omega,fun h => by have := hlarge h; omega,
        hc _ ?_ ?_⟩
      · unfold vote
        rw [hm]
        split <;> linarith
      · intro hz
        rw [(hr hz).2] at hbig
        simp only [vote, ite_eq_right hbig, hm]
        linarith
    · rename_i hvzero
      have hz : v = 0 := by omega
      subst v
      have hw' := add_move p f hL he hg hl hw d (lt_of_not_ge hbig)
        (fun h => by rw [(hr h).2]; exact herr _)
      have ht' : ((t+1:ℕ):ℝ) + price p * ((c:ℝ)+((b+d:ℕ):ℝ)) ≤
          funds p f a ps x (e+d) + checks p + ((n+1:ℕ):ℝ) := by
        simp [vote] at ht
        unfold funds at ht ⊢
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) d]
      split
      · rename_i hlt
        refine ⟨x,ps,c,b+d,rfl,ha,hroot,hpass,hw',hlt,by omega,fun _ => Nat.zero_le _,?_⟩
        simpa [vote] using ht'
      · rename_i hge
        have hn' : n+1 = span p := by omega
        rw [hn'] at hw' ht'
        have hh := completed p f hL he gap hroot hpass hw'
        refine ⟨ha,hroot,by simp [checks],?_⟩
        simp only [valueErrors, List.filter_nil, List.length_nil, Nat.cast_zero, mul_zero,
          add_zero, funds]
        unfold funds at ht'
        linarith [cost_bound p]

end LongTails.Proofs.PrecisionLedger

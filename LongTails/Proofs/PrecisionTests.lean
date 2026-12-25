import LongTails.Proofs.PrecisionLedger

open LongTails.Setups.ValuePrecisionStationarity
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space)
open LongTails.Algorithms.PrecisionDescent
open LongTails.Proofs.CorruptedFirstOrderEstimates
open LongTails.Algorithms.CorruptedFirstOrderDescent (startingBound)

namespace LongTails.Proofs.PrecisionLedger

open Classical

variable (p : Params) (f : Space p.d → ℝ) (g : Space p.d → Space p.d)
variable {t e b : ℕ} {r : ℝ × Space p.d}

lemma value_step (vs : List ℝ) (x : Space p.d) (hr : b = 0 → accurate p f g x r) :
    valueErrors (r.1 :: vs) (f x) p.η ≤ valueErrors vs (f x) p.η + b := by
  by_cases h : p.η < |r.1 - f x|
  · have hb : b ≠ 0 := fun hb => (not_lt_of_ge (hr hb).1) h
    simp [valueErrors, h]
    omega
  · simp [valueErrors, h]

lemma init_step (vs : List ℝ) (hb : e+b ≤ p.k) (hr : b = 0 → accurate p f g p.x0 r)
    (hi : Inv p f g t e (.init vs)) :
    Inv p f g (t+1) (e+b) (advance p (.init vs) r) := by
  obtain ⟨hlen,ht,h⟩ := hi
  have hv := (value_step p f g vs _ hr).trans (Nat.add_le_add_right h b)
  simp only [advance]
  split
  · rename_i hs
    exact ⟨by simp [hlen], by simpa [hlen] using hs, hv⟩
  · have hn : (r.1 :: vs).length = 2*p.k+1 := by simp at *; omega
    refine ⟨anchor_bounds _ _ _ _ hn (hv.trans hb), rfl, by simp [checks], ?_⟩
    have hh : (t:ℝ) ≤ 2*p.k := by exact_mod_cast (show t ≤ 2*p.k by omega)
    simp only [valueErrors, List.filter_nil, List.length_nil, Nat.cast_zero, mul_zero,
      add_zero, funds, credit, Nat.cast_add, Nat.cast_one]
    linarith [show 0 ≤ (price p + 2)*((e:ℝ)+b) by unfold price; positivity]

lemma check_step (a : ℝ) (ps : List (Space p.d)) (x : Space p.d) (vs : List ℝ)
    (hr : b = 0 → accurate p f g x r) (hi : Test p f t e a ps x vs) :
    Inv p f g (t+1) (e+b) (advance p (.check a ps x vs) r) := by
  obtain ⟨ha,hroot,hlen,h⟩ := hi
  let w := r.1 :: vs
  let c := valueErrors w (f x) p.η
  have hv : (c : ℝ) ≤ valueErrors vs (f x) p.η + (b:ℝ) := by
    exact_mod_cast value_step p f g vs x hr
  have ht : ((t+1:ℕ):ℝ) + price p * c ≤ funds p f a ps x (e+b) + w.length := by
    unfold funds at *
    simp only [w, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ price p by unfold price; positivity),
      Nat.cast_nonneg (α := ℝ) b]
  simp only [advance]
  split
  · rename_i hlt
    exact ⟨ha,hroot,hlt,ht⟩
  rename_i hge
  have hw : w.length = checks p := by unfold checks at *; simp [w] at *; omega
  rw [hw] at ht
  have hc (h : c ≤ width p) := anchor_bounds w (width p) (f x) p.η hw h
  split
  · rename_i hpass
    refine ⟨x,ps,c,0,rfl,ha,hroot,?_,.nil _,by unfold span width; positivity,by omega,
      fun _ => Nat.zero_le _,?_⟩
    · intro h
      change pass p a ps.length w at hpass
      unfold pass at hpass
      split at hpass
      · exact Or.inl ⟨by assumption, hpass⟩
      · exact Or.inr ⟨by linarith, by linarith [(hc h).1]⟩
    · simpa [vote] using ht
  · rename_i hfail
    have hbad (h : c ≤ width p) : ¬safe p f a ps.length x := by
      intro hs
      apply hfail
      change pass p a ps.length w
      unfold pass
      unfold safe at hs
      split_ifs at * with hd
      · exact hs
      · linarith [(hc h).2]
    have hh := pop p f a ps x c hroot ha hbad
    cases ps with
    | nil =>
      refine ⟨ha,hroot,by simp [checks],?_⟩
      simp only [valueErrors, List.filter_nil, List.length_nil, Nat.cast_zero, mul_zero,
        add_zero, funds] at ht hh ⊢
      linarith
    | cons y ys =>
      refine ⟨ha,hroot,by simp [checks],?_⟩
      simp only [valueErrors, List.filter_nil, List.length_nil, Nat.cast_zero, mul_zero,
        add_zero, funds] at ht hh ⊢
      linarith

end LongTails.Proofs.PrecisionLedger

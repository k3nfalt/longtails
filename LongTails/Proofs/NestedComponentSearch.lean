import Mathlib.Tactic

namespace LongTails.Proofs.NestedComponentSearch

open Classical

def Word (n : ℕ) : ℕ → Type
  | 0 => Unit
  | k+1 => Fin n × Bool × Word n k

instance wordFintype (n : ℕ) : (k : ℕ) → Fintype (Word n k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 =>
    letI := wordFintype n k
    inferInstanceAs (Fintype (Fin n × Bool × Word n k))

variable {Q V X S : Type} {n k : ℕ}

lemma word_sum (f : Word n (k+1) → ℝ) :
    (∑ w, f w) = ∑ i : Fin n, ∑ b : Bool, ∑ w : Word n k, f (i,b,w) := by
  let g : Fin n × Bool × Word n k → ℝ := f
  change (∑ w, g w) = ∑ i, ∑ b, ∑ w, g (i,b,w)
  simp only [Fintype.sum_prod_type]

lemma word_card (n k : ℕ) : (Fintype.card (Word n k) : ℝ) = (2 * (n : ℝ))^k := by
  induction k with
  | zero => change (Fintype.card Unit : ℝ) = _; simp
  | succ k ih =>
    change (Fintype.card (Fin n × Bool × Word n k) : ℝ) = _
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, ih, pow_succ]
    push_cast
    ring

def Hidden (n : ℕ) : (k : ℕ) → (Q → V) → (Word n k → Q → V) → (Word n k → X → Prop) → Prop
  | 0, base, f, _ => ∀ w q, f w q = base q
  | k+1, base, f, ok =>
    ∃ g : Fin n → Bool → Q → V,
      (∀ i b, Hidden n k (g i b) (fun w => f (i,b,w)) (fun w => ok (i,b,w))) ∧
      (∀ q, ∃ j, ∀ i, i ≠ j → ∀ b, g i b q = base q) ∧
      (∀ q, ∃ b, ∀ i w, f (i,b,w) q = g i b q) ∧
      (∀ x, ∃ b, ∀ i w, ¬ok (i,b,w) x)

variable (query : S → Q) (update : S → V → S) (output : S → X)

noncomputable def score (t : ℕ) (f : Q → V) (ok : X → Prop) (s : S) : ℝ :=
  if ok (output ((fun u => update u (f (query u)))^[t] s)) then 1 else 0

lemma score_nonneg (t : ℕ) (f : Q → V) (ok : X → Prop) (s : S) :
    0 ≤ score query update output t f ok s := by unfold score; split <;> norm_num

lemma initial {base : Q → V} {f : Word n k → Q → V} {ok : Word n k → X → Prop}
    (h : Hidden n k base f ok) (s : S) :
    ∑ w, score query update output 0 (f w) (ok w) s ≤ (3 * (n : ℝ) / 2)^k := by
  induction k generalizing base with
  | zero =>
    change (∑ w : Unit, score query update output 0 (f w) (ok w) s) ≤ _
    simp only [Fintype.sum_unique, pow_zero, score]
    split <;> norm_num
  | succ k ih =>
    rw [Hidden] at h
    obtain ⟨g, hc, _, _, ho⟩ := h
    obtain ⟨b, hb⟩ := ho (output s)
    rw [word_sum, pow_succ]
    calc
      _ ≤ ∑ _i : Fin n, (3 * (n : ℝ) / 2)^k := by
        apply Finset.sum_le_sum
        intro i _
        have hz : ∑ w : Word n k, score query update output 0 (f (i,b,w)) (ok (i,b,w)) s = 0 := by
          apply Finset.sum_eq_zero
          intro w _
          exact ite_eq_right (hb i w)
        have hu := ih (hc i (!b))
        rw [Fintype.sum_bool]
        cases b <;> simp only [hz, zero_add, add_zero] <;> exact hu
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_comm]
        gcongr
        linarith [Nat.cast_nonneg (α := ℝ) n]

def Bound (n t : ℕ) (a : ℝ) : Prop :=
  ∀ {k : ℕ} {base : Q → V} {f : Word n k → Q → V} {ok : Word n k → X → Prop},
    Hidden n k base f ok → ∀ s : S,
      ∑ w, score query update output t (f w) (ok w) s ≤ (3 * (n : ℝ) / 2)^k * a

lemma hit {t : ℕ} {a : ℝ} (hn : 0 < n) (ha : 0 ≤ a)
    (ht : Bound query update output n t a)
    {base : Q → V} {f : Word n k → Q → V} {ok : Word n k → X → Prop}
    (h : Hidden n k base f ok) (q : Q) (next : V → S) :
    (∑ w, if f w q = base q then 0 else
      score query update output t (f w) (ok w) (next (f w q))) ≤
      4 / n * ((3 * (n : ℝ) / 2)^k * a) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction k generalizing base with
  | zero =>
    rw [Hidden] at h
    simp only [h, ↓reduceIte, Finset.sum_const_zero]
    positivity
  | succ k ih =>
    rw [Hidden] at h
    obtain ⟨g, hc, hj, hs, _⟩ := h
    obtain ⟨j, hj⟩ := hj q
    obtain ⟨b, hb⟩ := hs q
    let M := (3 * (n : ℝ) / 2)^k * a
    have hM : 0 ≤ M := by unfold M; positivity
    let L (i : Fin n) (z : Bool) := ∑ w : Word n k,
      if f (i,z,w) q = base q then (0 : ℝ) else
      score query update output t (f (i,z,w)) (ok (i,z,w)) (next (f (i,z,w) q))
    have hL (i : Fin n) (z : Bool) :
        L i z ≤ (if i = j then M else 0) + (if z = b then 0 else 4 / n * M) := by
      calc
        _ ≤ (if i = j then M else 0) +
            ∑ w : Word n k, if f (i,z,w) q = g i z q then (0 : ℝ) else
              score query update output t (f (i,z,w)) (ok (i,z,w)) (next (f (i,z,w) q)) := by
          by_cases hi : i = j
          · rw [ite_eq_left hi]
            refine le_trans ?_ (add_le_add_left (ht (hc i z) (next (g i z q))) _)
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_le_sum
            intro w _
            split_ifs with h₁ h₂ h₃
            · exact add_nonneg (score_nonneg ..) le_rfl
            · exact add_nonneg (score_nonneg ..) (score_nonneg ..)
            · rw [show f (i,z,w) q = g i z q by assumption, add_zero]
            · exact le_add_of_nonneg_left (score_nonneg ..)
          · simp only [ite_eq_right hi, zero_add, hj i hi, L]
            exact le_rfl
        _ ≤ _ := by
          apply add_le_add_right
          by_cases hz : z = b
          · subst z
            simp [hb]
          · rw [ite_eq_right hz]
            exact ih (hc i z)
    rw [word_sum]
    change (∑ i, ∑ z, L i z) ≤ _
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun z _ => hL i z).trans ?_
    rw [pow_succ]
    cases b <;> simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, add_zero] <;> simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;>
      unfold M <;> field_simp <;> exact le_of_eq (by ring)


lemma count (hn : 0 < n) (t : ℕ) :
    Bound query update output n t ((1 + 4 / (n : ℝ))^t) := by
  induction t with
  | zero =>
    intro k base f ok h s
    simpa only [pow_zero, mul_one] using initial query update output h s
  | succ t ih =>
    intro k base f ok h s
    have h₀ := ih h (update s (base (query s)))
    have h₁ := hit query update output hn (by positivity) ih h (query s) (update s)
    refine le_trans ?_ ((add_le_add h₀ h₁).trans (le_of_eq ?_))
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro w _
      have he : score query update output (t+1) (f w) (ok w) s =
          score query update output t (f w) (ok w) (update s (f w (query s))) := by
        unfold score
        rw [Function.iterate_succ_apply]
      rw [he]
      split
      · rename_i heq
        rw [heq, add_zero]
      · exact le_add_of_nonneg_left (score_nonneg ..)
    · rw [pow_succ (1 + 4 / (n : ℝ))]
      ring

lemma few (hn : 0 < n) (hk : 5 ≤ k) {t : ℕ} (ht : 32*t ≤ n*k)
    {base : Q → V} {f : Word n k → Q → V} {ok : Word n k → X → Prop}
    (h : Hidden n k base f ok) (s : S) :
    2 * ∑ w, score query update output t (f w) (ok w) s ≤ Fintype.card (Word n k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht' : 32*(t : ℝ) ≤ n*(k : ℝ) := by exact_mod_cast ht
  have hpow : (1 + 4 / (n : ℝ))^t ≤ (8 / 7 : ℝ)^k := by
    calc
      _ ≤ (Real.exp (4/n))^t := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (4/(n : ℝ))]) _
      _ ≤ (Real.exp (1/8))^k := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
        field_simp
        linarith
      _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        rw [← neg_neg (1/8 : ℝ), Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
        linarith [Real.add_one_le_exp (-(1/8 : ℝ))]
  have hsmall := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 6/7) (by norm_num) hk
  rw [word_card]
  calc
    _ ≤ 2 * ((3 * (n : ℝ) / 2)^k * (8/7)^k) :=
      mul_le_mul_of_nonneg_left ((count query update output hn t h s).trans
        (mul_le_mul_of_nonneg_left hpow (by positivity))) (by norm_num)
    _ = 2 * (6/7 : ℝ)^k * (2*n)^k := by rw [mul_assoc, ← mul_pow, ← mul_pow]; ring_nf
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num at hsmall; linarith)

end LongTails.Proofs.NestedComponentSearch

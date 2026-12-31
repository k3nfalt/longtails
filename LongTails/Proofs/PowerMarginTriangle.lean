import LongTails.Proofs.MatrixGeneralizedRademacher

open Real Finset OracleTemplate.MatrixGeneralizedZO
open scoped BigOperators

namespace LongTails.Proofs.PowerMarginTriangle

variable {n : ℕ}

lemma signs (i j : Fin n) :
    (𝔼 s : Fin n → Bool, sgnR (s i) * sgnR (s j)) = if i = j then 1 else 0 := by
  let e := fun a x : Fin n => if a = x then (1:ℝ) else 0
  have he (s : Fin n → Bool) (a) : lin (e a) s = sgnR (s a) := by
    simp [lin,e]
  have h := expect_lin_mul (e i) (e j)
  simp only [he] at h
  simpa [e,eq_comm] using h

def Test (u : ℕ → ℝ) := ∀ i, |u i| ≤ 1

lemma join {a b : ℕ → ℝ} (ha : Test a) (hb : Test b) :
    Test (fun i => a i*b i) := by
  intro i
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans (hb i)

lemma either (p : ℕ → Prop) [DecidablePred p] :
    Test (fun i => if p i then 1 else 0) := by
  intro i
  dsimp only
  split <;> norm_num

variable {α : Type*}

def Bound (s : Finset α) (x y : α → ℕ) (f : α → ℝ) (B : ℝ) :=
  ∀ a b, Test a → Test b → ∑ i ∈ s, a (x i)*b (y i)*f i ≤ B

variable {s : Finset α} {x y : α → ℕ} {f : α → ℝ} {B : ℝ}

lemma divide (h : Bound s x y f B) :
    Bound s (fun i => x i/2) (fun i => y i/2) f B :=
  fun a b ha hb => h (fun i => a (i/2)) (fun i => b (i/2)) (fun _ => ha _) (fun _ => hb _)

lemma diagonal (h : Bound s x y f B) (hx : ∀ i ∈ s, x i < n) (hy : ∀ i ∈ s, y i < n) :
    ∑ i ∈ s, (if x i = y i then f i else 0) ≤ B := by
  let a := fun (u : Fin n → Bool) (i : ℕ) => if h : i < n then sgnR (u ⟨i,h⟩) else 0
  have ht (u) : Test (a u) := by
    intro i
    unfold a
    split
    · simp only [sgnR]; split <;> norm_num
    norm_num
  have he (i) (hi : i ∈ s) :
      (if x i = y i then f i else 0) =
      𝔼 u : Fin n → Bool, a u (x i)*a u (y i)*f i := by
    simp only [a,dite_eq_left (hx i hi),dite_eq_left (hy i hi),← expect_mul,signs,
      Fin.mk.injEq,ite_mul,one_mul,zero_mul]
  rw [sum_congr rfl he,← expect_sum_comm]
  exact (expect_le_expect (fun u _ => h _ _ (ht u) (ht u))).trans_eq (Fintype.expect_const _)

lemma off (h : Bound s x y f B) :
    Bound s (fun i => x i/2) (fun i => y i/2)
      (fun i => if x i%2 = 0 ∧ y i%2 = 1 then f i else 0) B := by
  intro a b ha hb
  have he := h _ _
    (join (a:=fun i => a (i/2)) (fun _ => ha _) (either (fun i => i%2 = 0)))
    (join (a:=fun i => b (i/2)) (fun _ => hb _) (either (fun i => i%2 = 1)))
  refine le_trans (le_of_eq (sum_congr rfl ?_)) he
  intro i _
  dsimp only; split_ifs <;> first | omega | ring

lemma strict (h : Bound s x y f B) (l : ℕ)
    (hx : ∀ i ∈ s, x i < 2^l) (hy : ∀ i ∈ s, y i < 2^l) :
    ∑ i ∈ s, (if x i < y i then f i else 0) ≤ l*B := by
  induction l generalizing x y with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact (sum_eq_zero (fun i hi => ite_eq_right
      (show ¬ x i < y i by have := hy i hi; simp at this; omega))).le
  | succ l ih =>
    have hx' (i) (hi : i ∈ s) : x i / 2 < 2^l := by
      have hh := hx i hi
      rw [pow_succ] at hh
      omega
    have hy' (i) (hi : i ∈ s) : y i / 2 < 2^l := by
      have hh := hy i hi
      rw [pow_succ] at hh
      omega
    have hu := add_le_add (ih (divide h) hx' hy') (diagonal (off h) hx' hy')
    rw [← sum_add_distrib] at hu
    rw [Nat.cast_succ,add_mul,one_mul]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hu
    intro i _
    split_ifs <;> first | omega | ring

lemma weak (h : Bound s x y f B) (l : ℕ)
    (hx : ∀ i ∈ s, x i < 2^l) (hy : ∀ i ∈ s, y i < 2^l) :
    ∑ i ∈ s, (if x i ≤ y i then f i else 0) ≤ ((l:ℝ)+1)*B := by
  have he := add_le_add (strict h l hx hy) (diagonal h hx hy)
  rw [← sum_add_distrib] at he
  rw [add_mul,one_mul]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) he
  intro i _
  split_ifs <;> first | omega | ring

lemma weighted (h : Bound s x y f B) (l : ℕ)
    (hx : ∀ i ∈ s, x i < 2^l) (hy : ∀ i ∈ s, y i < 2^l) :
    Bound s x y (fun i => if x i ≤ y i then f i else 0) (((l:ℝ)+1)*B) := by
  intro a b ha hb
  have he : Bound s x y (fun i => a (x i)*b (y i)*f i) B := by
    intro u v hu hv
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (h _ _ (join ha hu) (join hb hv))
    intro i _
    ring
  simpa only [mul_ite,mul_zero] using weak he l hx hy

end LongTails.Proofs.PowerMarginTriangle

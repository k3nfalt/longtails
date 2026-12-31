import LongTails.Proofs.PowerMarginOrbitFactor

open Finset Real
open scoped BigOperators

namespace LongTails.Proofs.PowerMarginOrbit

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

variable (S : Finset ι) (f g : (ι → α) → ℝ) (x : Pair ι α) (i : ι)
variable [Fintype α] [Nonempty α]

open DuelingBinaryTesting PowerMarginPrivate

noncomputable def pressure (F : (ι → α) → ℝ) := ∑ x, exp (M F x)

lemma unary {J : Type} [Fintype J] (label : α → J)
    (G : J → (ι → α) → ℝ) (p : J → ℝ) (hp : ∀ j, 0 < p j) (h₁ : ∑ j, p j = 1)
    (hf : ∀ a, f a = G (label (a i)) a + 2*log (p (label (a i)))) :
    pressure f ≤ ∑ j, p j * pressure (G j) := by
  have hh (x : Pair ι α) (a : α) :
      half f x i a = p (label a)*half (G (label a)) x i a := by
    have he : avg (univ.erase i) f (put x i a a) =
        avg (univ.erase i) (G (label a)) (put x i a a)+2*log (p (label a)) := by
      unfold avg
      rw [← expect_const (s:=univ) (by exact univ_nonempty : (univ : Finset (ι → Bool)).Nonempty)
        (2*log (p (label a))),←expect_add_distrib]
      apply expect_congr rfl
      intro s _
      rw [hf]
      simp [put]
    rw [half,he,add_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      exp_add,exp_log (hp _),mul_comm]
    rfl
  unfold pressure
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j x => p j*exp (M (G j) x))]
  apply rows i
  intro x
  simp_rw [factor,hh]
  let a (j : J) := ∑ b, half (G j) x i b
  have ht : (∑ b, p (label b) * half (G (label b)) x i b) ≤ ∑ j, p j * a j := by
    unfold a
    simp_rw [mul_sum]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun j b => p j * half (G j) x i b)]
    exact sum_le_sum fun b _ => single_le_sum (f:=fun j => p j*half (G j) x i b)
      (fun j _ => mul_nonneg (hp j).le (exp_pos _).le) (mem_univ (label b))
  have hu : (∑ j, p j * a j)^2 ≤ ∑ j, p j * (a j)^2 := by
    let u := ∑ j, p j * a j
    have hv := sum_nonneg (s:=univ) fun j _ => mul_nonneg (hp j).le (sq_nonneg (a j-u))
    simp only [sub_sq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
      show ∀ j, p j*(2*a j*u) = p j*a j*(2*u) by intros; ring,←sum_mul,h₁] at hv
    dsimp [u] at hv
    linarith only [hv]
  have hh' : 0 ≤ ∑ b, p (label b)*half (G (label b)) x i b :=
    sum_nonneg fun b _ => mul_nonneg (hp _).le (exp_pos _).le
  refine le_trans ?_ (le_trans ((pow_le_pow_left₀ hh' ht 2).trans hu) ?_)
  · simp only [sq, sum_mul_sum]
    exact le_rfl
  · simp only [a,sq,sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl fun b _ => sum_comm)

end LongTails.Proofs.PowerMarginOrbit

import LongTails.Proofs.PowerMarginOrbitFactor

open Finset Real
open scoped BigOperators

namespace LongTails.Proofs.PowerMarginOrbit

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

variable (S : Finset ι) (f g : (ι → α) → ℝ) (x : Pair ι α) (i : ι)
variable [Fintype α] [Nonempty α]

lemma single (w v : α → ℝ) (hw : ∀ a, 0 < w a) :
    (∑ a, ∑ b, w a*w b*|v a|) ≤
      ∑ a, ∑ b, 3*(w a*w b*|(v a+v b)/2|) := by
  let T := ∑ a, w a
  have ht : 0 < T := sum_pos (fun a _ => hw a) univ_nonempty
  let u := ∑ a, w a*v a
  have ha (a) : T*|v a| ≤ (∑ b, w b*|v a+v b|)+|u| := by
    rw [←abs_of_pos ht,←abs_mul]
    have he : T*v a = (∑ b, w b*(v a+v b))-u := by
      simp [T,u,mul_add,sum_add_distrib,←sum_mul]
    rw [he]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    simpa only [abs_mul,abs_of_pos (hw _)] using
      abs_sum_le_sum_abs (fun b => w b*(v a+v b)) univ
  have hb : T*|u| ≤ ∑ a, ∑ b, w a*w b*|(v a+v b)/2| := by
    have he : T*u = ∑ a, ∑ b, w a*w b*((v a+v b)/2) := by
      have h (a b) : w a*w b*((v a+v b)/2) =
          (w a*v a*w b+w a*(w b*v b))/2 := by ring
      simp only [h,←sum_div,sum_add_distrib,←mul_sum,←sum_mul]
      unfold T u
      ring
    rw [←abs_of_pos ht,←abs_mul,he]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    simpa only [abs_mul,abs_of_pos (hw _)] using
      abs_sum_le_sum_abs (fun b => w a*w b*((v a+v b)/2)) univ
  have hh := sum_le_sum (s:=univ) fun a _ => mul_le_mul_of_nonneg_left (ha a) (hw a).le
  have he : (∑ a, ∑ b, w a*w b*|v a|) = ∑ a, w a*(T*|v a|) := by
    simp only [T,←sum_mul,←mul_sum,mul_assoc]
  rw [he]
  simp only [mul_add,sum_add_distrib,mul_sum,← mul_assoc] at hh
  rw [←sum_mul] at hh
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),←mul_div_assoc,←sum_div] at hb ⊢
  simp only [←mul_sum]
  unfold T at hb
  simp only [←mul_assoc]
  linarith only [hh,hb]

lemma strip (hi : i ∉ S) :
    (∑ x : Pair ι α, exp (M g x)*|avg S f x|) ≤
      3 * ∑ x, exp (M g x)*|avg (insert i S) f x| := by
  rw [mul_sum]
  apply rows i
  intro x
  simp_rw [factor,step _ _ _ _ hi,opposite]
  have hh := single (half g x i) (fun a => avg S f (put x i a a))
    (fun _ => exp_pos _)
  exact le_trans (le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    rw [first S f x i hi a b])) (hh.trans_eq (sum_congr rfl fun a _ =>
      sum_congr rfl fun b _ => by rw [first S f x i hi a b,first S f x i hi b a]))

end LongTails.Proofs.PowerMarginOrbit

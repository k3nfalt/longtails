import LongTails.Proofs.PowerMarginOrbitFund

open Finset Real
open scoped BigOperators

namespace LongTails.Proofs.PowerMarginOrbit

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

lemma orbit_average (f : (ι → α) → ℝ) : (𝔼 x, M f x) = 𝔼 a, f a := by
  have h := total univ f (fun _ => 0)
  simp only [M,expect_const_zero,exp_zero,one_mul,avg] at h
  simp only [mem_univ,ite_true] at h
  have he : (𝔼 x, M f x) = 𝔼 x : Pair ι α, f (fun i => (x i).1) := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
    exact congrArg (fun t => t / (Fintype.card (Pair ι α):ℝ)) h
  rw [he]
  let e := Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => α)
  rw [Fintype.expect_equiv e (fun x => f (fun i => (x i).1)) (fun p => f p.1) (fun _ => rfl),←univ_product_univ,
    expect_product]
  simp

lemma Fund.extract {f : (ι → α) → ℝ} {t : ℝ}
    (hf : Fund ((Fintype.card (Pair ι α):ℝ)*exp t) Set.univ f) :
    (𝔼 a, f a) ≤ t := by
  obtain ⟨g,hg,h⟩ := hf
  refine (expect_le_expect (g:=g) (fun x _ => h x (Set.mem_univ _))).trans ?_
  rw [←orbit_average]
  have he (x : Pair ι α) : exp t * (M g x-t+1) ≤ exp (M g x) := by
    simpa only [←exp_add,add_sub_cancel] using
      mul_le_mul_of_nonneg_left (add_one_le_exp (M g x-t)) (exp_pos t).le
  have hh := expect_le_expect (s:=univ) fun x _ => he x
  rw [←mul_expect,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,
    Fintype.expect_const,Fintype.expect_eq_sum_div_card (fun x => exp (M g x))] at hh
  have hl := hh.trans ((div_le_iff₀' (by positivity)).mpr hg)
  apply le_of_mul_le_mul_left _ (exp_pos t)
  linarith only [hl]

lemma Fund.below {f : (ι → α) → ℝ} {B t : ℝ}
    (hf : Fund B Set.univ f)
    (h : B ≤ (Fintype.card (Pair ι α):ℝ)*exp t) :
    (𝔼 a, f a) ≤ t := by
  obtain ⟨g,hg,hd⟩ := hf
  exact Fund.extract ⟨g,hg.trans h,hd⟩

end LongTails.Proofs.PowerMarginOrbit

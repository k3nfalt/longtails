import LongTails.Proofs.PowerMarginOrbitVariation

open Finset Real
open scoped BigOperators

namespace LongTails.Proofs.PowerMarginOrbit

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

open DuelingBinaryTesting PowerMarginPrivate

lemma price {r q : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/4) (hq : q ∈ Set.Icc (1/4:ℝ) (3/4))
    (x y z : ℝ) :
    exp (mix q x y + z - 8*r^2) * (1 + r*|x-y| - z) ≤ mix q (exp x) (exp y) := by
  let p := if 0 ≤ x-y then q+r else q-r
  have hp : p ∈ Set.Icc (0:ℝ) 1 := by
    unfold p
    split <;> constructor <;> linarith only [hr,hr',hq.1,hq.2]
  have he : (p-q)^2 = r^2 := by unfold p; split <;> ring
  have hm : mix q x y + r*|x-y| = mix p x y := by
    unfold p mix
    split
    next h => rw [abs_of_nonneg h]; ring
    next h => rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hb : 0 ≤ mix q (exp x) (exp y) := by
    unfold mix
    exact add_nonneg (mul_nonneg (by linarith only [hq.1]) (exp_pos _).le)
      (mul_nonneg (by linarith only [hq.2]) (exp_pos _).le)
  apply le_of_mul_le_mul_left _ (exp_pos (8*r^2))
  rw [←mul_assoc,←exp_add,show 8*r^2+(mix q x y+z-8*r^2)=mix q x y+z by ring]
  refine le_trans (mul_le_mul_of_nonneg_left
    (show 1+r*|x-y|-z ≤ exp (r*|x-y|-z) by linarith only [add_one_le_exp (r*|x-y|-z)])
    (exp_pos _).le) ?_
  rw [←exp_add,show mix q x y+z+(r*|x-y|-z)=mix p x y by linarith only [hm]]
  refine (PowerMarginPrivate.change hp hq).trans (mul_le_mul_of_nonneg_right ?_ hb)
  rw [he,add_comm]
  exact add_one_le_exp _

end LongTails.Proofs.PowerMarginOrbit

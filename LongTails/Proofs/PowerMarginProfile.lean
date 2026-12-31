import LongTails.Proofs.HsProfile
import LongTails.Proofs.PowerMarginFields
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv

open Real Set
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginProfile

open HsProfile

structure Curve where
  f : ℝ → ℝ
  g : ℝ → ℝ
  h : ℝ → ℝ
  first : ∀ t, HasDerivAt f (g t) t
  second : ∀ t, HasDerivAt g (h t) t

noncomputable def plus (P Q : Curve) : Curve where
  f t := P.f t + Q.f t
  g t := P.g t + Q.g t
  h t := P.h t + Q.h t
  first t := (P.first t).add (Q.first t)
  second t := (P.second t).add (Q.second t)

noncomputable def scale (a : ℝ) (P : Curve) : Curve where
  f t := a*P.f t
  g t := a*P.g t
  h t := a*P.h t
  first t := (P.first t).const_mul a
  second t := (P.second t).const_mul a

noncomputable def times (P Q : Curve) : Curve where
  f t := P.f t * Q.f t
  g t := P.g t * Q.f t + P.f t * Q.g t
  h t := P.h t * Q.f t + 2*P.g t*Q.g t + P.f t*Q.h t
  first t := (P.first t).mul (Q.first t)
  second t := by
    convert ((P.second t).mul (Q.first t)).add ((P.first t).mul (Q.second t)) using 1
    ring

noncomputable def cube (P : Curve) : Curve where
  f t := cut (P.f t)^3
  g t := 3 * cut (P.f t)^2 * P.g t
  h t := 6 * cut (P.f t) * (P.g t)^2 + 3*cut (P.f t)^2*P.h t
  first t := by
    simpa using! ((hasDerivAt_cut_pow 3 (by decide) _).comp t (P.first t))
  second t := by
    have hh : HasDerivAt (fun u => cut (P.f u)^2) (2*cut (P.f t)*P.g t) t := by
      simpa using! ((hasDerivAt_cut_pow 2 (by decide) _).comp t (P.first t))
    convert (hh.const_mul 3).mul (P.second t) using 1
    ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def ray (x v : E) (t : ℝ) := x + t • v

lemma move (x v : E) (t : ℝ) : HasDerivAt (ray x v) v t := by
  simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const v).const_add x)

noncomputable def affine (x v u : E) : Curve where
  f t := ⟪ray x v t,u⟫
  g _ := ⟪v,u⟫
  h _ := 0
  first t := by simpa using (move x v t).inner ℝ (hasDerivAt_const t u)
  second t := hasDerivAt_const _ _

noncomputable def radius (x v : E) : Curve where
  f t := ‖ray x v t‖^2
  g t := 2*⟪ray x v t,v⟫
  h _ := 2*‖v‖^2
  first t := (move x v t).norm_sq
  second t := by simpa [affine] using ((affine x v v).first t).const_mul 2

noncomputable def cap (x v : E) : Curve := cube {
    f := fun t => 1-4*(radius x v).f t
    g := fun t => -4*(radius x v).g t
    h := fun t => -4*(radius x v).h t
    first := fun t => by simpa using (((radius x v).first t).const_mul 4).const_sub 1
    second := fun t => ((radius x v).second t).const_mul (-4) }

noncomputable def bowl (x v : E) : Curve where
  f t := √(1+‖ray x v t‖^2)
  g t := ⟪ray x v t,v⟫/√(1+‖ray x v t‖^2)
  h t := (‖v‖^2*(1+‖ray x v t‖^2)-⟪ray x v t,v⟫^2)/(√(1+‖ray x v t‖^2))^3
  first t := by
    have he := (((radius x v).first t).const_add 1).sqrt
      (show 1+(radius x v).f t ≠ 0 by unfold radius; dsimp; positivity)
    convert he using 1 <;> try rfl
    simp only [radius]
    ring
  second t := by
    have he := (((radius x v).first t).const_add 1).sqrt
      (show 1+(radius x v).f t ≠ 0 by unfold radius; dsimp; positivity)
    convert ((affine x v v).first t).div he (by unfold radius; dsimp; positivity) using 1 <;> try rfl
    simp only [radius,affine,real_inner_self_eq_norm_sq]
    have hs := sq_sqrt (show 0 ≤ 1+‖ray x v t‖^2 by positivity)
    field_simp
    linear_combination -(‖v‖^2) * hs

end LongTails.Proofs.PowerMarginProfile

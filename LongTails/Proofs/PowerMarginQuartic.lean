import Mathlib.Algebra.Order.Chebyshev
import LongTails.Proofs.PowerMarginDual

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginQuartic

open PowerMarginForest PowerMarginPrefix PowerMarginReserve PowerMarginFibre PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} (F : Forest n E)

lemma tail (n : ℕ) (x : ℝ) :
    x^4 ≤ (8*(n+1))^4 + 8^4*(1/4:ℝ)^n * (exp x + exp (-x)) := by
  rcases le_total |x| (8*(n+1:ℝ)) with hx|hx
  · simpa only [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ x^4)] using (pow_le_pow_left₀ (abs_nonneg _) hx 4).trans
      (le_add_of_nonneg_right (show 0 ≤ 8^4*(1/4:ℝ)^n * (exp x + exp (-x)) by positivity))
  apply le_add_of_nonneg_of_le (by positivity)
  have ha : |x| ≤ 8*exp (|x|/8) := by linarith [add_one_le_exp (|x|/8)]
  have hb : (4:ℝ)^n ≤ exp (2*n) := by
    rw [mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]; nlinarith [add_one_le_exp (1:ℝ)]) _
  have hc : exp |x| ≤ exp x + exp (-x) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (exp_pos _).le
  rw [one_div,inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hd := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 4) hb (by positivity) (by positivity)
  rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ x^4),mul_pow,← exp_nat_mul,
    mul_assoc,← exp_add] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (by push_cast; linarith)).trans hc)
    (by positivity))

lemma moment {u : E} (hu : ‖u‖ = 1) (s : ℝ) :
    Integrable (fun x => exp (s * ⟪u,x⟫)) (stdGaussian E) ∧
    (∫ x, exp (s * ⟪u,x⟫) ∂stdGaussian E) = exp (s^2/2) := by
  have h := SymmetricReverseFisherGaussian.gaussian_projection u
  rw [hu,one_pow,toNNReal_one] at h
  have hl : HasLaw (fun x => ⟪u,x⟫) (gaussianReal 0 1) (stdGaussian E) :=
    ⟨by fun_prop,h⟩
  have he := mgf_gaussianReal hl s
  simp only [NNReal.coe_one,zero_mul,zero_add,one_mul] at he
  exact ⟨mgf_pos_iff.mp (by rw [he]; positivity),he⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma lower (t : Tape n) (x : E) : (1/4:ℝ)^n ≤ F.likelihood n t x := by
  conv_lhs => rw [← Fintype.card_fin n,← card_univ,← prod_const]
  unfold Forest.likelihood Trial.mass
  refine prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => ?_)
  split
  · exact (PowerMarginLogit.possible (polar _) _).1
  norm_num

lemma scalar (t : Tape n) {u : E} (hu : ‖u‖ = 1) :
    (∫ x, F.likelihood n t x * ⟪u,x⟫^4 ∂stdGaussian E) ≤
      (16*(n+1))^4 * weight F n t := by
  let L := F.likelihood n t
  let z (x : E) := ⟪u,x⟫
  have hL : Integrable L (stdGaussian E) := (F.post n le_rfl t).int
  have ha := moment hu 1
  have hb := moment hu (-1)
  simp only [one_mul,neg_one_mul,one_pow,neg_sq] at ha hb
  let c := 8^4*(1/4:ℝ)^n
  let b := (8*(n+1:ℝ))^4
  have hi := (hL.mul_const b).add ((ha.1.add hb.1).const_mul c)
  have hl : (1/4:ℝ)^n ≤ weight F n t := by
    simpa [L,weight] using integral_mono (integrable_const ((1/4:ℝ)^n)) hL (fun x => lower F t x)
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (present F n le_rfl t x).le (by positivity)) hi (ae_of_all _ ?_)) ?_
  swap
  · simp only [Pi.add_apply]
    have haa := (ha.1.add hb.1).const_mul c
    simp only [Pi.add_apply] at haa
    rw [integral_add (hL.mul_const _) haa,integral_mul_const,
      integral_const_mul,integral_add ha.1 hb.1,ha.2,hb.2]
    have hh : exp (1/2) ≤ 3 := le_trans (exp_le_exp.mpr (by norm_num : (1:ℝ)/2 ≤ 1))
      (by linarith [Real.exp_one_lt_d9])
    change weight F n t * b + c * _ ≤ _
    have hc := mul_le_mul (show c ≤ 8^4*weight F n t from
      mul_le_mul_of_nonneg_left hl (by norm_num)) (add_le_add hh hh)
      (by positivity) (by have := alive F n le_rfl t; positivity)
    have hn := mul_le_mul_of_nonneg_right (show 1 ≤ ((n:ℝ)+1)^4 from
      one_le_pow₀ (by simp)) (alive F n le_rfl t).le
    unfold b
    linarith only [hc,hn,alive F n le_rfl t]
  intro x
  simp only [Pi.add_apply]
  have h : L x ≤ 1 := (le_abs_self _).trans ((F.post n le_rfl t).hb x)
  refine (mul_le_mul_of_nonneg_left (tail n (z x)) (present F n le_rfl t x).le).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) h)

end LongTails.Proofs.PowerMarginQuartic

namespace LongTails.Proofs.PowerMarginQuartic

open PowerMarginForest PowerMarginPrefix PowerMarginReserve PowerMarginFibre PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} (F : Forest n E)

noncomputable def read (J : V →ₗᵢ[ℝ] E) := (LinearMap.adjoint J.toLinearMap).toContinuousLinearMap

lemma line (t : Tape n) (u : E) :
    Integrable (fun x => F.likelihood n t x * ⟪u,x⟫ ^ 4) (stdGaussian E) := by
  have h : MemLp (fun x => ⟪u,x⟫) (↑(4:ℕ)) (stdGaussian E) :=
    (IsGaussian.memLp_id _ _ (by simp)).const_inner _
  have he (z : ℝ) : ‖z‖^4 = z^4 := by rw [Real.norm_eq_abs,← abs_pow,abs_of_nonneg (by positivity)]
  apply weighted F _ n le_rfl t
  simpa only [he] using h.integrable_norm_pow (by decide)

lemma compress (t : Tape n) (J : V →ₗᵢ[ℝ] E) (U : Submodule ℝ V) :
    (∫ x, F.likelihood n t x * ‖U.starProjection (read J x)‖^4 ∂stdGaussian E) ≤
      (finrank ℝ U:ℝ)^2 * (16*(n+1))^4 * weight F n t := by
  let Y := basis U
  let u := fun i => J (Y i : V)
  let d := finrank ℝ U
  have he (x : E) : ‖U.starProjection (read J x)‖^4 ≤
      d * ∑ i, ⟪u i,x⟫^4 := by
    have hi i : ⟪Y i,U.orthogonalProjectionOnto (read J x)⟫ = ⟪u i,x⟫ := by
      change ⟪(Y i : V),U.starProjection (read J x)⟫ = _
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Y i).property]
      exact LinearMap.adjoint_inner_right J.toLinearMap _ _
    have hs := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i => ⟪u i,x⟫^2)
    rw [card_univ,Fintype.card_fin] at hs
    have hh : ∑ i, ⟪u i,x⟫^2 = ‖U.starProjection (read J x)‖^2 := by
      simp_rw [← hi,Y.sum_sq_inner_right]
      rfl
    rw [hh,← pow_mul] at hs
    simpa only [← pow_mul] using hs
  have hi := (integrable_finsetSum univ (fun i _ => line F t (u i))).const_mul (d:ℝ)
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (present F n le_rfl t x).le (by positivity)) hi (ae_of_all _ ?_))
  · rw [integral_const_mul,integral_finsetSum _ (fun i _ => line F t (u i))]
    have ht := sum_le_sum (s:=univ) fun i _ =>
      scalar F t (u:=u i) ((J.norm_map _).trans (Y.orthonormal.1 i))
    refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold d; ring
  intro x
  simp only [← mul_sum,mul_left_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_left (he x) (present F _ le_rfl t x).le

lemma fourth (A B : ℝ) :
    (A+B)^4 ≤ 8*(A^4+B^4) := by
  have h : (A+B)^2 ≤ 2*(A^2+B^2) := by nlinarith [sq_nonneg (A-B)]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (A^2-B^2)]

def Light (q : Tape n → E → V) (H : ℝ) :=
  ∀ t, Integrable (fun x => F.likelihood n t x * ‖q t x‖^4) (stdGaussian E) ∧
    (∫ x, F.likelihood n t x * ‖q t x‖^4 ∂stdGaussian E) ≤ H*weight F n t

lemma estimate (J : V →ₗᵢ[ℝ] E) (U : Tape n → Submodule ℝ V)
    {q : Tape n → E → V} (hq : Nice q)
    {B C r : ℝ}
    (hr : ∀ t, (finrank ℝ (U t) : ℝ) ≤ r)
    (hh : ∀ t x, ‖q t x‖ ≤ B*‖(U t).starProjection (read J x)‖+C) :
    Light F q (8*(B^4*r^2*(16*(n+1))^4+C^4)) := by
  intro t
  let P := (U t).starProjection.comp (read J)
  let L := F.likelihood n t
  let k := fun x => L x * ‖P x‖^4
  have hm : MemLp P (↑(4:ℕ)) (stdGaussian E) :=
    P.comp_memLp' (IsGaussian.memLp_id _ _ (by simp))
  have hi : Integrable k (stdGaussian E) :=
    weighted F (hm.integrable_norm_pow (by decide)) n le_rfl t
  have hi' : Integrable L (stdGaussian E) := (F.post n le_rfl t).int
  have hc := ((hi.const_mul (B^4)).add (hi'.mul_const (C^4))).const_mul 8
  have he (x : E) : L x * ‖q t x‖^4 ≤ 8 * (B^4*k x + L x * C^4) := by
    have h := (pow_le_pow_left₀ (norm_nonneg _) (hh t x) 4).trans (fourth _ _)
    refine (mul_le_mul_of_nonneg_left h (present F n le_rfl t x).le).trans_eq ?_
    unfold k P L; rw [ContinuousLinearMap.comp_apply]; ring
  constructor
  · refine hc.mono' ((likelihood_meas F n le_rfl t).mul
      ((hq t).aestronglyMeasurable.norm.pow 4)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (present F n le_rfl t x).le (by positivity))]
    exact he x
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (present F n le_rfl t x).le (by positivity)) hc (ae_of_all _ he)) ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (hi.const_mul _) (hi'.mul_const _),
    integral_const_mul,integral_mul_const]
  have h := (compress F t J (U t)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hr t) 2) (by positivity))
    (alive F n le_rfl t).le)
  rw [mul_assoc (8:ℝ),add_mul,mul_assoc (B^4*r^2),mul_assoc (B^4)]
  rw [mul_assoc (r^2)] at h
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
    (mul_comm _ _).le) (by norm_num)

end LongTails.Proofs.PowerMarginQuartic

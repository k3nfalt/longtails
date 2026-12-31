import LongTails.Proofs.PowerMarginPrediction
import LongTails.Proofs.PowerMarginMatrix
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

section

namespace LongTails.Proofs.PowerMarginHistory
open PowerMarginWindows PowerMarginPrediction DuelingBinaryTesting
open EuclideanGridNet Finset Real
open scoped RealInnerProductSpace

variable {Θ S J : Type*} [Fintype Θ] [Fintype J] {n : ℕ}
variable {E : Type*}

def hits (W : Point n →L[ℝ] Point n) (r : ℝ) (z : Point n × Point n) :=
  ‖z.1‖ ≤ 1 ∧ ‖W z.1 - z.2‖ ≤ r * Real.sqrt n / 4

open scoped Classical

noncomputable def mass (W : Point n →L[ℝ] Point n) (r μ : ℝ) (k : ℕ) :
    List (Point n × Point n) → List (Point n × Point n) → ℝ
  | [], l => if l.length = k ∧ separated r l ∧ ∀ z ∈ l, hits W r z then 1 else 0
  | z :: h, l => mass W r μ k h l + μ * mass W r μ k h (z :: l)

lemma mass_nonneg (W : Point n →L[ℝ] Point n) (r : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ)
    (h l : List (Point n × Point n)) : 0 ≤ mass W r μ k h l := by
  induction h generalizing l with
  | nil => rw [mass]; split <;> norm_num
  | cons z h ih => exact add_nonneg (ih l) (mul_nonneg hμ (ih _))

lemma mass_large (W : Point n →L[ℝ] Point n) (r : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ)
    (h l : List (Point n × Point n)) (hl : l.length = k) (hs : separated r l)
    (hh : ∀ z ∈ l, hits W r z) : 1 ≤ mass W r μ k h l := by
  induction h with
  | nil => rw [mass,ite_eq_left ⟨hl,hs,hh⟩]
  | cons z h ih => exact le_add_of_le_of_nonneg ih (mul_nonneg hμ (mass_nonneg _ _ hμ _ _ _))

lemma mass_bound (w : Θ → ℝ) (W : Θ → Point n →L[ℝ] Point n)
    {r : ℝ} (h : ∀ (l : List (Point n × Point n)), separated r l → ∀ t : Θ → Bool,
      (∀ i, t i → ∀ z ∈ l, hits (W i) r z) →
      (∑ i, if t i then w i else 0) ≤ exp (-(n:ℝ) * l.length / 2))
    {μ : ℝ} (hμ : 0 ≤ μ) {L : ℝ} (k : ℕ) (a l : List (Point n × Point n)) :
    ∑ i, w i * mass (W i) r μ k a l ≤
      exp ((k-l.length : ℝ)*L + (a.length:ℝ)*μ*exp (-L) - n*k/2) := by
  induction a generalizing l with
  | nil =>
    by_cases hl : l.length = k
    · by_cases hs : separated r l
      · have hh := h l hs (fun i => decide (∀ z ∈ l, hits (W i) r z))
          (fun _ hi => of_decide_eq_true hi)
        simpa [mass,hl,hs,mul_ite,neg_div] using hh
      · simp [mass,hs,(exp_pos _).le]
    · simp [mass,hl,(exp_pos _).le]
  | cons z a ih =>
    simp only [mass, mul_add, sum_add_distrib, mul_left_comm (w _) μ, ← mul_sum]
    refine (add_le_add (ih l) (mul_le_mul_of_nonneg_left (ih (z :: l)) hμ)).trans ?_
    let v := (k-l.length : ℝ)*L + (a.length:ℝ)*μ*exp (-L) - n*k/2
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show ((k:ℝ)-(l.length+1:ℝ))*L + a.length*μ*exp (-L) - n*k/2 = v + -L by unfold v; ring,
        show ((k:ℝ)-l.length)*L + (a.length+1:ℝ)*μ*exp (-L) - n*k/2 = v + μ*exp (-L) by unfold v; ring,
        exp_add,exp_add]
    exact le_trans (by unfold v; apply le_of_eq; ring)
      (mul_le_mul_of_nonneg_left (add_one_le_exp (μ*exp (-L))) (exp_pos v).le)

lemma rare_mass (w : Θ → ℝ) (hw : ∀ i, 0 ≤ w i) (W : Θ → Point n →L[ℝ] Point n)
    {r : ℝ} (h : ∀ (l : List (Point n × Point n)), separated r l → ∀ t : Θ → Bool,
      (∀ i, t i → ∀ z ∈ l, hits (W i) r z) →
      (∑ i, if t i then w i else 0) ≤ exp (-(n:ℝ) * l.length / 2))
    {μ : ℝ} (hμ : 0 ≤ μ) {L : ℝ} {N : ℕ} (hl : 2*N*μ*exp (-L) ≤ 1)
    (k : ℕ) (a : List (Point n × Point n)) (ha : a.length ≤ 2*N)
    (t : Θ → Bool) (ht : ∀ i, t i → 1/4 ≤ mass (W i) r μ k a []) :
    (∑ i, w i * (if t i then (1:ℝ) else 0)) ≤
      exp (k*L + 3 - n*k/2) := by
  have hb := mass_bound w W h hμ (L := L) k a []
  refine le_trans (b := 4 * ∑ i, w i * mass (W i) r μ k a []) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    split
    next hi => linarith only [ht i hi]
    next => exact mul_nonneg (by norm_num) (mass_nonneg _ _ hμ _ _ _)
  have hh : (a.length:ℝ) ≤ 2*N := by exact_mod_cast ha
  have hh' : (a.length:ℝ)*μ*exp (-L) ≤ 1 := le_trans (by gcongr) hl
  have hex : (4:ℝ) ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith only [exp_one_gt_d9]
  refine le_trans (mul_le_mul hex hb (sum_nonneg fun i _ =>
    mul_nonneg (hw i) (mass_nonneg _ _ hμ _ _ _)) (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp]
  simp only [List.length_nil,Nat.cast_zero]
  linarith only [hh']

lemma sparse_history (w : Θ → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i ≤ 1)
    (W : Θ → Point n →L[ℝ] Point n) {r : ℝ}
    (h : ∀ (l : List (Point n × Point n)), separated r l → ∀ t : Θ → Bool,
      (∀ i, t i → ∀ z ∈ l, hits (W i) r z) →
      (∑ i, if t i then w i else 0) ≤ exp (-(n:ℝ) * l.length / 2))
    (step : S → Bool → S) (p : Θ → S → ℝ) (test : Θ → S → Bool)
    (m₀ : E) (v : Θ → E → ℝ) {R : ℝ} (hv : ∀ i, v i m₀ ≤ R) (hnn : ∀ i m, 0 ≤ v i m)
    (u : S → E → J → Bool → E)
    (guess : S → E → ℝ) (hg : ∀ s m, guess s m ∈ Set.Icc (1/4 : ℝ) (3/4))
    {η δ : ℝ} (hη : 0 < η)
    (hd : ∀ i s m, δ < |p i s - guess s m| → ∃ j b t, 1 ≤ t ∧
      |p i s - guess s m| ≤ δ*t ∧ v i (u s m j b) + t*η^2 ≤ v i m)
    (k N : ℕ) (s : S)
    {μ L : ℝ} (hμ : 0 ≤ μ) (hl : 2*N*μ*exp (-L) ≤ 1)
    (ht : ∀ a, ∃ l : List (Point n × Point n), l.length ≤ 2*N ∧ ∀ i, test i a →
      1/4 ≤ mass (W i) r μ k l [])
    (hc : N * (8 * δ^2 + Fintype.card (J × Bool) * δ^2) + 8/η^2 * R +
      k * L + 9 ≤ (n:ℝ)*k/2) :
    (∑ i, w i * acceptance step (p i) (test i) N s) ≤ 1/16 := by
  let V := fun i m => 8/η^2 * v i m
  let c := 8 * δ^2 + Fintype.card (J × Bool) * δ^2
  let P := machine (fun s m (j : J × Bool) => u s m j.1 j.2) guess hg
    (fun _ => δ^2) (fun _ => sq_nonneg _)
  refine weighted_test w hw hw₁ P step p test V c ?_
    (B := exp (k*L + 3 - n*k/2)) (by positivity) ?_
    N s m₀ (v := 8/η^2 * R) ?_ ?_
  · intro i j z m
    have h := simulation_on (fun s m (j : J × Bool) => u s m j.1 j.2) guess hg
      (fun _ => δ^2) (fun _ => sq_nonneg _) step (p i) (test i) (V i) δ (fun _ _ _ => True)
      (fun _ a _ _ => mul_nonneg (by positivity) (hnn i a)) (fun _ _ _ _ _ => trivial)
      (fun _ a b _ h' => by
        obtain ⟨x,y,t,ht,he,hb⟩ := hd i a b h'
        refine ⟨(x,y),pay ht he ?_,fun _ => trivial⟩
        have h₁ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8/η^2)
        rw [mul_add, show 8/η^2*(t*η^2) = 8*t by field_simp] at h₁
        change 8*t ≤ 8/η^2 * v i b - 8/η^2 * v i (u a b x y)
        linarith only [h₁]) j z m trivial
    simpa only [P,c,sum_const,card_univ,nsmul_eq_mul] using h
  · intro a
    obtain ⟨l,hl',ht⟩ := ht a
    exact rare_mass w hw W h hμ hl k l hl' _ ht
  · intro i
    exact mul_le_mul_of_nonneg_left (hv i) (by positivity)
  · rw [← exp_add]
    refine (exp_le_exp.mpr (show (N:ℝ)*c + 8/η^2*R +
      (k*L + 3 - n*k/2) ≤ -6 by unfold c; linarith only [hc])).trans ?_
    rw [exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (6:ℝ) = ↑(6:ℕ)*1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6)

end LongTails.Proofs.PowerMarginHistory

end

section

open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Projection (R : E → E) : Prop where
  identity : ∀ x y, ⟪R x,R y⟫ = ⟪R x,y⟫

lemma start : Projection (id : E → E) := ⟨fun _ _ => rfl⟩

noncomputable def unit (x : E) := ‖x‖⁻¹ • x

noncomputable def remove (R : E → E) (u : E) (y : E) := R y - ⟪u,y⟫ • u

lemma remove_valid {R : E → E} (h : Projection R) {u : E} (hu : ‖u‖ = 1)
    (he : ∀ y, ⟪u,R y⟫ = ⟪u,y⟫) : Projection (remove R u) := by
  constructor
  intro x y
  have hh : ⟪R x,u⟫ = ⟪u,x⟫ := by rw [real_inner_comm, he]
  simp only [remove, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    h.identity, he, hh, real_inner_self_eq_norm_sq, hu]
  ring

lemma unit_facts {R : E → E} (h : Projection R) {x : E} (hx : 0 < ‖R x‖) :
    ‖unit (R x)‖ = 1 ∧ ⟪unit (R x),x⟫ = ‖R x‖ ∧
      (∀ y, ⟪unit (R x),R y⟫ = ⟪unit (R x),y⟫) ∧ remove R (unit (R x)) x = 0 := by
  have he : ⟪unit (R x),x⟫ = ‖R x‖ := by
    rw [unit, real_inner_smul_left, ← h.identity x x, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨?_, he, ?_, ?_⟩
  · simp [unit, norm_smul, hx.ne']
  · intro y
    rw [unit, real_inner_smul_left, h.identity, real_inner_smul_left]
  · rw [remove, he, unit, smul_smul, mul_inv_cancel₀ hx.ne', one_smul, sub_self]

end LongTails.Proofs.PowerMarginResidual

end

namespace LongTails.Proofs.PowerMarginMistakes

noncomputable def shift (η : ℝ) (b : Bool) := if b then η else -η

end LongTails.Proofs.PowerMarginMistakes

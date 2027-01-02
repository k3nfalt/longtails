import LongTails.Proofs.SignedMix
import LongTails.Proofs.SignedResidual

noncomputable section

open scoped RealInnerProductSpace
open Lower LongTails.Proofs.SignedRelay LongTails.Proofs.SignedGate
open LongTails.Proofs.SignedGrid

namespace LongTails.Proofs.SignedTests

def test (a : ℝ) (l : List ℝ) : ℝ := (residual a l)^2

lemma quad {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) : provides (test a) (2/a) := by
  let f (x : ℝ) := a/2 * x^2
  let g (x : ℝ) := a*x
  let x := Real.sqrt (2/a)
  have he (y : ℝ) (l : List ℝ) : evalSteps g y l = y * residual a l := by
    induction l generalizing y with
    | nil => simp [evalSteps, SignedGrid.residual]
    | cons t ts ih =>
      rw [evalSteps, ih, smul_eq_mul, show residual a (t::ts) = (1-t*a)*residual a ts from rfl]
      unfold g
      ring
  have hx : x^2 = 2/a := Real.sq_sqrt (by positivity)
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, f, g, x, ⟨?_,?_⟩,
    by simp [f], fun y => by unfold f; positivity, ?_, ?_⟩
  · intro y z
    unfold f g
    rw [re_inner]
    linarith [mul_nonneg ha.le (sq_nonneg (z-y))]
  · intro y z
    unfold g
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  · rw [Real.norm_eq_abs, sq_abs, hx]
  intro l
  rw [he, test]
  unfold f
  rw [mul_pow, hx, ← mul_assoc, show a/2 * (2/a) = 1 by field_simp, one_mul]

def grid (m : ℕ) (a b : ℝ) (h : List ℝ) : ℝ :=
  ∑ j ∈ nodes m, (b^2)⁻¹ * test (a*j^2) h

lemma grid_nonneg (m : ℕ) (a b : ℝ) (h : List ℝ) : 0 ≤ grid m a b h :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (sq_nonneg _)

lemma grid_budget {m : ℕ} {a b : ℝ} (ha : 0 < a) (hm : a*m^2 ≤ 1) :
    provides (grid m a b) (m * ((b^2)⁻¹ * (2/a))) := by
  have hh (j : ℕ) (hj : j ∈ nodes m) :
      provides (fun h => (b^2)⁻¹ * test (a*j^2) h) ((b^2)⁻¹ * (2/a)) := by
    obtain ⟨hl,hu⟩ := mem.mp hj
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast hl
    have hp : (0:ℝ) < j := by linarith
    have h2 : a*j^2 ≤ 1 := by exact le_trans (by gcongr) hm
    have hk : 2 / (a*j^2) ≤ 2/a := by
      exact div_le_div_of_nonneg_left (by norm_num) ha
        (le_mul_of_one_le_right ha.le (one_le_pow₀ h1))
    exact ((quad (by positivity) h2).scale (by positivity : 0 ≤ (b^2)⁻¹)).relax
      (mul_le_mul_of_nonneg_left hk (by positivity)) fun _ => le_rfl
  have he := provides.sum (nodes m) (fun j h => (b^2)⁻¹ * test (a*j^2) h)
    (fun _ => (b^2)⁻¹ * (2/a)) hh
  rw [Finset.sum_const, card, nsmul_eq_mul] at he
  exact he

lemma grid_pass {m : ℕ} {a b : ℝ} (hb : 0 < b) (h : List ℝ) (hg : grid m a b h ≤ 1) :
    ∀ j ∈ nodes m, |residual (a*j^2) h| ≤ b := by
  intro j hj
  have he : (b^2)⁻¹ * test (a*j^2) h ≤ 1 := (Finset.single_le_sum
    (f := fun i : ℕ => (b^2)⁻¹ * test (a*i^2) h)
    (fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)) hj).trans hg
  rw [inv_mul_le_iff₀ (by positivity), mul_one] at he
  exact le_of_sq_le_sq (by rw [sq_abs]; exact he) hb.le

def upper (m : ℕ) := grid m (1/(m:ℝ)^2) m

lemma upper_budget {m : ℕ} (hm : 0 < m) : provides (upper m) (2*m) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have he := grid_budget (m:=m) (a:=1/(m:ℝ)^2) (b:=m) (by positivity) (by
    rw [one_div, inv_mul_cancel₀ (by positivity)])
  exact he.relax (by field_simp; exact le_rfl) fun _ => le_rfl

lemma upper_pass {m : ℕ} (h : List ℝ) (hl : h.length < m) (hg : upper m h ≤ 1) :
    variation h ≤ 2*m^5*(m+1:ℝ) := by
  have hm : 0 < m := by omega
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have he := variation_bound (1/(m:ℝ)^2) m (by positivity) h hl (grid_pass hp h hg)
  refine he.trans ?_
  rw [one_div, div_inv_eq_mul]
  have h1 : (h.length:ℝ) ≤ m := by exact_mod_cast hl.le
  refine (mul_le_mul_of_nonneg_right h1
    (by positivity : 0 ≤ (m:ℝ) * (m * (2 * (m + (1:ℝ)))) * m^2)).trans_eq ?_
  ring

def lower (m : ℕ) (U : ℝ) := grid m (1/(2*U*m^3)) (1/(16*(m:ℝ)^2))

lemma lower_budget {m : ℕ} (hm : 0 < m) {U : ℝ} (hu : 1 ≤ U) :
    provides (lower m U) (1024*U*m^8) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu0 : 0 < U := by linarith
  have he := grid_budget (m:=m) (a:=1/(2*U*m^3)) (b:=1/(16*(m:ℝ)^2))
    (by positivity) (by field_simp; nlinarith)
  exact he.relax (by field_simp; linarith) fun _ => le_rfl

lemma lower_pass {m : ℕ} (hm : 0 < m) {U : ℝ} (hu : 0 < U)
    (h : List ℝ) (hg : lower m U h ≤ 1) : m * U ≤ volume U h := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact volume_bound (1/(2*U*m^3)) (1/(16*(m:ℝ)^2)) U (by positivity) hu h
    (by field_simp; linarith) (grid_pass (by positivity) h hg) (by field_simp; linarith)

end LongTails.Proofs.SignedTests

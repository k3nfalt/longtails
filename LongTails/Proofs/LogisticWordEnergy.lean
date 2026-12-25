import LongTails.Proofs.LogisticWordTurns

open Finset
open scoped RealInnerProductSpace
namespace LongTails.Proofs.LogisticVisits
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma dyadic {P : Finset ℕ} {k : ℕ} {m : ℝ} (hm : 0 < m) (sub : P ⊆ range k)
    {W : ℕ → ℝ} (hi : ∀ i ∈ P, W i < 2^(i+1)*m) :
    ∑ i ∈ P,W i ≤ 2*(2^k*m) := by
  have e : ∑ i ∈ P,(2:ℝ)^i ≤ 2^k := by
    exact_mod_cast (show (∑ i ∈ P,(2:ℕ)^i) ≤ 2^k from (bits_lt sub).le)
  calc
    _ ≤ ∑ i ∈ P, (2:ℝ)^i * (2*m) :=
      sum_le_sum fun i h => (hi i h).le.trans_eq (by rw [pow_succ]; ring)
    _ = (∑ i ∈ P,(2:ℝ)^i) * (2*m) := (sum_mul ..).symm
    _ ≤ (2:ℝ)^k * (2*m) := by gcongr
    _ = _ := by ring

lemma energy {P : Finset ℕ} {m : ℝ} (hm : 0 < m)
    {W D : ℕ → ℝ} (dp : ∀ i ∈ P, 0 < D i)
    (lo : ∀ i ∈ P, 2^i*m ≤ W i) (hi : ∀ i ∈ P, W i < 2^(i+1)*m)
    {V : ℕ → E} (est : ∀ i ∈ P, ∀ j ∈ P, ⟪V i,V j⟫ ≤ 2*D j*W j) :
    ‖∑ i ∈ P,(D i)⁻¹ • V i‖^2 ≤ 10*∑ i ∈ P,W i/D i := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | @insert i P less ih =>
    have ne : i ∉ P := fun h => (lt_irrefl i) (less i h)
    have mem := mem_insert_self i P
    have ip := dp i mem
    have sub := fun j (h : j ∈ P) => (mem_insert.mpr (.inr h) : j ∈ insert i P)
    have prev := ih (fun j h => dp j (sub j h)) (fun j h => lo j (sub j h))
      (fun j h => hi j (sub j h)) (fun a h b k => est a (sub a h) b (sub b k))
    have wt := (dyadic hm (show P ⊆ range i from fun j h => mem_range.mpr (less j h))
      (W:=W) (fun j h => hi j (sub j h))).trans (mul_le_mul_of_nonneg_left (lo i mem)
        (by norm_num : (0:ℝ) ≤ 2))
    have self : ‖(D i)⁻¹ • V i‖^2 ≤ 2*(W i/D i) := by
      rw [← real_inner_self_eq_norm_sq,real_inner_smul_left,real_inner_smul_right]
      field_simp
      linarith only [est i mem i mem]
    have cross : ⟪(D i)⁻¹ • V i,∑ j ∈ P,(D j)⁻¹ • V j⟫ ≤ 4*(W i/D i) := by
      rw [inner_sum]
      calc
        _ ≤ ∑ j ∈ P,(2/D i)*W j := by
          apply sum_le_sum; intro j hj
          have jp := dp j (sub j hj)
          rw [real_inner_smul_left,real_inner_smul_right]
          field_simp
          linarith only [est i mem j (sub j hj)]
        _ = (2/D i)*∑ j ∈ P,W j := (mul_sum ..).symm
        _ ≤ (2/D i)*(2*W i) := mul_le_mul_of_nonneg_left wt (by positivity)
        _ = _ := by ring
    rw [sum_insert ne,sum_insert ne,norm_add_sq_real]
    linarith only [self,cross,prev]

lemma ratio_sum {P : Finset ℕ} {m g κ : ℝ} (hm : 0 < m) (hg : 0 < g)
    (eq : g^2 = 1/κ) (hc : 0 < κ) {u : E} (hu : ‖u‖=1)
    {W D : ℕ → ℝ} (dp : ∀ i ∈ P, 0 < D i)
    (lo : ∀ i ∈ P, 2^i*m ≤ W i) (hi : ∀ i ∈ P, W i < 2^(i+1)*m)
    {V : ℕ → E} (est : ∀ i ∈ P, ∀ j ∈ P, ⟪V i,V j⟫ ≤ 2*D j*W j)
    (sep : ∀ i ∈ P, g*W i ≤ ⟪u,V i⟫) :
    ∑ i ∈ P,W i/D i ≤ 10*κ := by
  let S := ∑ i ∈ P,W i/D i
  let z := ∑ i ∈ P,(D i)⁻¹ • V i
  have low : g*S ≤ ‖z‖ := by
    apply le_trans _ ((real_inner_le_norm u z).trans_eq (by rw [hu,one_mul]))
    unfold S z; rw [mul_sum,inner_sum]
    apply sum_le_sum; intro i h
    rw [real_inner_smul_right]
    have := dp i h
    field_simp; exact sep i h
  change S ≤ _
  by_contra! h
  have sp : 0 < S := lt_trans (by positivity) h
  have sq := (pow_le_pow_left₀ (by positivity) low 2).trans (energy hm dp lo hi est)
  rw [mul_pow,eq,one_div,inv_mul_eq_div,div_le_iff₀ hc] at sq
  change S^2 ≤ 10*S*κ at sq
  nlinarith only [sq,mul_lt_mul_of_pos_left h sp]

end LongTails.Proofs.LogisticVisits

import LongTails.Proofs.PowerMarginImpulse

open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginTally

open PowerMarginTriangle PowerMarginImpulse

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {T : Type*} [Fintype T] {n l : ℕ} {A B z : ℝ} {a b : Fin n → V}

noncomputable def form (c : Fin n → T → ℝ) (m : Fin n → Fin n → T → ℝ)
    (i j : Fin n) := ∑ k, ∑ t, c k t * m k i t * m k j t

noncomputable def tally (c : Fin n → T → ℝ) (m : Fin n → Fin n → T → ℝ) (u : ℕ → ℝ) :=
  ∑ k, ∑ t, c k t * (combine u (fun i => m k i t))^2

lemma expand (c : Fin n → T → ℝ) (m : Fin n → Fin n → T → ℝ) (u : ℕ → ℝ) :
    tally c m u = ∑ p : Fin n × Fin n, u p.1*u p.2 * form c m p.1 p.2 := by
  unfold form tally
  simp only [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun p : Fin n × Fin n => fun k =>
    ∑ t, u p.1 * u p.2 * (c k t * m k p.1 t * m k p.2 t))]
  apply sum_congr rfl
  intro k _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp only [sq,combine,Fintype.sum_prod_type,sum_mul,mul_sum,smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {c : Fin n → T → ℝ} {m : Fin n → Fin n → T → ℝ}

lemma upper (hl : n ≤ 2^l) (ha : Checked a A) (hb : Checked b B)
    (he : ∀ i j, i ≤ j → ⟪a i,b j⟫ = z * form c m i j)
    {u : ℕ → ℝ} (hu : Test u) :
    z * tally c m u ≤ (2*l+1)*(A*B) := by
  have hr := rectangle ha hb u hu
  have hx (p : Fin n × Fin n) (_ : p ∈ univ) := p.1.isLt.trans_le hl
  have hy (p : Fin n × Fin n) (_ : p ∈ univ) := p.2.isLt.trans_le hl
  have ht := weak hr l hx hy
  have hs := strict hr l hx hy
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))] at hs
  have hh := add_le_add ht hs
  rw [← sum_add_distrib] at hh
  rw [expand,mul_sum]
  refine le_trans (le_of_eq ?_) (hh.trans_eq (by ring))
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  change z*(u i*u j*form c m i j) =
    (if i.val ≤ j.val then u i*u j*⟪a i,b j⟫ else 0) +
    (if j.val < i.val then u j*u i*⟪a j,b i⟫ else 0)
  rcases le_or_gt i j with h|h
  · rw [ite_eq_left (show i.val ≤ j.val from h),ite_eq_right (show ¬ j.val < i.val from
      not_lt.mpr h),he i j h]; ring
  have hf : form c m j i = form c m i j :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [ite_eq_right (show ¬ i.val ≤ j.val from not_le.mpr h),
    ite_eq_left (show j.val < i.val from h),he j i h.le,hf]; ring

lemma charge (hl : n ≤ 2^l) (ha : Checked a A) (hb : Checked b B)
    (he : ∀ i j, i ≤ j → ⟪a i,b j⟫ = z * form c m i j)
    {u : ℕ → ℝ} (hu : Test u) :
    |z * tally c m u| ≤ (2*l+1)*(A*B) := by
  refine abs_le.mpr ⟨?_,upper hl ha hb he hu⟩
  have hn : Checked (fun i => -a i) A := by
    intro v hv
    simp only [combine,smul_neg,sum_neg_distrib,norm_neg]
    exact ha _ hv
  have hh := upper (m:=m) (c:=c) (z:=-z) hl hn hb
    (fun i j h => by rw [inner_neg_left,he i j h,neg_mul]) hu
  linarith

end LongTails.Proofs.PowerMarginTally

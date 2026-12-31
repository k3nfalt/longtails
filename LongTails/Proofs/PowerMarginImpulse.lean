import LongTails.Proofs.PowerMarginTriangle

open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginImpulse

open PowerMarginTriangle

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {n l : ℕ}

noncomputable def combine (u : ℕ → ℝ) (a : Fin n → V) :=
  ∑ i : Fin n, u i • a i

def Checked (a : Fin n → V) (M : ℝ) :=
  ∀ u : ℕ → ℝ, Test u → ‖combine u a‖ ≤ M

noncomputable def largest (a : Fin n → V) :=
  sSup ((fun u => ‖combine u a‖) '' {u | Test u})

lemma largest_nonneg (a : Fin n → V) : 0 ≤ largest a :=
  Real.sSup_nonneg (by rintro _ ⟨u,_,rfl⟩; exact norm_nonneg _)

lemma check_max (a : Fin n → V) : Checked a (largest a) := by
  intro u hu
  apply le_csSup _ (show ‖combine u a‖ ∈ ((fun u => ‖combine u a‖) '' {u | Test u})
    from ⟨u,hu,rfl⟩)
  refine ⟨∑ i, ‖a i‖,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (norm_sum_le univ (fun i : Fin n => v i • a i)).trans (sum_le_sum fun i _ => by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hv i))

lemma check_bound {a : Fin n → V} {M : ℝ} (h : Checked a M) :
    largest a ≤ M := by
  refine csSup_le ⟨_,fun _ => 0,by intro; norm_num,rfl⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  exact h u hu

variable {a b : Fin n → V} {c : Fin n → W} {A B C : ℝ}

lemma rectangle (ha : Checked a A) (hb : Checked b B) (u : ℕ → ℝ) (hu : Test u) :
    Bound (univ : Finset (Fin n × Fin n)) (fun p => p.1.val) (fun p => p.2.val)
      (fun p => u p.1*u p.2*⟪a p.1,b p.2⟫) (A*B) := by
  intro r s hr hs
  let x := combine (fun i => u i*r i) a
  let y := combine (fun i => u i*s i) b
  have hx : ‖x‖ ≤ A := ha _ (join hu hr)
  have hy : ‖y‖ ≤ B := hb _ (join hu hs)
  apply le_trans _ ((real_inner_le_norm x y).trans
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)))
  simp only [Fintype.sum_prod_type,x,y,combine,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

lemma gram (a : Fin n → V) (u : ℕ → ℝ) :
    ‖combine u a‖^2 =
      ∑ p : Fin n × Fin n, u p.1*u p.2*⟪a p.1,a p.2⟫ := by
  simp only [← real_inner_self_eq_norm_sq,Fintype.sum_prod_type,combine,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,mul_assoc]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm (a i)]

lemma impulse {l : ℕ} (hl : n ≤ 2^l) (hb : Checked b B) (hc : Checked c C)
    (h : ∀ i j : Fin n, i ≤ j → ⟪a i,a j⟫ = ⟪c i,c j⟫ + ⟪a i,b j⟫) :
    Checked a (C + (2*l+1)*B) := by
  have h₀ : Test (fun _ => 0) := by intro; norm_num
  have hB := (norm_nonneg _).trans (hb _ h₀)
  have hC := (norm_nonneg _).trans (hc _ h₀)
  let M := largest a
  let L := (2*l+1:ℝ)*B
  have hm : 0 ≤ M := largest_nonneg _
  have hL : 0 ≤ L := by unfold L; positivity
  have bound : Checked a (√(C^2+L*M)) := by
    intro u hu
    have hr := rectangle (check_max a) hb u hu
    have hx (p : Fin n × Fin n) (_ : p ∈ univ) := p.1.isLt.trans_le hl
    have hy (p : Fin n × Fin n) (_ : p ∈ univ) := p.2.isLt.trans_le hl
    have ht := weak hr l hx hy
    have hs := strict hr l hx hy
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))] at hs
    apply le_sqrt_of_sq_le
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hc u hu) 2
    have he := add_le_add (add_le_add hh ht) hs
    rw [gram c u,← sum_add_distrib,← sum_add_distrib] at he
    rw [gram]
    refine le_trans ?_ (he.trans (le_of_eq (by unfold L M; ring)))
    apply sum_le_sum
    rintro ⟨i,j⟩ _
    change u i * u j * ⟪a i,a j⟫ ≤ (u i * u j * ⟪c i,c j⟫ + if i.val ≤ j.val then u i * u j * ⟪a i,b j⟫ else 0) + if j.val < i.val then u j * u i * ⟪a j,b i⟫ else 0
    rcases le_or_gt i j with he | he
    · rw [ite_eq_left (show i.val ≤ j.val from he),ite_eq_right
        (show ¬ j.val < i.val from not_lt.mpr he),h _ _ he]
      exact le_of_eq (by ring)
    rw [ite_eq_right (show ¬ i.val ≤ j.val from not_le.mpr he),ite_eq_left
      (show j.val < i.val from he),real_inner_comm (a j) (a i),real_inner_comm (c j) (c i),h _ _ he.le]
    exact le_of_eq (by ring)
  have hh : M ≤ √(C^2+L*M) := check_bound bound
  have he := (le_sqrt hm (by positivity)).mp hh
  have hm' : M ≤ C+L := by
    by_contra! h'
    nlinarith only [he,mul_lt_mul_of_pos_right h' (by linarith : 0 < M),
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hL).trans h'.le) hC]
  exact fun u hu => (check_max a u hu).trans hm'


def Family (D : Fin n → V →ₗ[ℝ] W) (B : ℝ) :=
  ∀ x, Checked (fun i => D i x) (B*‖x‖)

lemma Checked.nonneg (ha : Checked a A) : 0 ≤ A :=
  (norm_nonneg _).trans (ha (fun _ => 0) (by intro; norm_num))

lemma Checked.mono (ha : Checked a A) (h : A ≤ B) : Checked a B :=
  fun u hu => (ha u hu).trans h

lemma Checked.add (ha : Checked a A) (hb : Checked b B) :
    Checked (fun i => a i+b i) (A+B) := by
  intro u hu
  simpa only [combine,smul_add,sum_add_distrib] using
    (norm_add_le _ _).trans (add_le_add (ha u hu) (hb u hu))

lemma Checked.operator {D : Fin n → V →ₗ[ℝ] W} (hl : n ≤ 2^l) (ha : Checked a A)
    (hd : Family D B) (hB : 0 ≤ B) :
    Checked (fun j => ∑ i, if i ≤ j then D j (a i) else 0) ((l+1)*(B*A)) := by
  intro u hu
  let y := combine u (fun j => ∑ i, if i ≤ j then D j (a i) else 0)
  have hr : Bound (univ : Finset (Fin n × Fin n)) (fun p => p.1.val) (fun p => p.2.val)
      (fun p => u p.2 * ⟪D p.2 (a p.1), y⟫) (B*A*‖y‖) := by
    intro r s hr hs
    let x := combine r a
    have hx : ‖x‖ ≤ A := ha r hr
    let z := combine (fun i => u i*s i) (fun i => D i x)
    have hz : ‖z‖ ≤ B*A := (hd x _ (join hu hs)).trans (by gcongr)
    refine le_trans ?_ ((real_inner_le_norm z y).trans
      (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
    simp only [Fintype.sum_prod_type,z,x,combine,map_sum,map_smul,sum_inner,
      real_inner_smul_left,mul_sum]
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  have hx (p : Fin n × Fin n) (_ : p ∈ univ) := p.1.isLt.trans_le hl
  have hy (p : Fin n × Fin n) (_ : p ∈ univ) := p.2.isLt.trans_le hl
  have hh := weak hr l hx hy
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with he|he
  · rw [← he]
    have := ha.nonneg
    positivity
  apply le_of_mul_le_mul_right _ he
  rw [← sq,← real_inner_self_eq_norm_sq,mul_assoc]
  refine le_trans (le_of_eq ?_) hh
  conv_lhs => lhs; unfold y combine
  simp only [sum_inner,real_inner_smul_left,
    Fintype.sum_prod_type,mul_sum,Fin.le_def]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp

end LongTails.Proofs.PowerMarginImpulse

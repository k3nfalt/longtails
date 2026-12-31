import LongTails.Proofs.PowerMarginMatrix

open Real Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginLogBook

open PowerMarginMatrix PowerMarginWindows
open EuclideanGridNet
open SubGaussianNetProbability

variable {n : ℕ}

abbrev Entry (n : ℕ) := Point n × Point n

noncomputable def live (l : List (Entry n)) : Submodule ℝ (Point n) :=
  (Submodule.span ℝ (Prod.fst '' {z | z ∈ l}))ᗮ

noncomputable def put (l : List (Entry n)) (z : Entry n) : Entry n :=
  let c := 16/‖(live l).starProjection z.1‖
  (c • z.1,(c*scale n) • z.2)

noncomputable def encode : List (Entry n) → List (Entry n)
  | [] => []
  | z::l => put (encode l) z :: encode l

lemma length (l : List (Entry n)) : (encode l).length = l.length := by
  induction l <;> simp [encode, *]

lemma member {l : List (Entry n)} {v : Point n} :
    v ∈ live l ↔ ∀ z ∈ l, ⟪v,z.1⟫ = 0 := by
  constructor
  · intro hv z hz
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hv _
      (Submodule.subset_span ⟨z,hz,rfl⟩))
  intro h
  rw [live,Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,hx,rfl⟩ := hz
    exact inner_eq_zero_symm.mpr (h x hx)
  | zero => exact inner_zero_left _
  | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
  | smul _ _ _ ha => rw [real_inner_smul_left,ha,mul_zero]

lemma nested (l : List (Entry n)) (z : Entry n) : live (z::l) ≤ live l :=
  fun _ h => member.mpr fun y hy => member.mp h y (List.mem_cons_of_mem _ hy)

lemma small_rank (l : List (Entry n)) : Module.finrank ℝ (live l)ᗮ ≤ l.length := by
  classical
  rw [live,Submodule.orthogonal_orthogonal]
  have he : Prod.fst '' {z | z ∈ l} = ↑(l.toFinset.image Prod.fst) := by
    ext x
    simp [Set.mem_image]
  rw [he]
  apply (finrank_span_le_card _).trans
  rw [Finset.toFinset_coe]
  exact Finset.card_image_le.trans (List.toFinset_card_le l)

lemma fresh {l : List (Entry n)} {z : Entry n}
    (hl : separated 1 l) (he : 0 < ‖(live l).starProjection z.1‖) :
    separated 1 (put l z::l) := by
  let y := (live l).starProjection z.1
  have hy : y ∈ live l := Submodule.starProjection_apply_mem _ _
  have ht : ⟪y,z.1⟫ = ‖y‖^2 := by
    have hs := Submodule.starProjection_inner_eq_zero (K:=live l) z.1 y hy
    rw [inner_sub_left,real_inner_comm y z.1] at hs
    change ⟪y,z.1⟫ - ⟪y,y⟫ = 0 at hs
    rw [real_inner_self_eq_norm_sq] at hs
    linarith
  refine ⟨hl,‖y‖⁻¹ • y,?_,?_,member.mp ((live l).smul_mem _ hy)⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr he).le,inv_mul_cancel₀ he.ne']
  change 16*1 ≤ ⟪‖y‖⁻¹ • y,(16/‖y‖) • z.1⟫
  rw [real_inner_smul_left,real_inner_smul_right,ht]
  have hp : 0 < ‖y‖ := he
  field_simp
  exact le_rfl

noncomputable def model (g : Fin n → Point n) :=
  (scale n)⁻¹ • ContinuousLinearMap.adjoint (columnOperator g)

lemma model_le (hn : 1 ≤ n) {g : Fin n → Point n} (hg : ‖columnOperator g‖ ≤ scale n) :
    ‖model g‖ ≤ 1 := by
  rw [model,norm_smul,ContinuousLinearMap.adjoint.norm_map,
    Real.norm_of_nonneg (inv_pos.mpr (scale_pos hn)).le,inv_mul_le_iff₀ (scale_pos hn),mul_one]
  exact hg

def failure (A : Point n →L[ℝ] Point n) (l : List (Entry n)) (z : Entry n) :=
  1024*‖A z.1-z.2‖ < ‖(live l).starProjection z.1‖

def Bad (A : Point n →L[ℝ] Point n) : List (Entry n) → Prop
  | [] => True
  | z::l => Bad A l ∧ failure A (encode l) z

lemma apart {A : Point n →L[ℝ] Point n} {l : List (Entry n)} (h : Bad A l) :
    separated 1 (encode l) := by
  induction l with
  | nil => exact True.intro
  | cons z l ih =>
    rw [Bad] at h
    exact fresh (ih h.1) (lt_of_le_of_lt (by positivity) h.2)

lemma fit (hn : 1 ≤ n) (g : Fin n → Point n) (l : List (Entry n)) (z : Entry n)
    (hf : failure (model g) l z) :
    ‖ContinuousLinearMap.adjoint (columnOperator g) (put l z).1 - (put l z).2‖ ≤ √n/2 := by
  let c := ‖(live l).starProjection z.1‖
  have hc : 0 < c := lt_of_le_of_lt (by positivity) hf
  have he : ContinuousLinearMap.adjoint (columnOperator g) (put l z).1 - (put l z).2 =
      ((16/c)*scale n) • (model g z.1 - z.2) := by
    have ha := (scale_pos hn).ne'
    simp only [put,model,c,map_smul,smul_apply,smul_sub,smul_smul,mul_assoc,
      mul_inv_cancel₀ ha,mul_one]
  rw [he,norm_smul,Real.norm_of_nonneg (mul_pos (by positivity) (scale_pos hn)).le]
  change 1024*‖model g z.1-z.2‖ < c at hf
  rw [scale]
  field_simp
  linarith only [hf]

lemma observed (hn : 1 ≤ n) (g : Fin n → Point n) (l : List (Entry n))
    (hf : Bad (model g) l) :
    1 ≤ screen 1 (fun z : Point n => z.ofLp) (encode l) g := by
  apply screen_hit
  intro z hz
  have hh : ‖ContinuousLinearMap.adjoint (columnOperator g) z.1 - z.2‖ ≤ √n/2 := by
    induction l with
    | nil => simp [encode] at hz
    | cons y l ih =>
      rw [Bad] at hf
      rw [encode,List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact fit hn g _ _ hf.2
      exact ih hf.1 hz
  have ht := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [EuclideanSpace.real_norm_sq_eq,div_pow,sq_sqrt (Nat.cast_nonneg _)] at ht
  simp only [PiLp.sub_apply,dual_entry] at ht
  norm_num only [div_one, one_pow]
  linarith only [ht]

open Classical in
noncomputable def cost (l : List (Entry n)) (g : Fin n → Point n) :=
  if separated 1 (encode l) then screen 1 (fun z : Point n => z.ofLp) (encode l) g else 0

lemma cost_nonneg (l : List (Entry n)) (g : Fin n → Point n) : 0 ≤ cost l g := by
  unfold cost
  split
  · exact screen_nonneg _ _ _ _
  exact le_rfl

lemma cost_int (l : List (Entry n)) : Integrable (cost l) (rows n) := by
  unfold cost
  by_cases h : separated 1 (encode l)
  · simp only [ite_eq_left h]
    exact screen_integrable _ _
  simp only [ite_eq_right h]
  exact integrable_zero _ _ _

lemma cost_bound (l : List (Entry n)) :
    (∫ g, cost l g ∂rows n) ≤ exp (-(n:ℝ)*l.length/2) := by
  unfold cost
  by_cases h : separated 1 (encode l)
  · simp only [ite_eq_left h]
    rw [rows,← length l]
    exact screen_integral zero_lt_one (fun z : Point n => z.ofLp) (encode l) h
  simp only [ite_eq_right h,integral_zero]
  exact (exp_pos _).le

open Classical in
lemma avoid {S T : Type} [Fintype S] [Fintype T] (w : S → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1) {k : ℕ} (L : S → T → List (Entry n))
    (hl : ∀ i j, (L i j).length = k) (hn : 1 ≤ n)
    (ht : (Fintype.card T:ℝ)*exp (-(n:ℝ)*k/2) ≤ 1/64) :
    ∃ A : Point n →L[ℝ] Point n, ‖A‖ ≤ 1 ∧
      (∑ i, if ∃ j, Bad A (L i j) then w i else 0) ≤ 1/16 := by
  let C (g) := ∑ i, w i * ∑ j, cost (L i j) g
  have hi (i) := integrable_finsetSum (s:=Finset.univ)
    (fun j _ => cost_int (L i j))
  have hc : Integrable C (rows n) :=
    integrable_finsetSum _ (fun i _ => (hi i).const_mul _)
  have hp (i g) : 0 ≤ ∑ j, cost (L i j) g :=
    Finset.sum_nonneg fun _ _ => cost_nonneg _ _
  have hr : (∫ g, C g ∂rows n) ≤ 1/64 := by
    unfold C
    rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (w i))]
    calc
      _ ≤ ∑ i, w i * (1/64) := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_const_mul,integral_finsetSum _ (fun j _ => cost_int (L i j))]
        apply mul_le_mul_of_nonneg_left _ (hw i)
        apply (Finset.sum_le_sum fun j _ => cost_bound (L i j)).trans
        simpa only [hl,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using ht
      _ = _ := by rw [← Finset.sum_mul,hw',one_mul]
  have he := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun g => Finset.sum_nonneg
      (fun i _ => mul_nonneg (hw i) (hp i g))) hc (1/16)
  have hgood : ∃ g : Fin n → Point n, ‖columnOperator g‖ ≤ scale n ∧ C g ≤ 1/16 := by
    by_contra! h
    have hs : (Set.univ : Set (Fin n → Point n)) ⊆
        {g | scale n < ‖columnOperator g‖} ∪ {g | 1/16 ≤ C g} :=
      fun g _ => or_iff_not_imp_left.mpr fun hh => (h g (le_of_not_gt hh)).le
    have hh := ((measureReal_mono (μ:=rows n) hs).trans (measureReal_union_le _ _)).trans
      (add_le_add (operator_tail hn) le_rfl)
    rw [probReal_univ] at hh
    linarith only [he,hr,hh]
  obtain ⟨g,hg,hg'⟩ := hgood
  refine ⟨model g,model_le hn hg,le_trans ?_ hg'⟩
  apply Finset.sum_le_sum
  intro i _
  split
  · next h =>
      obtain ⟨j,hj⟩ := h
      apply le_mul_of_one_le_right (hw i)
      apply le_trans _ (Finset.single_le_sum (fun j _ => cost_nonneg (L i j) g) (Finset.mem_univ j))
      rw [cost,ite_eq_left (apart hj)]
      exact observed hn _ _ hj
  exact mul_nonneg (hw i) (hp i g)

end LongTails.Proofs.PowerMarginLogBook

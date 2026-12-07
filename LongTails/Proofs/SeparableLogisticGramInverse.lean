import LongTails.Proofs.SeparableLogisticBoxInverse

open LongTails.Proofs.SeparableLogisticBoxInverse
open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticGramInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def off (K : ι → ι → ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, K i j*q j

lemma off_lower (K : ι → ι → ℝ) (q : ι → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hq : ∀ j, 0 ≤ q j) (i j : ι) (h : j ≠ i) : K i j*q j ≤ off K q i := by
  exact Finset.single_le_sum (fun k _ => mul_nonneg (hK i k) (hq k)) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)

lemma off_upper (K : ι → ι → ℝ) (q : ι → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (i : ι) {d : ℝ} (hq : ∀ j ≠ i, q j ≤ d) :
    off K q i ≤ (∑ j ∈ Finset.univ.erase i,K i j)*d := by
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left (hq k (Finset.mem_erase.mp hk).1) (hK i k)

lemma off_lip (K : ι → ι → ℝ) (q v : ι → ℝ) (hK : ∀ i j, 0 ≤ K i j) (i : ι) :
    |off K q i-off K v i| ≤ (∑ j ∈ Finset.univ.erase i,K i j)*‖q-v‖ := by
  unfold off
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum _)
  intro k _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hK i k)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (q-v) k) (hK i k)

lemma inverse (K : ι → ι → ℝ) (v : ι → ℝ) (j : ι)
    {s a B d D E : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ha : 0 < a) (hB : 0 < B)
    (hd : 0 < d) (hD : 0 ≤ D) (hv : ∀ i, 0 ≤ v i) (hdj : d ≤ v j)
    (htop : v j+D ≤ 1/2) (hK : ∀ i k, 0 ≤ K i k)
    (hsum : ∀ i, (∑ k ∈ Finset.univ.erase i,K i k) ≤ 1-s)
    (hcross : ∀ i ≠ j, a ≤ K i j)
    (hE : E=Real.log (2/d)/B) (hsmall : E ≤ d/2)
    (hghost : Real.exp (-(B*(a*d/4))) ≤ D) (hroom : D ≤ a*d/4)
    (hLip : 8 ≤ B*d*s) (hLip' : 4*B*D ≤ 1) :
    ∃ q : ι → ℝ,
      (∀ i, q i = Real.sigmoid (-(B*(v i-q i+off K q i)))) ∧
      v j-E ≤ q j ∧ q j ≤ v j+D ∧
      (∀ i ≠ j, q i ≤ D) ∧ (∀ i, 0 ≤ v i-q i+off K q i) := by
  let l := fun i => if i=j then v j-E else 0
  let u := fun i => if i=j then v j+D else D
  let w := fun (q : ι → ℝ) i => v i-q i+off K q i
  let F := fun (q : ι → ℝ) i => if i=j then v j+off K q j-odds (q j)/B else Real.sigmoid (-(B*w q i))
  have hE₀ : 0 ≤ E := by
    rw [hE]; apply div_nonneg _ hB.le; apply Real.log_nonneg
    rw [le_div_iff₀ hd]; linarith
  have hlu : l ≤ u := by intro i; by_cases hi : i=j <;> (simp [l,u,hi,hD]; try linarith)
  have bounds {q : ι → ℝ} (hq : q ∈ Set.Icc l u) :
      (v j-E ≤ q j ∧ q j ≤ v j+D) ∧ (∀ i ≠ j, 0 ≤ q i ∧ q i ≤ D) := by
    refine ⟨⟨by simpa [l] using hq.1 j,by simpa [u] using hq.2 j⟩,?_⟩
    exact fun i hi => ⟨by simpa [l,hi] using hq.1 i,by simpa [u,hi] using hq.2 i⟩
  have pos {q : ι → ℝ} (hq : q ∈ Set.Icc l u) (i : ι) : 0 ≤ q i := by
    by_cases hij : i=j
    · subst i; linarith [(bounds hq).1.1]
    · exact ((bounds hq).2 i hij).1
  have hqj {q : ι → ℝ} (hq : q ∈ Set.Icc l u) : q j ∈ Set.Icc (d/2) (1/2 : ℝ) :=
    ⟨by linarith [(bounds hq).1.1],((bounds hq).1.2).trans htop⟩
  have low {q : ι → ℝ} (hq : q ∈ Set.Icc l u) (i : ι) (hi : i ≠ j) : a*d/4 ≤ w q i := by
    have h₁ := off_lower K q hK (pos hq) i j (Ne.symm hi)
    have h₂ := mul_le_mul (hcross i hi) (hqj hq).1 (by positivity) (hK i j)
    dsimp only [w]; linarith [hv i,((bounds hq).2 i hi).2]
  have oddsBounds {q : ι → ℝ} (hq : q ∈ Set.Icc l u) : 0 ≤ odds (q j) ∧ odds (q j) ≤ Real.log (2/d) := by
    have hpos : 0 < q j := by linarith [(hqj hq).1]
    refine ⟨Real.log_nonneg ((le_div_iff₀ hpos).mpr (by linarith [(hqj hq).2])),?_⟩
    apply Real.log_le_log (div_pos (by linarith [(hqj hq).2]) hpos)
    rw [div_le_div_iff₀ hpos hd]
    nlinarith [(hqj hq).1,mul_nonneg hd.le hpos.le]
  have fields {q : ι → ℝ} (hq : q ∈ Set.Icc l u) :
      v j-E ≤ F q j ∧ F q j ≤ v j+D := by
    have h₁ : 0 ≤ off K q j := Finset.sum_nonneg (fun k _ => mul_nonneg (hK j k) (pos hq k))
    have h₂ := off_upper K q hK j (fun k hk => ((bounds hq).2 k hk).2)
    have hh := mul_le_mul_of_nonneg_right (hsum j) hD
    have hl := div_le_div_of_nonneg_right (oddsBounds hq).2 hB.le
    simp only [F,ite_eq_left rfl]
    constructor <;> linarith [div_nonneg (oddsBounds hq).1 hB.le,mul_nonneg hs.le hD]
  have hmap : Set.MapsTo F (Set.Icc l u) (Set.Icc l u) := by
    intro q hq
    have h (i : ι) (hi : i ≠ j) : Real.sigmoid (-(B*w q i)) ≤ D :=
      (sigmoid_neg_le_exp _).trans ((Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (low hq i hi) hB.le))).trans hghost)
    constructor
    · intro i; by_cases hi : i=j
      · subst i; simpa [l] using (fields hq).1
      · simpa [l,F,hi] using Real.sigmoid_nonneg (-(B*w q i))
    · intro i; by_cases hi : i=j
      · subst i; simpa [u] using (fields hq).2
      · simpa [u,F,hi] using h i hi
  have d₁ : 2/(d/2)/B ≤ s/2 := by
    rw [div_le_iff₀ hB,div_le_iff₀ (by positivity)]; nlinarith
  have hnorm (q r : ι → ℝ) (i : ι) : |q i-r i| ≤ ‖q-r‖ := norm_le_pi_norm (q-r) i
  have lips (q : ι → ℝ) (hq : q ∈ Set.Icc l u) (r : ι → ℝ) (hr : r ∈ Set.Icc l u) (i : ι) :
      |F q i-F r i| ≤ (1-s/2)*‖q-r‖ := by
    have ho (k : ι) := (off_lip K q r hK k).trans (mul_le_mul_of_nonneg_right (hsum k) (norm_nonneg _))
    by_cases hij : i=j
    · subst i
      have hh := (odds_lip (by positivity) (hqj hq) (hqj hr)).trans
        (mul_le_mul_of_nonneg_left (hnorm q r j) (by positivity))
      have hdiv := div_le_div_of_nonneg_right hh hB.le
      have heq : F q j-F r j = (off K q j-off K r j)-(odds (q j)-odds (r j))/B := by simp [F]; ring
      rw [heq]; apply (abs_sub _ _).trans
      rw [abs_div,abs_of_pos hB]
      have hmul := mul_le_mul_of_nonneg_right d₁ (norm_nonneg (q-r))
      linarith only [ho j,hdiv,hmul,show (2/(d/2)*‖q-r‖)/B=(2/(d/2)/B)*‖q-r‖ by ring]
    · simp only [F,ite_eq_right hij]
      have hil (v' : ι → ℝ) (hh : v' ∈ Set.Icc l u) : -(B*w v' i) ≤ -(B*(a*d/4)) :=
        neg_le_neg (mul_le_mul_of_nonneg_left (low hh i hij) hB.le)
      have hw : |w q i-w r i| ≤ 2*‖q-r‖ := by
        rw [show w q i-w r i=(off K q i-off K r i)-(q i-r i) by dsimp [w]; ring]
        apply (abs_sub _ _).trans
        linarith [ho i,hnorm q r i,mul_nonneg hs.le (norm_nonneg (q-r))]
      have ht := sigmoid_tail_lip (hil q hq) (hil r hr)
      rw [show -(B*w q i)- -(B*w r i) = -B*(w q i-w r i) by ring,abs_mul,abs_neg,abs_of_pos hB] at ht
      have hb := mul_le_mul hghost (mul_le_mul_of_nonneg_left hw hB.le)
        (mul_nonneg hB.le (abs_nonneg _)) hD
      have hz := mul_le_mul_of_nonneg_right hLip' (norm_nonneg (q-r))
      nlinarith only [ht,hb,hz,mul_le_mul_of_nonneg_right hs' (norm_nonneg (q-r))]
  obtain ⟨q,hq,hF⟩ := box_fixed l u hlu F hmap (by linarith) (by linarith) lips
  have hqpos : 0 < q j := by linarith [(hqj hq).1]
  have hj' := congrFun hF j
  simp only [F,ite_eq_left rfl] at hj'
  have hj : B*w q j=odds (q j) := by
    have he := div_mul_cancel₀ (odds (q j)) hB.ne'
    dsimp only [w]; nlinarith only [he,congrArg (fun z : ℝ => z*B) hj']
  refine ⟨q,?_,(bounds hq).1.1,(bounds hq).1.2,fun i hi => ((bounds hq).2 i hi).2,?_⟩
  · intro i
    by_cases hi : i=j
    · subst i
      change q j=Real.sigmoid (-(B*w q j))
      rw [hj,Real.sigmoid_def,neg_neg,odds,Real.exp_log (div_pos (by linarith [(hqj hq).2]) hqpos)]
      field_simp
      ring
    · simpa [F,w,hi] using (congrFun hF i).symm
  · intro i; by_cases hi : i=j
    · subst i; change 0 ≤ w q j
      exact nonneg_of_mul_nonneg_right (hj.trans_ge (oddsBounds hq).1) hB
    · exact (by positivity : 0 ≤ a*d/4).trans (low hq i hi)

end LongTails.Proofs.SeparableLogisticGramInverse

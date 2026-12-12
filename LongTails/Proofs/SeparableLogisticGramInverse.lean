import LongTails.Proofs.SeparableLogisticFourPoint.FourBox
import LongTails.Proofs.SeparableLogisticBoxInverse

open LongTails.Proofs.SeparableLogisticBoxInverse
open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticGramInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def off (K : ι → ι → ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, K i j*q j

omit [DecidableEq ι] in
lemma box_fixed_subtype (l u : ι → ℝ) (hlu : l ≤ u)
    (f : C(Set.Icc l u, Set.Icc l u)) : ∃ q, f q = q := by
  let box := Set.Icc (0 : ι → ℝ) 1
  let q (x : box) (i : ι) := l i+x.val i*(u i-l i)
  have inside (x : box) : q x ∈ Set.Icc l u := by
    refine ⟨fun i => le_add_of_nonneg_right (mul_nonneg (x.property.1 i) (sub_nonneg.mpr (hlu i))),?_⟩
    intro i
    dsimp only [q]
    linarith only [mul_le_mul_of_nonneg_right (show x.val i ≤ 1 from x.property.2 i) (sub_nonneg.mpr (hlu i))]
  let Q (x : box) : Set.Icc l u := ⟨q x,inside x⟩
  have qc : Continuous q := continuous_pi fun i =>
    continuous_const.add (((continuous_apply i).comp continuous_subtype_val).mul continuous_const)
  have Qc : Continuous Q := qc.subtype_mk _
  let G (x : box) (i : ι) := (f (Q x)).val i-q x i
  have gc : Continuous G := (continuous_subtype_val.comp (f.continuous.comp Qc)).sub qc
  obtain ⟨x,hx⟩ := SeparableLogisticBoxShooting.zero G gc
    (by intro x i hi; apply sub_nonneg.mpr
        exact (show q x i=l i by simp [q,hi]).le.trans ((f (Q x)).property.1 i))
    (by intro x i hi; apply sub_nonpos.mpr
        exact ((f (Q x)).property.2 i).trans_eq (by dsimp only [q]; rw [hi]; ring))
  exact ⟨Q x,Subtype.ext (funext fun i => sub_eq_zero.mp (hx i))⟩

omit [DecidableEq ι] in
lemma box_fixed_continuous (l u : ι → ℝ) (hlu : l ≤ u) (F : (ι → ℝ) → (ι → ℝ))
    (hmap : Set.MapsTo F (Set.Icc l u) (Set.Icc l u))
    (hcont : ∀ q ∈ Set.Icc l u, ∀ i, ContinuousAt (fun r => F r i) q) :
    ∃ q ∈ Set.Icc l u, F q = q := by
  let f (q : Set.Icc l u) : Set.Icc l u := ⟨F q.val,hmap q.property⟩
  have fc : Continuous f := Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x =>
    continuousAt_pi.mpr fun i => (hcont x.val x.property i).comp continuous_subtype_val.continuousAt) _
  obtain ⟨q,fix⟩ := box_fixed_subtype l u hlu ⟨f,fc⟩
  exact ⟨q.val,q.property,congrArg Subtype.val fix⟩

lemma continuousAt_odds {x : ℝ} (hx : 0 < x) (hu : x < 1) : ContinuousAt odds x := by
  unfold odds
  exact ((continuousAt_const.sub continuousAt_id).div continuousAt_id hx.ne').log
    (div_pos (sub_pos.mpr hu) hx).ne'

lemma continuous_off (K : ι → ι → ℝ) (i : ι) : Continuous (fun q => off K q i) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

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
  have _ := hs'
  have _ := hLip
  have _ := hLip'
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
  obtain ⟨q,hq,hF⟩ := box_fixed_continuous l u hlu F hmap (by
    intro q hq i
    by_cases hi : i=j
    · simp only [F, ite_eq_left hi]
      have ho := (continuousAt_odds (by linarith [(hqj hq).1] : 0 < q j)
        (by linarith [(hqj hq).2])).comp (f := fun r : ι → ℝ => r j) (continuous_apply j).continuousAt
      exact (continuousAt_const.add (continuous_off K j).continuousAt).sub (ho.div_const B)
    · simp only [F, ite_eq_right hi]
      exact (continuous_sigmoid.comp ((continuous_const.mul
        ((continuous_const.sub (continuous_apply i)).add (continuous_off K i))).neg)).continuousAt)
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

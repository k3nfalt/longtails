import LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticSimplexParameters

variable {ι : Type*} [Fintype ι]

noncomputable def mean (v : ι → ℝ) : ℝ := (∑ i, v i)/(Fintype.card ι : ℝ)

noncomputable def averageCoefficient (s g : ℝ) (v : ι → ℝ) : ℝ :=
  (s+g^2-2*mean v)/(s-(Fintype.card ι : ℝ)*g^2)

noncomputable def coefficient (a s g : ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  averageCoefficient s g v - 2*(v i-mean v)/(1+a)

lemma mean_bound {v : ι → ℝ} {D : ℝ} (hv : (∑ i, |v i|) ≤ D) :
    |mean v| ≤ D/(Fintype.card ι : ℝ) := by
  unfold mean
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card ι) : 0 ≤ (Fintype.card ι : ℝ))]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hv) (Nat.cast_nonneg _)

lemma centered_sum {v : ι → ℝ} (hr : 0 < Fintype.card ι) :
    ∑ i, (v i-mean v) = 0 := by
  have hr' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp [mean,Finset.sum_sub_distrib]; field_simp; ring

lemma sum_coeff {v : ι → ℝ} (hr : 0 < Fintype.card ι) (a s g : ℝ) :
    ∑ i, coefficient a s g v i = (Fintype.card ι : ℝ)*averageCoefficient s g v := by
  simp only [coefficient,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,
    centered_sum hr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_zero,zero_div,sub_zero]

lemma coefficient_cross {a s g : ℝ} {v : ι → ℝ} (hr : 0 < Fintype.card ι)
    (hs : s=1-((Fintype.card ι : ℝ)-1)*a) (hd : s-(Fintype.card ι : ℝ)*g^2 ≠ 0)
    (ha : 1+a ≠ 0) (i : ι) :
    g^2-(1+a)*coefficient a s g v i+(a+g^2)*(∑ j, coefficient a s g v j) = 2*v i-s := by
  rw [sum_coeff hr]
  have he := div_mul_cancel₀ (s+g^2-2*mean v) hd
  change averageCoefficient s g v*(s-(Fintype.card ι : ℝ)*g^2) = _ at he
  have h' := congrArg (fun z : ℝ => z*averageCoefficient s g v) hs
  unfold coefficient
  rw [mul_sub,show (1+a)*(2*(v i-mean v)/(1+a)) = 2*(v i-mean v) by field_simp]
  linarith only [h',he]

lemma average_control {s g D : ℝ} {v : ι → ℝ}
    (hr : 1 ≤ (Fintype.card ι : ℝ)) (hs : 0 < s) (hg : 0 < g)
    (hnorm : (Fintype.card ι : ℝ)*s = 1/4)
    (hgeom : (Fintype.card ι : ℝ)*g^2 ≤ s/6)
    (hv : (∑ i, |v i|) ≤ D) (hD : D ≤ ((Fintype.card ι : ℝ)*g^2/s)/4096) :
    ((Fintype.card ι : ℝ)*g^2/s)/2 ≤ averageCoefficient s g v-1 ∧
      averageCoefficient s g v ≤ 3/2 := by
  let r := (Fintype.card ι : ℝ)
  have hρ : 0 < r := by dsimp [r]; linarith
  have hden : 0 < s-r*g^2 := by change 0 < s-(Fintype.card ι : ℝ)*g^2; linarith
  have hV := mean_bound hv
  have hbar : |mean v| ≤ r*g^2/1024 := by
    apply hV.trans
    apply (div_le_iff₀ hρ).mpr
    have h₁ := (le_div_iff₀ (show (0:ℝ)<4096 by norm_num)).mp hD
    have h₂ := (le_div_iff₀ hs).mp h₁
    change D*4096*s ≤ r*g^2 at h₂
    change r*s = 1/4 at hnorm
    have hh := mul_le_mul_of_nonneg_right h₂ hρ.le
    have h₃ := congrArg (fun z : ℝ => 4096*D*z) hnorm
    nlinarith only [hh,h₃]
  change r*g^2/s/2 ≤ (s+g^2-2*mean v)/(s-r*g^2)-1 ∧ (s+g^2-2*mean v)/(s-r*g^2) ≤ _
  have hgs : g^2 ≤ r*g^2 := by nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg g)]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hden]
    have hscale : (r*g^2/s/2)*(s-r*g^2) ≤ (r*g^2/s/2)*s :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg g]) (by positivity)
    have he : (r*g^2/s/2)*s = r*g^2/2 := by field_simp
    linarith [(abs_le.mp hbar).2,sq_nonneg g]
  · rw [div_le_iff₀ hden]
    change r*g^2 ≤ s/6 at hgeom
    linarith [(abs_le.mp hbar).1]

lemma coeff_control {a s g D : ℝ} {v : ι → ℝ}
    (hr : 1 ≤ (Fintype.card ι : ℝ)) (hs : 0 < s) (hg : 0 < g) (ha : 0 ≤ a)
    (hnorm : (Fintype.card ι : ℝ)*s=1/4) (hgeom : (Fintype.card ι : ℝ)*g^2 ≤ s/6)
    (hv : (∑ i, |v i|) ≤ D) (hD : D ≤ ((Fintype.card ι : ℝ)*g^2/s)/4096) (i : ι) :
    ((Fintype.card ι : ℝ)*g^2/s)/4 ≤ coefficient a s g v i-1 := by
  obtain ⟨hav,_⟩ := average_control hr hs hg hnorm hgeom hv hD
  have hV := mean_bound hv
  have hD₀ : 0 ≤ D := (Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (v j))).trans hv
  have hr' : (0:ℝ)<Fintype.card ι := by linarith
  have hh : |mean v| ≤ D := hV.trans ((div_le_iff₀ hr').mpr (by nlinarith [mul_le_mul_of_nonneg_right hr hD₀]))
  have hi : |v i| ≤ D := (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)).trans hv
  have hd : 2*(v i-mean v)/(1+a) ≤ 4*D := by
    rw [div_le_iff₀ (by linarith : 0 < 1+a)]
    nlinarith [(abs_le.mp hh).1,(abs_le.mp hi).2,mul_nonneg hD₀ ha]
  unfold coefficient
  linarith

end LongTails.Proofs.SeparableLogisticSimplexParameters

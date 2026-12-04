import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticPeriodicLaunch

variable {ι:Type*} [Fintype ι]

noncomputable def helper (m:ι→ℝ) (B k g:ℝ) (G:ι→ι→ℝ) (bias:ι→ℝ) (i:ι) : ℝ :=
  (2*bias i/B-(∑j,m j*G j i)-g^2)/k

lemma launch (m:ι→ℝ) {B k g:ℝ} (bp:0<B) (kp:0<k) (G:ι→ι→ℝ) (bias:ι→ℝ) (i:ι) :
    B/2*((∑j,m j*G j i)+k*helper m B k g G bias i+g^2)=bias i := by
  unfold helper;field_simp;ring

lemma helper_bound (m:ι→ℝ) {B k g v M:ℝ} (bp:0<B) (kp:0<k)
    (mn:∀j,0≤m j) (mt:∑j,m j≤M) (G:ι→ι→ℝ) (bias:ι→ℝ) (b:∀j,|bias j|≤v)
    (norm:∀i j,|G i j|≤1) (i:ι) :
    |helper m B k g G bias i|≤(2*v/B+M+g^2)/k := by
  unfold helper;rw [abs_div,abs_of_pos kp];apply div_le_div_of_nonneg_right _ kp.le
  have vec:|∑j,m j*G j i|≤M := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (Finset.sum_le_sum (fun j _=>?_)) mt
    rw [abs_mul,abs_of_nonneg (mn _)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm j i) (mn j)
  have adj:|2*bias i/B|≤2*v/B := by
    rw [abs_div,abs_mul,abs_of_pos bp,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (b _) (by norm_num)) bp.le
  have one:=abs_sub (2*bias i/B) (∑j,m j*G j i)
  have two:=abs_sub (2*bias i/B-(∑j,m j*G j i)) (g^2)
  rw [abs_of_nonneg (sq_nonneg g)] at two
  linarith only [adj,vec,one,two]

lemma helper_diff (m:ι→ℝ) {B k g V M Z:ℝ} (bp:0<B) (kp:0<k) (mn:∀j,0≤m j) (mt:∑j,m j≤M)
    (G H:ι→ι→ℝ) (b e:ι→ℝ) (db:∀j,|b j-e j|≤V) (dg:∀i j,|G i j-H i j|≤Z) (zn:0≤Z) (i:ι) :
    |helper m B k g G b i-helper m B k g H e i|≤(2*V/B+M*Z)/k := by
  have eq:helper m B k g G b i-helper m B k g H e i=
      (2*(b i-e i)/B-(∑j,m j*(G j i-H j i)))/k:=by
    unfold helper;simp_rw [mul_sub,Finset.sum_sub_distrib];ring
  rw [eq,abs_div,abs_of_pos kp];apply div_le_div_of_nonneg_right _ kp.le
  apply (abs_sub _ _).trans
  have vec:|∑j,m j*(G j i-H j i)|≤M*Z := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun j _=>(show |m j*(G j i-H j i)|≤m j*Z by rw [abs_mul,abs_of_nonneg (mn _)];exact mul_le_mul_of_nonneg_left (dg _ _) (mn _)))).trans
    rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right mt zn
  rw [abs_div,abs_mul,abs_of_pos bp,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (db i) (by norm_num)) bp.le) vec

lemma separator_start {g B k:ℝ} (m:ι→ℝ) :
    B/2*((∑i,m i*g^2)+k*g^2+g^2)=(B*((∑i,m i)+k+1))*g^2/2 := by rw [←Finset.sum_mul];ring

lemma safe_helper (m:ι→ℝ) {B k g M I:ℝ} (bp:0<B) (mn:∀j,0≤m j) (mt:∑j,m j≤M) (x:ι→ℝ)
    (xn:∀i,-1≤x i) :
    B*(k-M)/2-I≤B/2*(k+(∑j,m j*x j)+g^2)-I := by
  have val:-(∑j,m j)≤(∑j,m j*x j) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_le_sum;intro j _
    nlinarith only [mul_le_mul_of_nonneg_left (xn j) (mn j)]
  nlinarith only [mul_le_mul_of_nonneg_left val bp.le,mul_le_mul_of_nonneg_left mt bp.le,mul_nonneg bp.le (sq_nonneg g)]

end LongTails.Proofs.SeparableLogisticPeriodicLaunch

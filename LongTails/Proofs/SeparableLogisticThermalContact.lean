import LongTails.Proofs.SeparableLogisticThermalPair
import Mathlib.Analysis.SpecialFunctions.Sigmoid

namespace LongTails.Proofs.SeparableLogisticThermalContact

lemma singleton {B l m : ℝ} (bp : 0<B) (lp : 0<l) (mp : 0<m) (k : ℕ) (v : ℕ→ℝ)
    (positive : ∀ j<k,0≤v j) (active : ∀ j<k,m≤Real.sigmoid (-(v j)))
    (moves : ∀ j<k,B*l^2*Real.sigmoid (-(v j))/2≤v (j+1)-v j) :
    (k:ℝ)≤1+4/(m*B*l^2) := by
  have paid (j : ℕ) (hj : j<k) : B*l^2/4≤Real.exp (v (j+1))-Real.exp (v j) := by
    have mass : 1/2≤Real.exp (v j)*Real.sigmoid (-(v j)) := by
      rw [Real.sigmoid_def,neg_neg,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
      linarith only [Real.one_le_exp_iff.mpr (positive j hj)]
    have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v (j+1)-v j)) (Real.exp_pos (v j)).le
    rw [←Real.exp_add,add_sub_cancel] at a
    nlinarith only [a,mul_le_mul_of_nonneg_left (moves j hj) (Real.exp_pos (v j)).le,
      mul_le_mul_of_nonneg_left mass (by positivity : 0≤B*l^2)]
  have cost (n : ℕ) (hn : n≤k) : (n:ℝ)*(B*l^2/4)≤Real.exp (v n)-Real.exp (v 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ];linarith only [ih (by omega),paid n (by omega)]
  cases k with
  | zero => simp only [Nat.cast_zero]; positivity
  | succ k =>
    have q := active k (Nat.lt_succ_self k)
    rw [Real.sigmoid_def,neg_neg,inv_eq_one_div,le_div_iff₀ (by positivity)] at q
    rw [Nat.cast_succ]
    have cap := cost k (Nat.le_succ k)
    have final : (k:ℝ)≤4/(m*B*l^2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left cap mp.le,q,mul_pos mp (Real.exp_pos (v 0)),mp]
    linarith only [final]

lemma shifted_cap {a b R : ℝ} (bp : 0<b) (order : b≤a) :
    SeparableLogisticThermalPair.harmonic a b*((R+Real.log (a/b))/a+R/b)≤R+1 := by
  let h := SeparableLogisticThermalPair.harmonic a b
  have ap := bp.trans_le order
  have d : 0<a+b := by positivity
  have S := SeparableLogisticThermalPair.scale bp order
  change 0<h ∧ b/2≤h ∧ h/a+h/b=1 at S
  have product : h/a*(a/b)=a/(a+b) := by dsimp only [h,SeparableLogisticThermalPair.harmonic];field_simp
  have U : h/a*Real.log (a/b)≤1 := by
    have hi := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ap bp)) (div_nonneg S.1.le ap.le)
    have upper : a/(a+b)≤1 := (div_le_one d).mpr (by linarith only [bp])
    nlinarith only [hi,product,upper,div_nonneg S.1.le ap.le]
  change h*((R+Real.log (a/b))/a+R/b)≤R+1
  calc
    _=(h/a+h/b)*R+h/a*Real.log (a/b) := by ring
    _≤_ := by rw [S.2.2,one_mul];linarith only [U]

lemma duration {a b B δ m : ℝ} (bp : 0<b) (order : b≤a) (pos : 0<B) (dp : 0<δ)
    (mp : 0<m) {k : ℕ} (x y : ℕ→ℝ) (clean : ∀ j<k,0≤x j+y j)
    (advance : ∀ j<k,δ*(a*Real.sigmoid (-(B*a*x j))+b*Real.sigmoid (-(B*b*y j)))/2≤
      x (j+1)+y (j+1)-(x j+y j))
    (cap : B*(x k+y k)≤(Real.log (16/m)+Real.log (a/b))/a+Real.log (16/m)/b) :
    B*m*b^2*δ*k≤128*Real.exp 1 := by
  let h := SeparableLogisticThermalPair.harmonic a b
  have S := SeparableLogisticThermalPair.scale bp order
  change 0<h ∧ b/2≤h ∧ _ at S
  have paid := SeparableLogisticThermalPair.expense bp order pos dp x y clean advance
  change (k:ℝ)*(B*h*δ*b/4)≤Real.exp (B*h*(x k+y k))-Real.exp (B*h*(x 0+y 0)) at paid
  have logcap := (mul_le_mul_of_nonneg_left cap S.1.le).trans (shifted_cap bp order)
  have ex : Real.exp (B*h*(x k+y k))≤(16/m)*Real.exp 1 := by
    rw [←Real.exp_log (by positivity : 0<16/m),←Real.exp_add]
    apply Real.exp_le_exp.mpr
    change h*(B*(x k+y k))≤_ at logcap
    linarith only [logcap]
  have eq : m*(16/m*Real.exp 1)=16*Real.exp 1 := by field_simp
  have upper := mul_le_mul_of_nonneg_left ex mp.le
  rw [eq] at upper
  nlinarith only [mul_le_mul_of_nonneg_left paid mp.le,upper,
    mul_pos mp (Real.exp_pos (B*h*(x 0+y 0))),
    mul_le_mul_of_nonneg_right S.2.1 (by positivity : 0≤m*(k:ℝ)*B*δ*b)]

end LongTails.Proofs.SeparableLogisticThermalContact

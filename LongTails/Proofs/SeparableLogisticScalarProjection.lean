import LongTails.Proofs.SeparableLogisticScalarStretch
namespace LogisticRenewal.Isotonic
noncomputable section
variable {ι : Type*} [Fintype ι] [Preorder ι]

lemma stationary {A V : ℝ} (vp : 0≤V) (bound : ∀ s : ℝ, 0≤s → s≤1 → 2*s*A≤s^2*V) : A≤0 := by
  by_contra! ha
  by_cases v : V≤A
  · have z:=bound 1 zero_le_one le_rfl
    linarith
  have pos : 0<V:=lt_trans ha (lt_of_not_ge v)
  have s:=bound (A/V) (div_nonneg ha.le vp) ((div_le_one pos).mpr (le_of_not_ge v))
  field_simp [pos.ne'] at s
  nlinarith [sq_pos_of_pos ha]

lemma projected (a t u : ι→ℝ) (tn : ∀ i,0≤t i) (to' : Monotone t)
    (un : ∀ i,0≤u i) (uo : Monotone u)
    (best : ∀ z : ι→ℝ, (∀ i,0≤z i) → Monotone z → charge a z≤charge a t) :
    charge a u + ∑ i, (a i*(u i-t i))^2≤charge a t := by
  let A:=∑ i, (1-a i*t i)*(a i*(u i-t i))
  let V:=∑ i, (a i*(u i-t i))^2
  let mix (s : ℝ) (i : ι):=(1-s)*t i+s*u i
  have poly s : charge a (mix s)=charge a t+2*s*A-s^2*V := by
    dsimp only [charge,A,V,mix]
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro i _;dsimp [contact];ring
  have deriv : A≤0 := by
    apply stationary (V:=V) (Finset.sum_nonneg (fun i _=>sq_nonneg _))
    intro s hs h1
    have left : 0≤1-s:=sub_nonneg.mpr h1
    have leq:=best (mix s) (fun i=>add_nonneg (mul_nonneg left (tn i)) (mul_nonneg hs (un i)))
      (fun i j h=>add_le_add (mul_le_mul_of_nonneg_left (to' h) left) (mul_le_mul_of_nonneg_left (uo h) hs))
    rw [poly] at leq
    linarith
  have one:=poly 1
  have id : mix 1=u := by funext i;simp [mix]
  rw [id] at one
  change charge a u+V≤charge a t
  linarith

lemma collapse_square {F x y : ℝ} (hp : 0<F) :
    (1-1/F)*y^2≤(x-y)^2+(F-1)*x^2 := by
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [one_sub_div hp.ne']
  field_simp
  nlinarith [sq_nonneg (F*x-y)]

lemma collapse (a t u F : ι→ℝ) (tn : ∀ i,0≤t i) (to' : Monotone t)
    (un : ∀ i,0≤u i) (uo : Monotone u) (size : ∀ i,0<F i)
    (best : ∀ z : ι→ℝ, (∀ i,0≤z i) → Monotone z → charge a z≤charge a t) :
    charge a u - ∑ i,(F i-1)*(a i*u i)^2 + ∑ i,(1-1/F i)*(a i*t i)^2 ≤ charge a t := by
  have old:=projected a t u tn to' un uo best
  have per (i : ι) := collapse_square (x:=a i*u i) (y:=a i*t i) (size i)
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>per i)
  rw [Finset.sum_add_distrib] at total
  simp_rw [←mul_sub] at total
  linarith
end
end LogisticRenewal.Isotonic

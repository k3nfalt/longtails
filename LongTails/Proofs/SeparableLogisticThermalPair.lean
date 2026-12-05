import LongTails.Proofs.SeparableLogisticTriplePair

namespace LongTails.Proofs.SeparableLogisticThermalPair

noncomputable def harmonic (a b : ℝ) := a*b/(a+b)

lemma scale {a b : ℝ} (bp : 0<b) (order : b≤a) :
    0<harmonic a b ∧ b/2≤harmonic a b ∧ harmonic a b/a+harmonic a b/b=1 := by
  have ap := bp.trans_le order
  have ab : 0<a+b := by positivity
  refine ⟨by dsimp only [harmonic];positivity,?_,?_⟩
  · dsimp only [harmonic];rw [le_div_iff₀ ab]
    nlinarith only [mul_le_mul_of_nonneg_right order bp.le]
  · dsimp only [harmonic];field_simp;ring

lemma threshold {a b B : ℝ} (bp : 0<b) (order : b≤a) (pos : 0<B) :
    let h := harmonic a b
    h*(Real.log (B*a^2)/a+Real.log (B*b^2)/b)≤Real.log (B*b^2)+2 := by
  intro h
  have ap := bp.trans_le order
  have ab : 0<a+b := by positivity
  have identity := (scale bp order).2.2
  change h/a+h/b=1 at identity
  have e : Real.log (B*a^2)=Real.log (B*b^2)+2*Real.log (a/b) := by
    rw [Real.log_mul pos.ne' (by positivity),Real.log_mul pos.ne' (by positivity),Real.log_div ap.ne' bp.ne',
      Real.log_pow,Real.log_pow];ring
  have pitch : (h/a)*(a/b)≤1 := by
    have product : h/a*(a/b)=a/(a+b) := by dsimp only [h,harmonic];field_simp
    rw [product,div_le_one ab];linarith only [bp]
  have hp := (scale bp order).1
  have factor := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ap bp)) (div_nonneg hp.le ap.le)
  have sum := congrArg (fun x : ℝ => x*Real.log (B*b^2)) identity
  rw [e]
  have compare : h/a*Real.log (a/b)≤1 := by
    nlinarith only [pitch,factor,div_nonneg hp.le ap.le]
  calc
    _=(h/a+h/b)*Real.log (B*b^2)+2*(h/a*Real.log (a/b)) := by ring
    _≤_ := by rw [identity,one_mul];linarith only [compare]

lemma drift {a b B x y : ℝ} (bp : 0<b) (order : b≤a) (pos : 0<B) (clean : 0≤x+y) :
    let h := harmonic a b
    b/2 ≤ Real.exp (B*h*(x+y))*(a*Real.sigmoid (-(B*a*x))+b*Real.sigmoid (-(B*b*y))) := by
  intro h
  have ap := bp.trans_le order
  have hp := (scale bp order).1
  have ab : 0<a+b := by positivity
  let u := B*h*(x+y)
  have eu : 1≤Real.exp u := Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg pos.le hp.le) clean)
  have one {v : ℝ} (hv : v≤u) : 1/2≤Real.exp u*Real.sigmoid (-v) := by
    rw [Real.sigmoid_def,neg_neg,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith only [Real.exp_le_exp.mpr hv,eu]
  have meet : B*a*x≤u ∨ B*b*y≤u := by
    by_cases hi : a*x≤b*y
    · left
      have v : a*x≤h*(x+y) := by
        change a*x≤a*b/(a+b)*(x+y)
        rw [div_mul_eq_mul_div,le_div_iff₀ ab];nlinarith only [mul_le_mul_of_nonneg_left hi ap.le]
      dsimp only [u];simpa only [mul_assoc] using mul_le_mul_of_nonneg_left v pos.le
    · right
      have v : b*y≤h*(x+y) := by
        change b*y≤a*b/(a+b)*(x+y)
        rw [div_mul_eq_mul_div,le_div_iff₀ ab];nlinarith only [mul_le_mul_of_nonneg_left (not_le.mp hi).le bp.le]
      dsimp only [u];simpa only [mul_assoc] using mul_le_mul_of_nonneg_left v pos.le
  change b/2≤Real.exp u*(a*Real.sigmoid (-(B*a*x))+b*Real.sigmoid (-(B*b*y)))
  have each {p q : ℝ} (w : 1/2≤Real.exp u*Real.sigmoid (-p)) (free : 0≤q) :
      b/2≤Real.exp u*(b*Real.sigmoid (-p)+q) := by
    nlinarith only [mul_le_mul_of_nonneg_left w bp.le,mul_nonneg (Real.exp_pos u).le free]
  rcases meet with f|f
  · have res := each (one f) (mul_nonneg bp.le (Real.sigmoid_nonneg (-(B*b*y))))
    exact res.trans (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right order
      (Real.sigmoid_nonneg _)) _) (Real.exp_pos u).le)
  · rw [add_comm]
    exact each (one f) (mul_nonneg ap.le (Real.sigmoid_nonneg _))

lemma expense {a b B δ : ℝ} (bp : 0<b) (order : b≤a) (pos : 0<B) (angle : 0<δ)
    {k : ℕ} (x y : ℕ→ℝ)
    (clean : ∀ j<k,0≤x j+y j)
    (advance : ∀ j<k,δ*(a*Real.sigmoid (-(B*a*x j))+b*Real.sigmoid (-(B*b*y j)))/2≤
      x (j+1)+y (j+1)-(x j+y j))
    : (k:ℝ)*(B*harmonic a b*δ*b/4) ≤ Real.exp (B*harmonic a b*(x k+y k)) -
        Real.exp (B*harmonic a b*(x 0+y 0)) := by
  let h := harmonic a b
  let E (j : ℕ) := Real.exp (B*h*(x j+y j))
  have hp := (scale bp order).1
  have grow (j : ℕ) (hj : j<k) : B*h*δ*b/4≤E (j+1)-E j := by
    let d := x (j+1)+y (j+1)-(x j+y j)
    have inc := Real.add_one_le_exp (B*h*d)
    have ex : E j*Real.exp (B*h*d)=E (j+1) := by dsimp only [E,d];rw [←Real.exp_add];congr 1;ring
    have shift := mul_le_mul_of_nonneg_left inc (Real.exp_pos (B*h*(x j+y j))).le
    change E j*(B*h*d+1)≤E j*Real.exp (B*h*d) at shift
    rw [ex] at shift
    have cost := mul_le_mul_of_nonneg_left (advance j hj) (by positivity : 0≤E j*(B*h))
    have step := drift (x:=x j) (y:=y j) bp order pos (clean j hj)
    change b/2≤E j*_ at step
    change _≤E j*(B*h)*d at cost
    nlinarith only [shift,cost,mul_le_mul_of_nonneg_left step (by positivity : 0≤B*h*δ)]
  have total (j : ℕ) (hj : j≤k) : (j:ℝ)*(B*h*δ*b/4)≤E j-E 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ];linarith only [ih (by omega),grow j (by omega)]
  exact total k le_rfl

lemma duration {a b B δ : ℝ} (bp : 0<b) (order : b≤a) (pos : 0<B) (angle : 0<δ)
    {k : ℕ} (x y : ℕ→ℝ)
    (clean : ∀ j<k,0≤x j+y j)
    (advance : ∀ j<k,δ*(a*Real.sigmoid (-(B*a*x j))+b*Real.sigmoid (-(B*b*y j)))/2≤
      x (j+1)+y (j+1)-(x j+y j))
    (cap : B*(x k+y k)≤Real.log (B*a^2)/a+Real.log (B*b^2)/b) :
    δ*k≤8*Real.exp 2 := by
  let h := harmonic a b
  let E (j : ℕ) := Real.exp (B*h*(x j+y j))
  have hp := (scale bp order).1
  have lim := (mul_le_mul_of_nonneg_left cap hp.le).trans (threshold bp order pos)
  have lim' : E k≤B*b^2*Real.exp 2 := by
    rw [←Real.exp_log (by positivity : 0<B*b^2),←Real.exp_add];apply Real.exp_le_exp.mpr
    calc B*h*(x k+y k)=h*(B*(x k+y k)) := by ring
         _≤_ := lim
  have lo := (scale bp order).2.1
  apply (mul_le_mul_iff_left₀ (by positivity : 0<B*b^2)).mp
  nlinarith only [expense bp order pos angle x y clean advance,lim',Real.exp_pos (B*h*(x 0+y 0)),
    mul_le_mul_of_nonneg_right lo (by positivity : 0≤(k:ℝ)*B*δ*b)]

end LongTails.Proofs.SeparableLogisticThermalPair

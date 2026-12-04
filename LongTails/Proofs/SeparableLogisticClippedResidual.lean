import LongTails.Proofs.SeparableLogisticMixedWalk

namespace LongTails.Proofs.SeparableLogisticClippedResidual

open SeparableLogisticMixedWalk

noncomputable def cold (B d x : ℝ) := Real.sigmoid (-(B*max d x))

noncomputable def residual (B d : ℝ) (hot : Bool) (x : ℝ) :=
  if hot then -cold B d (-x) else cold B d x

lemma cold_bound {B : ℝ} (bp : 0≤B) (d x : ℝ) : |cold B d x|≤Real.exp (-(B*d)) := by
  simpa only [cold,sub_zero] using cold_tail bp (le_max_left d x)

lemma bound {B : ℝ} (bp : 0≤B) (d x : ℝ) (hot : Bool) : |residual B d hot x|≤Real.exp (-(B*d)) := by
  cases hot <;> simp only [residual,Bool.false_eq_true,ite_false,ite_true,abs_neg] <;> apply cold_bound bp

lemma cold_lip {B : ℝ} (bp : 0≤B) (d x y : ℝ) :
    |cold B d x-cold B d y|≤B*Real.exp (-(B*d))*|x-y| := by
  let u := -(B*(max d x))
  let v := -(B*(max d y))
  let z := -(B*d)
  have ub : u∈Set.Iic z := neg_le_neg (mul_le_mul_of_nonneg_left (le_max_left _ _) bp)
  have vb : v∈Set.Iic z := neg_le_neg (mul_le_mul_of_nonneg_left (le_max_left _ _) bp)
  have der (k : ℝ) (hk : k∈Set.Iic z) : |Real.sigmoid k*(1-Real.sigmoid k)|≤Real.exp z := by
    have pos := Real.sigmoid_nonneg k
    have one := Real.sigmoid_le_one k
    have low := cold_tail (B:=1) (x:=-k) (d:=-z) zero_le_one (neg_le_neg hk)
    simp only [one_mul,neg_neg,sub_zero,abs_of_nonneg pos] at low
    rw [abs_of_nonneg (mul_nonneg pos (sub_nonneg.mpr one))]
    nlinarith only [low,sq_nonneg (Real.sigmoid k)]
  have est := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=Real.sigmoid)
    (f':=fun t => Real.sigmoid t*(1-Real.sigmoid t)) (s:=Set.Iic z)
    (fun k _ => (Real.hasDerivAt_sigmoid k).hasDerivWithinAt)
    (fun k hk => by simpa only [Real.norm_eq_abs] using der k hk) (convex_Iic z) vb ub
  simp only [Real.norm_eq_abs] at est
  have m : |max d x-max d y|≤|x-y| := by simpa using abs_max_sub_max_le_max d x d y
  have e : |u-v|=B*|max d x-max d y| := by
    rw [show u-v= -B*(max d x-max d y) by dsimp only [u,v];ring,abs_mul,abs_neg,abs_of_nonneg bp]
  rw [e] at est
  apply est.trans
  nlinarith only [mul_le_mul_of_nonneg_left m (mul_nonneg bp (Real.exp_pos z).le)]

lemma lip {B : ℝ} (bp : 0≤B) (d : ℝ) (hot : Bool) (x y : ℝ) :
    |residual B d hot x-residual B d hot y|≤B*Real.exp (-(B*d))*|x-y| := by
  cases hot
  · exact cold_lip bp d x y
  · change |-cold B d (-x)- -cold B d (-y)|≤_
    rw [neg_sub_neg,abs_sub_comm]
    simpa only [neg_sub_neg,abs_sub_comm y x] using cold_lip bp d (-x) (-y)

lemma correct (B d : ℝ) (hot : Bool) {x : ℝ} (sign : if hot then x≤ -d else d≤x) :
    (if hot then (1:ℝ) else 0)+residual B d hot x=Real.sigmoid (-(B*x)) := by
  cases hot
  · change d≤x at sign
    simp [residual,cold,max_eq_right sign]
  · change x≤ -d at sign
    simp only [residual,ite_true,cold,max_eq_right (show d≤ -x by linarith only [sign]),mul_neg,neg_neg]
    rw [Real.sigmoid_neg];ring

variable {T : ℕ}

noncomputable def error (G : Fin 3→Fin 3→ℝ) (e : Fin T→Fin 3→ℝ) (t : ℕ) (i : Fin 3) :=
  ∑ s : Fin T, if (s:ℕ)<t then ∑ a : Fin 3, e s a*G a i else 0

lemma error_bound {G : Fin 3→Fin 3→ℝ} {e : Fin T→Fin 3→ℝ} {u : ℝ} (up : 0≤u)
    (gram : ∀ a i,|G a i|≤1) (small : ∀ s a,|e s a|≤u) (t : ℕ) (i : Fin 3) :
    |error G e t i|≤3*T*u := by
  have h (s : Fin T) : |if (s:ℕ)<t then ∑ a : Fin 3,e s a*G a i else 0|≤3*u := by
    split
    · apply (Finset.abs_sum_le_sum_abs ..).trans
      have b (a : Fin 3) : |e s a*G a i|≤u := by
        rw [abs_mul];exact (mul_le_mul (small s a) (gram a i) (abs_nonneg _) up).trans_eq (mul_one _)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
        Finset.sum_le_sum (s:=Finset.univ) (fun a _ => b a)
    · rw [abs_zero];positivity
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have r := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => h s)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  linarith only [r]


lemma error_lip {G H : Fin 3→Fin 3→ℝ} {e e' : Fin T→Fin 3→ℝ} {u D : ℝ}
    (up : 0≤u) (dp : 0≤D) (gram : ∀ a i,|G a i|≤1) (diff : ∀ a i,|G a i-H a i|≤D)
    (small : ∀ s a,|e' s a|≤u) (close : ∀ s a,|e s a-e' s a|≤u*D) (t : ℕ) (i : Fin 3) :
    |error G e t i-error H e' t i|≤6*T*u*D := by
  have term (s : Fin T) (a : Fin 3) : |e s a*G a i-e' s a*H a i|≤2*u*D := by
    rw [show e s a*G a i-e' s a*H a i=(e s a-e' s a)*G a i+e' s a*(G a i-H a i) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    nlinarith only [mul_le_mul (close s a) (gram a i) (abs_nonneg _) (mul_nonneg up dp),
      mul_le_mul (small s a) (diff a i) (abs_nonneg _) up]
  have each (s : Fin T) : |(if (s:ℕ)<t then ∑ a : Fin 3,e s a*G a i else 0)-
      (if (s:ℕ)<t then ∑ a : Fin 3,e' s a*H a i else 0)|≤6*u*D := by
    by_cases st : (s:ℕ)<t
    · rw [ite_eq_left st,ite_eq_left st,←Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      have b := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => term s a)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at b
      linarith only [b]
    · rw [ite_eq_right st,ite_eq_right st,sub_self,abs_zero];positivity
  rw [error,error,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have r := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => each s)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  linarith only [r]

lemma error_step (G : Fin 3→Fin 3→ℝ) (e : Fin T→Fin 3→ℝ) (j : Fin T) (i : Fin 3) :
    error G e (j+1:ℕ) i=error G e j i+∑ a : Fin 3,e j a*G a i := by
  let v (s : Fin T) := ∑ a : Fin 3,e s a*G a i
  have split (s : Fin T) : (if (s:ℕ)<(j+1:ℕ) then v s else 0)=
      (if (s:ℕ)<j then v s else 0)+(if s=j then v j else 0) := by
    by_cases h : s=j
    · subst s;simp
    · have h' : (s:ℕ)≠j := fun t => h (Fin.ext t)
      by_cases lt : (s:ℕ)<j <;> simp [h,lt,show (s:ℕ)<(j+1:ℕ) ↔ (s:ℕ)<j by omega]
  change (∑ s : Fin T, if (s:ℕ)<(j+1:ℕ) then v s else 0)=_+v j
  simp_rw [split,Finset.sum_add_distrib]
  simp [error,v]

lemma exact_path {G : Fin 3→Fin 3→ℝ} (B : ℝ) (e : Fin T→Fin 3→ℝ)
    (z X : ℕ→Fin 3→ℝ) (q : Fin T→Fin 3→ℝ)
    (start : X 0=z 0) (step : ∀ j : Fin T,∀ i,
      X (j+1:ℕ) i=X j i+∑ a,Real.sigmoid (-(B*X j a))*G a i)
    (nominal : ∀ j : Fin T,∀ i,z (j+1:ℕ) i=z j i+∑ a,q j a*G a i)
    (fit : ∀ j : Fin T,∀ a,Real.sigmoid (-(B*(z j a+error G e j a)))=q j a+e j a) :
    ∀ j≤T,∀ i,X j i=z j i+error G e j i := by
  intro j
  induction j with
  | zero => intro _ i;simp [start,error]
  | succ j ih =>
    intro hj i
    let t : Fin T := ⟨j,by omega⟩
    have a := step t i
    have b := nominal t i
    have k := error_step G e t i
    change X (j+1) i=X j i+_ at a
    change z (j+1) i=z j i+_ at b
    change error G e (j+1) i=error G e j i+_ at k
    have w (r : Fin 3) : Real.sigmoid (-(B*(X j r)))=q t r+e t r := by
      rw [ih (by omega) r];exact fit t r
    change X (j+1) i=X j i+∑ r,Real.sigmoid (-(B*X j r))*G r i at a
    simp_rw [w,add_mul,Finset.sum_add_distrib] at a
    rw [a,b,k,ih (by omega) i];ring

end LongTails.Proofs.SeparableLogisticClippedResidual

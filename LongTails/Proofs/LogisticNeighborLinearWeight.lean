import LongTails.Proofs.LogisticNeighborRegion

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open Real

variable {d : ℕ} (C : Chain d)

private lemma test_profile :
    ∃ r p : Fin (d+1) → ℝ, r 0 = 1 ∧ p 0 = 0 ∧ (∀ i, 0 < r i) ∧ (∀ i, 0 ≤ p i) ∧
      (∀ i : Fin d, p i.succ = p i.castSucc + C.s*C.π i.castSucc*r i.castSucc) ∧
      (∀ i : Fin d, C.π i.castSucc*C.π i.succ*(r i.succ-r i.castSucc) = p i.succ) := by
  let w : Fin (d+1) → ℝ × ℝ := Fin.induction (motive := fun _ => ℝ × ℝ) (1,0) fun i x =>
    let p := x.2 + C.s*C.π i.castSucc*x.1
    (x.1 + p / (C.π i.castSucc*C.π i.succ),p)
  have step (i : Fin d) :
      (w i.succ).2 = (w i.castSucc).2 + C.s*C.π i.castSucc*(w i.castSucc).1 ∧
      (w i.succ).1 = (w i.castSucc).1 + (w i.succ).2 / (C.π i.castSucc*C.π i.succ) := by
    unfold w
    rw [Fin.induction_succ]
    exact ⟨rfl,rfl⟩
  have pos (j : Fin (d+1)) : 0 < (w j).1 ∧ 0 ≤ (w j).2 := by
    induction j using Fin.induction with
    | zero => exact ⟨zero_lt_one,le_rfl⟩
    | succ i ih =>
      have h : 0 ≤ (w i.succ).2 := (step i).1.symm ▸
        add_nonneg ih.2 (mul_pos (mul_pos C.s_pos (C.pos _)) ih.1).le
      rw [(step i).2]
      exact ⟨add_pos_of_pos_of_nonneg ih.1 (div_nonneg h (mul_pos (C.pos _) (C.pos _)).le),h⟩
  refine ⟨fun i => (w i).1,fun i => (w i).2,rfl,rfl,fun i => (pos i).1,fun i => (pos i).2,
    fun i => (step i).1,?_⟩
  intro i
  dsimp only
  rw [(step i).2,add_sub_cancel_left,mul_div_cancel₀ _ (mul_pos (C.pos _) (C.pos _)).ne']

variable {r p : Fin (d+1) → ℝ}

private lemma test_flat (p₀ : p 0 = 0)
    (step : ∀ i : Fin d, p i.succ = p i.castSucc + C.s*C.π i.castSucc*r i.castSucc)
    (flow : ∀ i : Fin d, C.π i.castSucc*C.π i.succ*(r i.succ-r i.castSucc) = p i.succ)
    (i : Fin (d+1)) (hi : i ≠ Fin.last d) :
    ∑ j, C.A i j * (C.π j*r j) = 0 := by
  have adj (j k : Fin (d+1)) (hj : j.val+1 = k.val) :
      C.π j*C.π k*(r k-r j) = p k := by
    let l : Fin d := ⟨j.val,by omega⟩
    have he : l.succ = k := Fin.ext hj
    have he' : l.castSucc = j := Fin.ext rfl
    simpa only [he,he'] using flow l
  have edge_flow (j : Fin (d+1)) :
      C.π i * (edge i j * (C.π j * r j) - C.π j * edge i j * r i) =
      (if i.val+1 = j.val then p j else 0) - (if j.val+1 = i.val then p i else 0) := by
    by_cases h : i.val+1 = j.val
    · rw [edge,ite_eq_left (Or.inl h),ite_eq_left h,ite_eq_right (by omega),← adj i j h]
      ring
    by_cases h' : j.val+1 = i.val
    · rw [edge,ite_eq_left (Or.inr h'),ite_eq_right h,ite_eq_left h',← adj j i h']
      ring
    rw [edge,ite_eq_right (not_or.mpr ⟨h,h'⟩),ite_eq_right h,ite_eq_right h']
    ring
  have left (k : Fin (d+1)) : (∑ j : Fin (d+1), if j.val+1 = k.val then p k else 0) = p k := by
    cases k using Fin.cases with
    | zero => simp [p₀]
    | succ k =>
      simp only [Fin.val_succ,Nat.succ.injEq,show k.val = k.castSucc.val from rfl,← Fin.ext_iff]
      simp
  obtain ⟨k,hk⟩ := Fin.eq_castSucc_of_ne_last hi
  have right : (∑ j : Fin (d+1), if i.val+1 = j.val then p j else 0) = p k.succ := by
    simp only [← hk,show k.castSucc.val+1=k.succ.val from rfl,← Fin.ext_iff]
    simp
  have bal := Finset.sum_congr (s₂ := Finset.univ) rfl (fun j _ => edge_flow j)
  rw [Finset.sum_sub_distrib,right,left,← Finset.mul_sum,Finset.sum_sub_distrib,
    ← Finset.sum_mul] at bal
  rw [step,hk] at bal
  simp only [Chain.A,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  apply mul_left_cancel₀ (C.pos i).ne'
  nlinarith only [bal,congrArg (fun z => C.π i * z * r i) (C.balance i)]

private lemma shear_bound (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (x+t*y)^2 + y^2 ≤ exp t * (x^2 + y^2) := by
  let F (u : ℝ) := exp (-u) * ((x+u*y)^2 + y^2)
  have diff (u : ℝ) : HasDerivAt F (-exp (-u)*(x+u*y-y)^2) u := by
    have h := ((hasDerivAt_id' u).mul_const y).const_add x
    convert (hasDerivAt_id' u).fun_neg.exp.fun_mul ((h.fun_pow 2).add_const (y^2)) using 1
    norm_num
    ring
  have anti : Antitone F := antitone_of_deriv_nonpos (fun u => (diff u).differentiableAt)
    (fun u => by
      rw [(diff u).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) (sq_nonneg _))
  have h := anti ht
  simpa only [F,exp_neg,exp_zero,inv_one,one_mul,zero_mul,add_zero,
    inv_mul_le_iff₀ (exp_pos _)] using h

private lemma test_bound (r₀ : r 0 = 1) (p₀ : p 0 = 0)
    (hr : ∀ i, 0 < r i) (hpos : ∀ i, 0 ≤ p i)
    (step : ∀ i : Fin d, p i.succ = p i.castSucc + C.s*C.π i.castSucc*r i.castSucc)
    (flow : ∀ i : Fin d, C.π i.castSucc*C.π i.succ*(r i.succ-r i.castSucc) = p i.succ)
    {U X : ℝ} (hU : 0 < U) (hX : 0 ≤ X) (hp : ∀ i, 1/U ≤ C.π i)
    (hd : C.s*d*U^2 ≤ X^2) :
    ∑ i, C.π i*r i ≤ exp X := by
  have mono : Monotone r := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right ((flow i).symm ▸ hpos i.succ) (mul_pos (C.pos _) (C.pos _))
  have hs := C.s_pos
  have hd' : 0 < (d:ℝ) := by exact_mod_cast C.depth
  have hsq : 0 < X^2 := lt_of_lt_of_le (by positivity) hd
  have hx : 0 < X := hX.lt_of_ne (sq_pos_iff.mp hsq).symm
  let y (i) := X/C.s*p i
  let E (i) := r i ^ 2 + y i ^ 2
  have pos (i) : 0 < E i := add_pos_of_pos_of_nonneg (sq_pos_of_pos (hr i)) (sq_nonneg _)
  have gain (i : Fin d) :
      E i.succ ≤ exp (C.s*U^2/X + X*C.π i.castSucc) * E i.castSucc := by
    have hy : y i.succ = y i.castSucc + X*C.π i.castSucc*r i.castSucc := by
      unfold y
      rw [step]
      field_simp
    have hu : 1 ≤ U^2*(C.π i.castSucc*C.π i.succ) := by
      have a := (div_le_iff₀ hU).mp (hp i.castSucc)
      have b := (div_le_iff₀ hU).mp (hp i.succ)
      nlinarith only [mul_le_mul a b zero_le_one (zero_le_one.trans a)]
    have hstep : r i.succ ≤ r i.castSucc + C.s*U^2/X * y i.succ := by
      rw [show C.s*U^2/X * y i.succ = U^2*p i.succ by unfold y; field_simp,← flow]
      have inc := sub_nonneg.mpr (mono (Fin.castSucc_le_succ i))
      nlinarith only [mul_le_mul_of_nonneg_right hu inc]
    have h := shear_bound (y i.castSucc) (r i.castSucc) (mul_pos hx (C.pos i.castSucc)).le
    rw [← hy,add_comm,add_comm (y _ ^ 2)] at h
    rw [exp_add,mul_assoc]
    exact (add_le_add_left (pow_le_pow_left₀ (hr i.succ).le hstep 2) _).trans
      ((shear_bound (r i.castSucc) (y i.succ) (by positivity : 0 ≤ C.s*U^2/X)).trans
        (mul_le_mul_of_nonneg_left h (exp_pos _).le))
  have total : (∑ i : Fin d, (C.s*U^2/X + X*C.π i.castSucc)) ≤ X+X := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum]
    apply add_le_add
    · rw [← mul_div_assoc,div_le_iff₀ hx]
      linarith only [hd]
    · have hπ := C.sum
      rw [Fin.sum_univ_castSucc] at hπ
      exact mul_le_of_le_one_right hX (by linarith only [hπ,C.pos (Fin.last d)])
  have last : r (Fin.last d) ≤ exp X := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => (pos i.succ).le) (fun i _ => gain i)
    have init : E 0 = 1 := by simp [E,y,r₀,p₀]
    have eq := (Fin.prod_univ_succ E).symm.trans (Fin.prod_univ_castSucc E)
    rw [init,one_mul] at eq
    rw [eq,Finset.prod_mul_distrib,← exp_sum,mul_comm (exp _)] at h
    have he := le_of_mul_le_mul_left h (Finset.prod_pos fun i _ => pos i.castSucc)
    apply (sq_le_sq₀ (hr _).le (exp_pos _).le).mp
    rw [sq (exp X),← exp_add]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (he.trans (exp_le_exp.mpr total))
  refine le_trans (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    ((mono (Fin.le_last i)).trans last) (C.pos i).le)) ?_
  rw [← Finset.sum_mul,C.sum,one_mul]

lemma linear_test (C : Chain d) {L X : ℝ} (hL : 128 ≤ L) (hX : 0 ≤ X)
    (hd : (d:ℝ) ≤ 5*L) (hp : ∀ i, 1/(105*L) ≤ C.π i)
    (dist : C.s*(5*L)*(105*L)^2 ≤ X^2) :
    ∃ z : Site d → ℝ, (∀ i, 0 ≤ z i) ∧ 1/21 ≤ z 0 ∧ ∑ i, z i ≤ exp X ∧
      (∀ i, i ≠ Fin.last d → ∑ j, C.A i j * z j = 0) ∧
      (∑ j, C.A (Fin.last d) j * z j) ≤ 21*C.s*exp X := by
  obtain ⟨r,p,r₀,p₀,hr,hpos,step,flow⟩ := test_profile C
  let z := fun i => C.π i * r i
  have flat := test_flat C p₀ step flow
  have sum : ∑ i, z i ≤ exp X := by
    apply test_bound C r₀ p₀ hr hpos step flow (by linarith : 0 < 105*L) hX hp
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd C.s_pos.le)
      (sq_nonneg _)).trans dist
  refine ⟨z,fun i => (mul_pos (C.pos _) (hr _)).le,by simpa [z,r₀] using C.first,sum,flat,?_⟩
  have total : (∑ i, C.π i * (∑ j, C.A i j * z j)) = C.s * ∑ j, z j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [C.symm _ j, ← mul_assoc, ← Finset.sum_mul, C.weighted]
  rw [Finset.sum_eq_single (Fin.last d) (fun i _ hi => by
    change C.π i * (∑ j, C.A i j * (C.π j * r j)) = 0
    rw [flat i hi,mul_zero]) (by simp)] at total
  apply le_of_mul_le_mul_left _ (C.pos (Fin.last d))
  rw [total]
  nlinarith only [mul_le_mul_of_nonneg_left sum C.s_pos.le,
    mul_le_mul_of_nonneg_right C.last (mul_pos C.s_pos (exp_pos X)).le]

end LongTails.Proofs.LogisticNeighbor

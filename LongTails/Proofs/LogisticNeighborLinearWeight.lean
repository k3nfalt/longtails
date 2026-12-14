import LongTails.Proofs.LogisticNeighborRegion
import Mathlib.Algebra.Order.Chebyshev

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open Real SeparableLogisticLogTransport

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
  let v (i) := p i / r i
  let δ (i : Fin d) := log (r i.succ) - log (r i.castSucc)
  have bound (i : Fin d) :
      δ i ^ 2 ≤ U^2 * (C.s*C.π i.castSucc - (v i.succ - v i.castSucc)) := by
    have eq : C.s*C.π i.castSucc - (v i.succ - v i.castSucc) =
        C.π i.castSucc*C.π i.succ*(r i.succ-r i.castSucc)^2/(r i.succ*r i.castSucc) := by
      dsimp only [v]
      rw [sq,← mul_assoc,flow,step]
      field_simp [(hr i.succ).ne',(hr i.castSucc).ne']
      ring
    have h1 : 1 ≤ U^2*(C.π i.castSucc*C.π i.succ) := by
      have a := (div_le_iff₀ hU).mp (hp i.castSucc)
      have b := (div_le_iff₀ hU).mp (hp i.succ)
      nlinarith only [mul_le_mul a b zero_le_one (zero_le_one.trans a)]
    apply (logSquared (hr i.succ) (hr i.castSucc)).trans
    rw [eq,mul_div_assoc,← mul_assoc]
    exact le_mul_of_one_le_left (div_nonneg (sq_nonneg _) (mul_pos (hr _) (hr _)).le) h1
  have telescopes (f : Fin (d+1) → ℝ) :
      ∑ i : Fin d, (f i.succ - f i.castSucc) = f (Fin.last d) - f 0 := by
    rw [Finset.sum_sub_distrib]
    linarith only [Fin.sum_univ_succ f,Fin.sum_univ_castSucc f]
  have energy : ∑ i, δ i ^ 2 ≤ U^2*C.s := by
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)).trans
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,telescopes,← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg U)
    have hπ := C.sum
    rw [Fin.sum_univ_castSucc] at hπ
    have h0 : v 0 = 0 := by simp [v,p₀]
    have hv : 0 ≤ v (Fin.last d) := div_nonneg (hpos _) (hr _).le
    nlinarith only [h0,hv,congrArg (fun z => C.s*z) hπ,mul_pos C.s_pos (C.pos (Fin.last d))]
  have hdlog := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := δ)
  have hδ : ∑ i, δ i = log (r (Fin.last d)) :=
    (telescopes (fun i => log (r i))).trans (by simp [r₀])
  rw [hδ,Finset.card_univ,Fintype.card_fin] at hdlog
  have last : r (Fin.last d) ≤ exp X := by
    apply (log_le_iff_le_exp (hr _)).mp
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) hX).mp
    rw [sq_abs]
    nlinarith only [hdlog,hd,mul_le_mul_of_nonneg_left energy (Nat.cast_nonneg d)]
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

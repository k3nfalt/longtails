import LongTails.Proofs.LogisticWordPath

open Real
namespace LongTails.Proofs.LogisticWord
noncomputable section

variable {m : ℕ} {ρ s θ : ℝ} (F : Frame m ρ)

def Frame.op : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x i := x i - ∑ j, F.K i j * x j
  map_add' x y := by
    ext i; simp [mul_add,Finset.sum_add_distrib]; ring
  map_smul' a x := by
    ext i; simp [mul_sub,Finset.mul_sum,mul_left_comm]

lemma op_const (c : ℝ) (i : Fin m) : F.op (fun _ => c) i = ρ*c := by
  change c - ∑ j, F.K i j*c = _
  rw [← Finset.sum_mul, F.mass]; ring

lemma minimum {x : Fin m → ℝ} (h : ∀ i, 0 ≤ F.op x i) (i : Fin m) : 0 ≤ x i := by
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image x ⟨i,Finset.mem_univ _⟩
  have e := Finset.sum_le_sum (s := Finset.univ) (fun l hl =>
    mul_le_mul_of_nonneg_left (hj l hl) (F.nn j l))
  rw [← Finset.sum_mul,F.mass] at e
  have a : 0 ≤ x j - ∑ l, F.K j l*x l := h j
  apply le_trans _ (hj i (Finset.mem_univ i))
  exact nonneg_of_mul_nonneg_right (by linarith only [e,a] : 0 ≤ ρ*x j) F.pos

lemma solve (l : Fin m → ℝ) {a b : ℝ} (lo : ∀ i, ρ*a ≤ l i) (hi : ∀ i, l i ≤ ρ*b) :
    ∃ c, F.op c = l ∧ ∀ i, a ≤ c i ∧ c i ≤ b := by
  have inj : Function.Injective F.op := by
    intro x y h
    ext i
    apply le_antisymm
    · exact sub_nonneg.mp (minimum F (x := y-x) (by intro j; rw [map_sub,h,sub_self]; exact le_rfl) i)
    · exact sub_nonneg.mp (minimum F (x := x-y) (by intro j; rw [map_sub,h,sub_self]; exact le_rfl) i)
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective inj l
  refine ⟨c,hc,fun i => ⟨?_,?_⟩⟩
  · apply sub_nonneg.mp
    exact minimum F (x := c - fun _ => a) (by
      intro j; rw [map_sub,Pi.sub_apply,hc,op_const]; exact sub_nonneg.mpr (lo j)) i
  · apply sub_nonneg.mp
    exact minimum F (x := (fun _ => b) - c) (by
      intro j; rw [map_sub,Pi.sub_apply,hc,op_const]; exact sub_nonneg.mpr (hi j)) i

abbrev Index (m : ℕ) := Fin m ⊕ Unit

abbrev starIdx : Index m := .inr ()

def matrix (l : Fin m → ℝ) (a : ℝ) : Index m → Index m → ℝ :=
  Sum.elim (fun i => Sum.elim (F.G i) (fun _ => -l i))
    (fun _ => Sum.elim (fun i => -l i) (fun _ => a))

structure Lift (s θ : ℝ) (f : Fin m → ℝ) where
  l : Fin m → ℝ
  a : ℝ
  share : Index m → ℝ
  small : ∀ i, 0 ≤ l i ∧ l i ≤ ρ
  unit : 0 ≤ a ∧ a ≤ 1
  init : ∀ i, ρ - θ*l i = 2*f i
  high : s ≤ θ*a - ∑ i, l i
  pos : ∀ i, 0 < share i
  mass : ∑ i, share i = 1
  balance : ∀ i, ∑ j, share j * matrix F l a i j = s

lemma build_lift (hm : 2 ≤ m) (hs : 0 < s) (eq : ρ = 2*m*s) (ht : 1 ≤ θ)
    (size : 2*s*(1+2*m/θ)*(1+m/θ) ≤ 1)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) (small : (∑ i, f i) ≤ s/100) :
    Nonempty (Lift F s θ f) := by
  have m2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  have tp : 0 < θ := by linarith
  have rp := F.pos
  let l := fun i => (ρ-2*f i)/θ
  have lc (i) : ρ*(1/(2*θ)) ≤ l i ∧ l i ≤ ρ*(1/θ) := by
    have h := (Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_univ i)).trans small
    dsimp only [l]
    constructor <;> field_simp <;> nlinarith [hf i]
  have ln (i) : 0 ≤ l i := le_trans (by positivity) (lc i).1
  have lu (i) : l i ≤ ρ/θ := (lc i).2.trans_eq (by ring)
  obtain ⟨c,hc,cb⟩ := solve F l (fun i => (lc i).1) (fun i => (lc i).2)
  let C := ∑ i, c i
  have c0 : (m:ℝ)/(2*θ) ≤ C := by
    simpa [C,div_eq_mul_inv] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (cb i).1))
  have c1 : C ≤ (m:ℝ)/θ := by
    simpa [C,div_eq_mul_inv] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (cb i).2))
  have cp : 0 < C := lt_of_lt_of_le (by positivity) c0
  let w := 1/(2*(1+C))
  have wp : 0 < w := by unfold w; positivity
  have we : 2*w*(1+C) = 1 := by unfold w; field_simp
  let u := fun i => 1/(2*(m:ℝ)) + w*c i
  have up (i) : 0 < u i := by
    have := lt_of_lt_of_le (by positivity : 0 < 1/(2*θ)) (cb i).1
    unfold u; positivity
  have us : (∑ i, u i) + w = 1 := by
    simp only [u,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h : (m:ℝ)*(1/(2*m))=1/2 := by field_simp
    rw [h]; dsimp only [C] at we; linarith
  let a := (s + ∑ i, u i*l i)/w
  have aw : a*w = s + ∑ i, u i*l i := div_mul_cancel₀ _ wp.ne'
  have ap : 0 ≤ a := div_nonneg (add_nonneg hs.le
    (Finset.sum_nonneg (fun i _ => mul_nonneg (up i).le (ln i)))) wp.le
  have au : a ≤ 1 := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (lu i) (up i).le)
    rw [← Finset.sum_mul] at h
    have h' : a*w ≤ s + ρ/θ := by
      rw [aw]; exact add_le_add le_rfl (h.trans (mul_le_of_le_one_left
        (by positivity) (by linarith only [wp,us])))
    calc
      a = a*w*(2*(1+C)) := by rw [mul_assoc,show w*(2*(1+C))=1 by linarith only [we],mul_one]
      _ ≤ (s+ρ/θ)*(2*(1+m/θ)) := by gcongr
      _ = 2*s*(1+2*m/θ)*(1+m/θ) := by rw [eq]; ring
      _ ≤ 1 := size
  have hi : s ≤ θ*a - ∑ i, l i := by
    have h (i) : w ≤ θ*u i := by
      have e : w/θ ≤ 1/(m:ℝ) := by
        have h' := mul_le_mul_of_nonneg_left c0 wp.le
        field_simp at h' ⊢
        linarith only [mul_le_mul_of_nonneg_left h' wp.le,congrArg (fun z => z*θ) we, mul_pos wp tp]
      dsimp only [u]
      have q := mul_le_mul_of_nonneg_left (cb i).1 wp.le
      field_simp at q e ⊢
      linarith only [e,mul_le_mul_of_nonneg_left q (mul_nonneg wp.le mp.le)]
    have t := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_right (h i) (ln i))
    simp only [mul_assoc,← Finset.mul_sum] at t
    apply (mul_le_mul_iff_left₀ wp).mp
    nlinarith only [t,congrArg (fun z => θ*z) aw,
      mul_le_mul_of_nonneg_left (show w ≤ θ by linarith [mul_pos wp cp]) hs.le]
  refine ⟨⟨l,a,Sum.elim u (fun _ => w),fun i =>
    ⟨ln i,(lu i).trans (div_le_self rp.le ht)⟩,⟨ap,au⟩,?_,hi,?_,?_,?_⟩⟩
  · intro i; dsimp only [l]; field_simp; ring
  · rintro (i|i)
    · exact up i
    · exact wp
  · simpa [Fintype.sum_sum_type] using us
  · rintro (i|i)
    · simp only [Fintype.sum_sum_type,Fintype.sum_unique,matrix,Sum.elim_inl,Sum.elim_inr,
        Frame.G,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
        Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      have hci : c i - ∑ j, F.K i j*c j = l i := congrFun hc i
      have bal : (∑ j, u j*F.K i j) = 1/(2*(m:ℝ))*(1-ρ) + w*∑ j,F.K i j*c j := by
        rw [← F.mass i,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; unfold u; ring
      rw [bal]; unfold u
      have e : 1/(2*(m:ℝ))*ρ = s := by rw [eq]; field_simp
      linear_combination e + w*hci
    · simp [Fintype.sum_sum_type,matrix,aw,mul_comm w]

end
end LongTails.Proofs.LogisticWord

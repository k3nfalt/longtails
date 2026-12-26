import LongTails.Proofs.SeparableLogisticRelayGeometry
import Mathlib.Analysis.SpecialFunctions.Sigmoid

open Real
namespace LongTails.Proofs.LogisticWord

noncomputable section

variable {m : ℕ}

structure Frame (m : ℕ) (ρ : ℝ) where
  K : Fin m → Fin m → ℝ
  pos : 0 < ρ
  nn : ∀ i j, 0 ≤ K i j
  symm : ∀ i j, K i j = K j i
  diag : ∀ i, K i i = 0
  mass : ∀ i, ∑ j, K i j = 1 - ρ

lemma cycle (hm : 2 ≤ m) {ρ : ℝ} (hp : 0 < ρ) (w : ℕ → ℝ)
    (nn : ∀ i, 0 ≤ w i) (sum : ∀ i < m, w i + w ((i+1)%m) = 1-ρ) :
    ∃ F : Frame m ρ, ∀ i j : Fin m, i.val + 1 = j.val → w i.val ≤ F.K i j := by
  let : NeZero m := ⟨by omega⟩
  have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have ne : (1 : Fin m) ≠ 0 := fun e => by rw [e, Fin.val_zero] at h1; omega
  refine ⟨⟨fun i j => (if i + 1 = j then w i.val else 0) + (if j + 1 = i then w j.val else 0),
    hp, ?_, fun _ _ => add_comm .., ?_, ?_⟩, ?_⟩
  · intro i j; split_ifs <;> first | exact add_nonneg (nn _) (nn _) | simp [nn]
  · intro i
    have h : i + 1 ≠ i := fun e => ne (add_left_cancel (e.trans (add_zero i).symm))
    simp [h]
  · intro i
    have he (j : Fin m) : j + 1 = i ↔ j = i - 1 := eq_sub_iff_add_eq.symm
    have h : w (i-1).val + w (i-1+1).val = 1-ρ := by
      rw [Fin.val_add,h1]
      exact sum _ (i-1).isLt
    rw [sub_add_cancel,add_comm] at h
    simpa [Finset.sum_add_distrib, he] using h
  · intro i j e
    have h : i+1 = j := Fin.ext (by rw [Fin.val_add_eq_of_add_lt (by rw [h1,e]; exact j.isLt),h1,e])
    dsimp only; rw [ite_eq_left h]
    exact le_add_of_nonneg_right (by split; exact nn _; exact le_rfl)

variable {ρ B δ M b : ℝ} (F : Frame m ρ)

def Frame.G (i j : Fin m) : ℝ := (if i=j then 1 else 0) - F.K i j

def Safe (δ M : ℝ) (i : Fin m) (f : Fin m → ℝ) : Prop :=
  (∀ j, 0 ≤ f j) ∧ (∑ j, f j) ≤ M ∧ ∀ j, j ≠ i → δ ≤ f j

def Ready (F : Frame m ρ) (b δ M : ℝ) (i : Fin m) (f : Fin m → ℝ) : Prop :=
  (∀ j, 0 ≤ f j) ∧ (∑ j, f j) ≤ M ∧ ∀ j, j ≠ i → δ ≤ f j ∨ b ≤ F.K i j

lemma ready_of_adjacent {i j : Fin m} {x : Fin m → ℝ} (s : Safe δ M i x)
    (e : b ≤ F.K j i) : Ready F b δ M j x := by
  refine ⟨s.1,s.2.1,fun k _ => ?_⟩
  by_cases h : k=i
  · exact .inr (h.symm ▸ e)
  exact .inl (s.2.2 k h)

inductive Walk (B δ M : ℝ) : (Fin m → ℝ) → (Fin m → ℝ) → ℕ → Prop
  | one {f y : Fin m → ℝ} (i : Fin m) (good : Safe δ M i y)
      (large : δ ≤ sigmoid (-(B*y i)))
      (step : ∀ j, f j = y j + sigmoid (-(B*y i))*F.G i j) : Walk B δ M f y 1
  | join {f y z : Fin m → ℝ} {u v : ℕ} (a : Walk B δ M f y u)
      (b : Walk B δ M y z v) : Walk B δ M f z (u+v)

structure Bounds (B δ M : ℝ) : Prop where
  pos : 0 < δ
  small : M ≤ 1/2
  tail : exp (-(B*δ)) ≤ δ

lemma tail_weight (x : ℝ) : sigmoid (-x) ≤ exp (-x) := by
  rw [sigmoid_def, neg_neg, exp_neg]
  exact inv_anti₀ (exp_pos x) (by linarith)

lemma transfer (h : Bounds B δ M) (bp : 0 < b) (bu : b ≤ 1)
    {i : Fin m} {f : Fin m → ℝ} (hf : Ready F b δ M i f) (a : 8*δ/b ≤ f i) :
    ∃ y, Walk F B δ M f y 1 ∧ Safe δ M i y ∧
      ∀ j, j ≠ i → f j + f i*((1-b)*F.K i j) ≤ y j := by
  have pay := (div_le_iff₀ bp).mp a
  have lo : 8*δ ≤ f i := pay.trans (mul_le_of_le_one_right (hf.1 i) bu)
  have fi := (Finset.single_le_sum (f := f) (fun j _ => hf.1 j) (Finset.mem_univ i)).trans hf.2.1
  have cont : Continuous (fun t : ℝ => t + sigmoid (-(B*t))) :=
    continuous_id.add (continuous_sigmoid.comp (continuous_const.mul continuous_id).neg)
  obtain ⟨t, ⟨tp,td⟩, ht⟩ := intermediate_value_Icc' h.pos.le cont.continuousOn (show
      f i ∈ Set.Icc (δ + sigmoid (-(B*δ))) (0 + sigmoid (-(B*0))) from
    ⟨by linarith [h.pos, (tail_weight (B*δ)).trans h.tail],
      by simpa using fi.trans h.small⟩)
  let q := sigmoid (-(B*t))
  change t + q = f i at ht
  have ql : f i/2 ≤ q := by linarith [h.pos]
  have qp : 0 ≤ q := sigmoid_nonneg _
  let y := fun j => f j - q * F.G i j
  have yi : y i = t := by simp [y, Frame.G,F.diag]; linarith
  have rise (j) (hj : j ≠ i) : f j + f i/2 * F.K i j ≤ y j := by
    simp only [y,Frame.G,ite_eq_right (Ne.symm hj)]
    linarith only [mul_le_mul_of_nonneg_right ql (F.nn i j)]
  have off (j) (hj : j ≠ i) : δ ≤ y j := by
    rcases hf.2.2 j hj with h₁|h₁
    · exact h₁.trans ((le_add_of_nonneg_right (mul_nonneg (half_pos
        (show 0 < f i by linarith [h.pos])).le (F.nn i j))).trans (rise j hj))
    linarith only [hf.1 j,pay,h.pos,rise j hj,mul_le_mul_of_nonneg_left h₁ (hf.1 i)]
  have sy : Safe δ M i y := by
    refine ⟨fun j => ?_, ?_, off⟩
    · by_cases e : j=i
      · rwa [e,yi]
      exact h.pos.le.trans (off j e)
    · simp only [y,Finset.sum_sub_distrib,← Finset.mul_sum]
      have hs : ∑ j, F.G i j = ρ := by simp [Frame.G,Finset.sum_sub_distrib,F.mass]
      rw [hs]
      exact (sub_le_self _ (mul_nonneg qp F.pos.le)).trans hf.2.1
  refine ⟨y, .one i sy ?_ ?_, sy, ?_⟩
  · rw [yi]; change δ ≤ q; linarith [h.pos]
  · intro j; rw [yi]; exact (sub_add_cancel (f j) (q*F.G i j)).symm
  · intro j hj
    simp only [y,Frame.G,ite_eq_right (Ne.symm hj)]
    linarith only [mul_le_mul_of_nonneg_right (show f i*(1-b) ≤ q by linarith [h.pos]) (F.nn i j)]

inductive Route (b : ℝ) : Fin m → ℝ → ℕ → Prop
  | last (i : Fin m) : Route b i 1 1
  | extend {i j : Fin m} {cost next u : ℝ} {length : ℕ} (r : ℕ)
      (child : Route b j next length) (ij : i.val+1=j.val)
      (edge : b ≤ F.K i j) (lo : 0 ≤ u) (hi : u ≤ 1)
      (gain : u ≤ (1-b)*F.K i j) (pay : next ≤ cost*(u^2)^r) :
      Route b i cost (1+r*(1+length))

variable {F} {i : Fin m} {cost : ℝ} {J : ℕ}

lemma Route.one (w : Route F b i cost J) : 1 ≤ cost := by
  induction w with
  | last => exact le_rfl
  | @extend i j cost next u length r _ _ _ lo hi _ pay ih =>
    have nn : 0 ≤ cost := by
      by_contra! h
      exact (not_lt_of_ge (ih.trans pay)) ((mul_nonpos_of_nonpos_of_nonneg h.le
        (by positivity)).trans_lt zero_lt_one)
    exact (ih.trans pay).trans (mul_le_of_le_one_right nn
      (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ lo hi)))

def Returns (F : Frame m ρ) (b B δ M : ℝ) (i : Fin m) (f : Fin m → ℝ) (n : ℕ) : Prop :=
  ∃ y, Walk F B δ M f y n ∧ Safe δ M i y ∧
    ∀ j : Fin m, j.val < i.val → f j + f i*((1-b)*F.K i j) ≤ y j

lemma Route.run (w : Route F b i cost J) (h : Bounds B δ M) (bp : 0 < b) (bu : b ≤ 1)
    (f : Fin m → ℝ) (hf : Ready F b δ M i f) (a : 8*δ/b*cost ≤ f i) :
    Returns F b B δ M i f J := by
  have dp := h.pos
  have p : 0 ≤ 8*δ/b := by positivity
  have base (j : Fin m) (x : Fin m → ℝ) (hx : Ready F b δ M j x) (lo : 8*δ/b ≤ x j) :
      Returns F b B δ M j x 1 := by
    obtain ⟨y,hy,sy,rise⟩ := transfer F h bp bu hx lo
    exact ⟨y,hy,sy,fun k hk => rise k (by omega)⟩
  induction w generalizing f with
  | last => exact base _ _ hf (by simpa using a)
  | @extend i j cost next u length r child ij edge lo hi gain pay ih =>
    have pos := child.one
    have unit := sub_nonneg.mpr bu
    have loop (t : ℕ) (x : Fin m → ℝ) (hx : Ready F b δ M i x)
        (start : 8*δ/b*next ≤ x i*(u^2)^t) : Returns F b B δ M i x (1+t*(1+length)) := by
      have small := pow_le_one₀ (sq_nonneg u) (pow_le_one₀ lo hi (n:=2)) (n:=t)
      have ok := start.trans (mul_le_of_le_one_right (hx.1 i) small)
      induction t generalizing x with
      | zero =>
        rw [zero_mul,add_zero]
        exact base _ _ hx ((le_mul_of_one_le_right p pos).trans ok)
      | succ t rec =>
        obtain ⟨y,w,sy,rise⟩ := transfer F h bp bu hx ((le_mul_of_one_le_right p pos).trans ok)
        have first : x i*u ≤ y j := by
          linarith only [hx.1 j,rise j (by omega),mul_le_mul_of_nonneg_left gain (hx.1 i)]
        have rem : 8*δ/b*next ≤ x i*u*u*(u^2)^t := by
          rw [pow_succ] at start
          convert start using 1; ring
        have small' : (u^2)^t ≤ 1 := pow_le_one₀ (sq_nonneg _) (pow_le_one₀ lo hi)
        have able : 8*δ/b*next ≤ y j := rem.trans
          ((mul_le_of_le_one_right (by have := hx.1 i; positivity) small').trans
            ((mul_le_of_le_one_right (mul_nonneg (hx.1 i) lo) hi).trans first))
        obtain ⟨z,wz,sz,back⟩ := ih y (ready_of_adjacent F sy (by rw [F.symm]; exact edge)) able
        have second : x i*u*u ≤ z i := by
          have v := back i (by omega)
          rw [F.symm j i] at v
          linarith only [v,sy.1 i,mul_le_mul first gain lo (sy.1 j)]
        have more := rem.trans (mul_le_mul_of_nonneg_right second (by positivity))
        obtain ⟨v,wv,sv,last⟩ := rec z (ready_of_adjacent F sz edge) more small'
          (more.trans (mul_le_of_le_one_right (sz.1 i) small'))
        refine ⟨v,?_,sv,?_⟩
        · rw [show 1+t.succ*(1+length) = 1+length+(1+t*(1+length)) by rw [Nat.succ_eq_add_one]; ring]
          exact .join (.join w wz) wv
        · intro l hl
          linarith only [rise l (by omega),back l (by omega),last l hl,
            mul_nonneg (sy.1 j) (mul_nonneg unit (F.nn j l)),
            mul_nonneg (sz.1 i) (mul_nonneg unit (F.nn i l))]
    apply loop r f hf
    exact (mul_le_mul_of_nonneg_left pay p).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right a (by positivity))

end
end LongTails.Proofs.LogisticWord

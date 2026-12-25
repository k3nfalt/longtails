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


def cycle (hm : 2 ≤ m) {ρ : ℝ} (hp : 0 < ρ) (hr : ρ ≤ 1/4) :
    {F : Frame m ρ // ∀ i j : Fin m, i.val + 1 = j.val → 1/4 ≤ F.K i j} := by
  letI : NeZero m := ⟨by omega⟩
  have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have ne : (1 : Fin m) ≠ 0 := fun e => by rw [e, Fin.val_zero] at h1; omega
  let a := (1-ρ)/2
  have ha : 0 ≤ a := by unfold a; linarith
  refine ⟨⟨fun i j => (if i + 1 = j then a else 0) + (if j + 1 = i then a else 0),
    hp, ?_, fun _ _ => add_comm .., ?_, ?_⟩, ?_⟩
  · intro i j; split_ifs <;> positivity
  · intro i
    have h : i + 1 ≠ i := fun e => ne (add_left_cancel (e.trans (add_zero i).symm))
    simp [h]
  · intro i
    have he (j : Fin m) : j + 1 = i ↔ j = i - 1 := eq_sub_iff_add_eq.symm
    simp only [Finset.sum_add_distrib, he]
    simp [a]
  · intro i j e
    have h : i+1 = j := Fin.ext (by rw [Fin.val_add_eq_of_add_lt (by rw [h1,e]; exact j.isLt),h1,e])
    dsimp only; rw [ite_eq_left h]; unfold a; split <;> linarith

variable {ρ B δ M : ℝ} (F : Frame m ρ)

def Frame.G (i j : Fin m) : ℝ := (if i=j then 1 else 0) - F.K i j

def Safe (δ M : ℝ) (i : Fin m) (f : Fin m → ℝ) : Prop :=
  (∀ j, 0 ≤ f j) ∧ (∑ j, f j) ≤ M ∧ ∀ j, j ≠ i → δ ≤ f j

def Ready (F : Frame m ρ) (δ M : ℝ) (i : Fin m) (f : Fin m → ℝ) : Prop :=
  (∀ j, 0 ≤ f j) ∧ (∑ j, f j) ≤ M ∧ ∀ j, j ≠ i → δ ≤ f j ∨ 1/4 ≤ F.K i j

lemma ready_of_adjacent {i j : Fin m} {x : Fin m → ℝ} (s : Safe δ M i x)
    (e : 1/4 ≤ F.K j i) : Ready F δ M j x := by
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

lemma transfer (h : Bounds B δ M) {i : Fin m} {f : Fin m → ℝ}
    (hf : (∀ j, 0 ≤ f j) ∧ (∑ j, f j) ≤ M ∧
      ∀ j, j ≠ i → δ ≤ f j ∨ δ ≤ f i/2*F.K i j) (a : 8*δ ≤ f i) :
    ∃ y, Walk F B δ M f y 1 ∧ Safe δ M i y ∧
      ∀ j, j ≠ i → f j + (f i-δ) * F.K i j ≤ y j := by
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
    linarith only [hf.1 j,h₁,rise j hj]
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
    linarith only [mul_le_mul_of_nonneg_right (show f i - δ ≤ q by linarith) (F.nn i j)]

lemma fire (h : Bounds B δ M) {i : Fin m} {f : Fin m → ℝ}
    (hf : Ready F δ M i f) (a : 8*δ ≤ f i) :
    ∃ y, Walk F B δ M f y 1 ∧ Safe δ M i y ∧
      ∀ j, j ≠ i → f j + f i/2 * F.K i j ≤ y j := by
  have r : ∀ j, j ≠ i → δ ≤ f j ∨ δ ≤ f i/2*F.K i j := by
    intro j hj
    exact (hf.2.2 j hj).imp_right (fun e => by nlinarith only [a,e,hf.1 i,h.pos])
  obtain ⟨y,w,s,t⟩ := transfer F h ⟨hf.1,hf.2.1,r⟩ a
  refine ⟨y,w,s,fun j hj => le_trans ?_ (t j hj)⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith [h.pos]) (F.nn i j))

def visits (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 1 + r*(1+visits r k)

lemma visits_bounds {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    r^k ≤ visits r k ∧ 1 + visits r k ≤ (2*r)^(k+1) := by
  induction k with
  | zero => simp only [visits,pow_zero,Nat.zero_add,pow_one]; omega
  | succ k ih =>
    rw [visits,pow_succ r,pow_succ (2*r)]
    constructor
    · nlinarith [ih.1]
    · have h := Nat.mul_le_mul_left r ih.2
      have h' : 1 ≤ (2*r)^(k+1) := Nat.one_le_pow _ _ (by omega)
      nlinarith

def Returns (B δ M : ℝ) (i : Fin m) (f : Fin m → ℝ) (n : ℕ) : Prop :=
  ∃ y, Walk F B δ M f y n ∧ Safe δ M i y ∧
    ∀ j : Fin m, j.val < i.val → f j + f i/2 * F.K i j ≤ y j

lemma block (edges : ∀ i j : Fin m, i.val + 1 = j.val → 1/4 ≤ F.K i j) (h : Bounds B δ M) (r k : ℕ) (i : Fin m) (hi : i.val+k < m)
    (f : Fin m → ℝ) (hf : Ready F δ M i f) (a : 8*δ*64^((r+1)*k+r) ≤ f i) :
    Returns F B δ M i f (visits r k) := by
  have base (j : Fin m) (x : Fin m → ℝ) (hx : Ready F δ M j x) (lo : 8*δ ≤ x j) :
      Returns F B δ M j x 1 := by
    obtain ⟨y,hy,sy,rise⟩ := fire F h hx lo
    exact ⟨y,hy,sy,fun u hu => rise u (by omega)⟩
  have pos := h.pos
  induction k generalizing i f with
  | zero =>
    apply base i f hf
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))).trans a
  | succ k ih =>
    let c : Fin m := ⟨i.val+1, by omega⟩
    have ic : i.val+1 = c.val := rfl
    have edge := edges i c ic
    have loop (t : ℕ) (x : Fin m → ℝ) (hx : Ready F δ M i x)
        (lo : 8*δ*64^((r+1)*(k+1)+t) ≤ x i) :
        Returns F B δ M i x (1 + t*(1+visits r k)) := by
      induction t generalizing x with
      | zero =>
        rw [zero_mul,add_zero]
        exact base i x hx ((le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ (by norm_num))).trans lo)
      | succ t rec =>
        let z := 8*δ*64^((r+1)*(k+1)+t)
        have z0 : 8*δ ≤ z := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
        rw [← Nat.add_assoc,pow_succ,← mul_assoc] at lo
        change z*64 ≤ x i at lo
        obtain ⟨y,w,sy,rise⟩ := fire F h hx (by linarith)
        have yc : 8*z ≤ y c := by
          have v := rise c (by omega)
          nlinarith only [v,hx.1 c,hx.1 i,edge,lo]
        have hh : 8*δ*64^((r+1)*k+r) ≤ y c := by
          have zz : 8*δ*64^((r+1)*k+r) ≤ z := by
            dsimp only [z]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
              (by rw [Nat.mul_succ]; omega)) (by positivity)
          linarith
        have ss := ready_of_adjacent F sy (j := c) (by rw [F.symm]; exact edge)
        obtain ⟨u,wu,su,gain⟩ := ih c (by omega) y ss hh
        have ui : z ≤ u i := by
          have v := gain i (by omega)
          rw [F.symm c i] at v
          nlinarith only [v,sy.1 i,sy.1 c,edge,yc]
        obtain ⟨v,wv,sv,last⟩ := rec u (ready_of_adjacent F su edge) ui
        refine ⟨v,?_,sv,?_⟩
        · rw [show 1+t.succ*(1+visits r k) = 1+visits r k+(1+t*(1+visits r k)) by rw [Nat.succ_eq_add_one]; ring]
          exact .join (.join w wu) wv
        · intro j hj
          have v₁ := gain j (by omega)
          have v₂ := last j hj
          linarith only [rise j (by omega),v₁,v₂,mul_nonneg (half_pos (by linarith : 0 < y c)).le
            (F.nn c j), mul_nonneg (half_pos (by linarith : 0 < u i)).le (F.nn i j)]
    exact loop r f hf a

end
end LongTails.Proofs.LogisticWord

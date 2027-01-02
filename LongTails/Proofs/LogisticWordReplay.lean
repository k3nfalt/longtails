import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Proofs.LogisticWordFrame
import LongTails.Proofs.SeparableLogisticGramInverse

open Real
namespace LongTails.Proofs.LogisticWord
noncomputable section

variable {m : ℕ} {ρ s θ B δ : ℝ} {F : Frame m ρ} {y : Fin m → ℝ}

def mult (θ : ℝ) : Index m → ℝ := Sum.elim (fun _ => 1) (fun _ => θ)

def Near (s e : ℝ) (x : Index m → ℝ) (f : Fin m → ℝ) : Prop :=
  (∀ i, |x (.inl i) - f i| ≤ e) ∧ s/2 - ∑ i, f i - e ≤ x starIdx

def err (B δ : ℝ) (k : ℕ) := (4*B^2)^k * exp (-(B*δ/2))

structure Run (P : Lift F s θ y) (B δ : ℝ) (J : ℕ) (x : ℕ → Index m → ℝ) : Prop where
  dp : 0 < δ
  ds : δ ≤ s/100
  du : δ ≤ 1
  big : 1 ≤ B
  tp : 1 ≤ θ
  n : m+θ ≤ B
  bounded : ∀ i j, |matrix F P.l P.a i j| ≤ 1
  budget : 8*B*err B δ J ≤ δ
  step : ∀ k j, x (k+1) j = x k j +
    ∑ i, mult θ i * sigmoid (-(B*x k i)) * matrix F P.l P.a i j

variable {P : Lift F s θ y} {J : ℕ} {x : ℕ → Index m → ℝ}

lemma replay_one (R : Run P B δ J x) {k : ℕ} (hk : k < J) (i : Fin m)
    {f z : Fin m → ℝ} (good : Safe δ (s/100) i z)
    (large : δ ≤ sigmoid (-(B*z i)))
    (step : ∀ j, f j = z j + sigmoid (-(B*z i))*F.G i j)
    (hx : Near s (err B δ k) (x k) z) :
    Near s (err B δ (k+1)) (x (k+1)) f ∧ δ/2 ≤ sigmoid (-(B*x k (.inl i))) := by
  let e := err B δ k
  let q := sigmoid (-(B*z i))
  have bp : 0 < B := by linarith [R.big]
  have ep : 0 ≤ e := by unfold e err; positivity
  have one : 1 ≤ 4*B^2 := by nlinarith [R.big]
  have low : exp (-(B*δ/2)) ≤ e :=
    le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ one)
  have be : 8*B*e ≤ δ := by
    apply le_trans _ R.budget
    unfold e err
    gcongr
  have de : 8*e ≤ δ := by nlinarith only [be,mul_le_mul_of_nonneg_right R.big ep]
  have close : |sigmoid (-(B*x k (.inl i))) - q| ≤ 3*B*e := by
    have h := (abs_le.mp (hx.1 i)).1
    have h1 : -1 ≤ B*x k (.inl i) := by
      nlinarith only [mul_le_mul_of_nonneg_left h bp.le,
        mul_nonneg bp.le (good.1 i),be,R.du]
    apply (SeparableLogisticGramInverse.sigmoid_close h1
      (show -1 ≤ B*z i by linarith [mul_nonneg bp.le (good.1 i)])).trans
    rw [neg_neg,← mul_sub,abs_mul,abs_of_pos bp,mul_assoc]
    exact mul_le_mul exp_one_lt_three.le (mul_le_mul_of_nonneg_left (hx.1 i) bp.le)
      (by positivity) (by norm_num)
  have away (j : Index m) (hj : j ≠ .inl i) : δ/2 ≤ x k j := by
    rcases j with j|⟨⟩
    · have h := good.2.2 j (fun t => hj (congrArg Sum.inl t))
      linarith only [de,h,(abs_le.mp (hx.1 j)).1,R.dp]
    · change _ ≤ x k starIdx
      linarith only [de,hx.2,good.2.1,R.ds,R.dp]
  have mp (j : Index m) : 0 ≤ mult θ j := by
    cases j <;> simp [mult]; linarith [R.tp]
  have residual (j : Index m) :
      |x (k+1) j - (x k j + q*matrix F P.l P.a (.inl i) j)| ≤ 3*B^2*e := by
    let a := fun t : Index m => if t = .inl i then q else 0
    let G := matrix F P.l P.a
    have single : q*G (.inl i) j = ∑ t, mult θ t*a t*G t j := by
      simp [a,mul_ite,ite_mul,mult]
    rw [R.step,add_sub_add_left_eq_sub,single,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ t : Index m, mult θ t*(3*B*e) := by
        apply Finset.sum_le_sum; intro t _
        have h : |sigmoid (-(B*x k t)) - a t| ≤ 3*B*e := by
          by_cases hi : t = .inl i
          · subst t; simpa [a] using close
          rw [show a t = 0 from ite_eq_right hi,sub_zero,abs_of_nonneg (sigmoid_nonneg _)]
          apply (tail_weight _).trans
          have h := mul_le_mul_of_nonneg_left (away t hi) bp.le
          exact (exp_le_exp.mpr (by linarith only [h] : -(B*x k t) ≤ -(B*δ/2))).trans
            (low.trans (le_mul_of_one_le_left ep (by linarith [R.big])))
        dsimp only [G]
        rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (mp t)]
        exact (mul_le_of_le_one_right (by have := mp t; positivity) (R.bounded t j)).trans
          (mul_le_mul_of_nonneg_left h (mp t))
      _ = (m+θ)*(3*B*e) := by rw [← Finset.sum_mul]; simp [Fintype.sum_sum_type,mult]
      _ ≤ B*(3*B*e) := mul_le_mul_of_nonneg_right R.n (by positivity)
      _ = _ := by ring
  have next : e + 3*B^2*e ≤ err B δ (k+1) := by
    rw [show err B δ (k+1) = 4*B^2*e by unfold e err; rw [pow_succ]; ring]
    nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ B^2 by nlinarith [R.big]) ep]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j
    have h := abs_le.mp (residual (.inl j))
    change -_ ≤ _ - (_ + q*F.G i j) ∧ _ - (_ + q*F.G i j) ≤ _ at h
    rw [step]; change |_ - (z j + q*F.G i j)| ≤ _
    exact abs_le.mpr (by constructor <;> linarith only [h.1,h.2,(abs_le.mp (hx.1 j)).1,
      (abs_le.mp (hx.1 j)).2,next])
  · have h := (abs_le.mp (residual starIdx)).1
    change -_ ≤ x (k+1) starIdx - (x k starIdx + q*(-P.l i)) at h
    have mass : ∑ j, f j = ∑ j, z j + q*ρ := by
      simp_rw [step]
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp [Frame.G,Finset.sum_sub_distrib,F.mass,q]
    rw [mass]
    linarith only [h,hx.2,next,mul_le_mul_of_nonneg_left (P.small i).2
      (show 0 ≤ q from sigmoid_nonneg _)]
  · change δ ≤ q at large
    linarith only [(abs_le.mp close).1,large,be,R.dp]

lemma replay (R : Run P B δ J x) {u : ℕ} {f z : Fin m → ℝ}
    (w : Walk F B δ (s/100) f z u) {k : ℕ} (hk : k+u ≤ J)
    (hx : Near s (err B δ k) (x k) z) :
    Near s (err B δ (k+u)) (x (k+u)) f ∧
    ∀ t, k ≤ t → t < k+u → ∃ i : Fin m, δ/2 ≤ sigmoid (-(B*x t (.inl i))) := by
  induction w generalizing k with
  | one i good large step =>
    obtain ⟨hn,hi⟩ := replay_one R hk i good large step hx
    exact ⟨hn,fun t a b => by rw [show t=k by omega]; exact ⟨i,hi⟩⟩
  | @join f y z u v _ _ a b =>
    obtain ⟨hy,hb⟩ := b (by omega : k+v ≤ J) hx
    obtain ⟨hf,ha⟩ := a (by omega : k+v+u ≤ J) hy
    rw [show k+(u+v)=k+v+u by omega]
    exact ⟨hf,fun t h l => if e : t < k+v then hb t h e else ha t (by omega) l⟩

end
end LongTails.Proofs.LogisticWord

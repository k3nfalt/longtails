import LongTails.Proofs.LogisticNeighborLinearWeight

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open Real

variable {d : ℕ} {C : Chain d} {t : ℕ} {f g : Site d → ℝ}

def Count (C : Chain d) (f : Site d → ℝ) (t : ℕ) : Prop :=
  ∀ (X : ℝ) (z : Site d → ℝ), (∀ i, 0 ≤ z i) → ∑ i, z i ≤ exp X →
    (∀ i, i ≠ Fin.last d → ∑ j, C.A i j * z j = 0) →
    (∑ j, C.A (Fin.last d) j * z j) ≤ 21*C.s*exp X →
    ∑ j, f j * z j ≤ C.B*exp X + t*(100*C.B)*(21*C.s*exp X)

lemma Count.start (small : ∀ j, f j < C.B) : Count C f 0 := by
  intro X z pos mass _ _
  rw [Nat.cast_zero,zero_mul,zero_mul,add_zero]
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (small i).le (pos i))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left mass C.b_pos.le

lemma Count.extend {i : Site d} {q : ℝ} (P : Count C f t) (M : Move C i q f g) :
    Count C g (t+1) := by
  intro X z pos mass flat last
  have gain : q*(∑ j, C.A i j*z j) ≤ 100*C.B*(21*C.s*exp X) := by
    have b := C.b_pos
    have s := C.s_pos
    by_cases hi : i = Fin.last d
    · subst i
      exact (mul_le_mul_of_nonneg_left last
        (by linarith only [M.lower,b] : 0 ≤ q)).trans
          (mul_le_mul_of_nonneg_right (M.upper rfl) (by positivity))
    rw [flat i hi,mul_zero]
    positivity
  have diff : ∑ j, g j * z j = (∑ j, f j * z j) + q*(∑ j, C.A i j*z j) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [M.update]
    ring
  rw [diff,Nat.cast_succ]
  linarith only [P X z pos mass flat last,gain]

lemma Count.duration (P : Count C (target C) t)
    {H L κ X : ℝ} (hH : 0 < H) (hL : 128 ≤ L) (hk : 0 < κ)
    (hs : C.s = 4/κ) (hb : C.B = 8192*C.h*sqrt L/H)
    (hX : 0 ≤ X) (hXL : X ≤ L/128) (hd : (d:ℝ) ≤ 5*L) (hp : ∀ i, 1/(105*L) ≤ C.π i)
    (small : C.B * exp (L/2) ≤ C.D) (dist : C.s*(5*L)*(105*L)^2 ≤ X^2) :
    κ*H/(2^64*sqrt L*exp X) ≤ (t:ℝ) := by
  obtain ⟨z,pos,first,mass,flat,last⟩ := linear_test C hL hX hd hp dist
  have b := C.b_pos
  have h := C.h_pos
  have s := C.s_pos
  have lp : 0 < L := by linarith
  have begin_le : 44*exp X ≤ exp (L/2) := by
    have h : 44 ≤ exp (L/2-X) :=
      le_trans (by linarith : (44:ℝ) ≤ L/2-X+1) (add_one_le_exp _)
    rwa [exp_sub,le_div_iff₀ (exp_pos X)] at h
  have low : C.D/21 ≤ ∑ j, target C j*z j := by
    have nonneg (j : Site d) (_ : j ∈ Finset.univ) : 0 ≤ target C j*z j := by
      apply mul_nonneg _ (pos j)
      unfold target
      split <;> linarith only [b,C.d_pos]
    apply le_trans _ (Finset.single_le_sum nonneg (Finset.mem_univ 0))
    rw [target,ite_eq_left rfl]
    linarith only [mul_le_mul_of_nonneg_left first C.d_pos.le]
  have needed : C.D/44 ≤ t*(100*C.B)*(21*C.s*exp X) := by
    linarith only [low,P X z pos mass flat last,small,mul_le_mul_of_nonneg_left begin_le b.le,C.d_pos]
  apply le_of_mul_le_mul_right _ (show 0 < 100*C.B*(21*C.s*exp X) by positivity)
  rw [← mul_assoc (t:ℝ)]
  apply le_trans _ needed
  rw [C.d_eq,hs,hb]
  field_simp
  norm_num

def attenuation (L κ : ℝ) := 500*L*sqrt L/sqrt κ

lemma attenuation_bounds {L κ : ℝ} (hL : 128 ≤ L) (hκ : 2^32*L ≤ κ) :
    0 ≤ attenuation L κ ∧ attenuation L κ ≤ L/128 ∧
    4/κ*(5*L)*(105*L)^2 ≤ (attenuation L κ)^2 := by
  have lp : 0 < L := by linarith
  have kp : 0 < κ := by linarith
  unfold attenuation
  have he : (500*L*sqrt L/sqrt κ)^2 = (500*L)^2*L/κ := by
    rw [div_pow,mul_pow,sq_sqrt kp.le,sq_sqrt lp.le]
  refine ⟨by positivity,?_,?_⟩
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [he,div_le_iff₀ kp]
    nlinarith only [mul_le_mul_of_nonneg_left hκ (sq_nonneg L),pow_pos lp 3]
  · rw [he]
    field_simp
    norm_num

end LongTails.Proofs.LogisticNeighbor

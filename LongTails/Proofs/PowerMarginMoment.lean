import LongTails.Proofs.PowerMarginJet
import LongTails.Proofs.CappedProximalSampling

open Real Finset OracleTemplate.MatrixGeneralizedZO
open scoped RealInnerProductSpace BigOperators

namespace LongTails.Proofs.PowerMarginMoment

open PowerMarginHash PowerMarginMesh PowerMarginJet

variable {d m n k : ℕ} {h : ℝ}

lemma dominate (a : Fin m → ℝ) (H : 0 ≤ h) (hk : 0 < k) (hk' : k ≤ 3) :
    ((∑ i, h * |a i|)^k)^2 ≤
      (((m:ℝ)*h)^k)^2 * ∑ i, (1 + a i^6) := by
  by_cases hm : m = 0
  · subst m
    simp [hk.ne']
  have : NeZero m := ⟨hm⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |a i|) univ_nonempty
  have hu : ∑ j, h*|a j| ≤ (m:ℝ)*h*|a i| := by
    simpa [mul_assoc] using sum_le_sum (s:=univ)
      (fun j hj => mul_le_mul_of_nonneg_left (hi j hj) H)
  refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hu k) 2).trans ?_
  rw [mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (single_le_sum (fun j _ =>
    show 0 ≤ 1+a j^6 by positivity) (mem_univ i))
  rw [← pow_mul]
  by_cases ha : |a i| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg _) ha).trans (le_add_of_nonneg_right (by positivity))
  have hh := pow_le_pow_right₀ (le_of_not_ge ha) (show k*2 ≤ 6 by omega)
  rw [Even.pow_abs (by decide : Even 6)] at hh
  exact hh.trans (le_add_of_nonneg_left zero_le_one)

noncomputable def rate (m : ℕ) (h : ℝ) := m*C/h*(1000*(m+1:ℝ))

lemma moments {v : Space d} (hv : ‖v‖ ≤ 1) (hh : 0 < h) (hk : 0 < k) (hk' : k ≤ 3) :
    (𝔼 R : Sketch m d, ((∑ i, C*|⟪v,signVec (R i)⟫/h|)^k)^2) ≤ (rate m h ^ k)^2 := by
  have hc : 0 ≤ C := zero_le_one.trans Cpos
  have he (R : Sketch m d) (i) :
      C*|⟪v,signVec (R i)⟫/h| = (C/h)*|⟪v,signVec (R i)⟫| := by
    rw [abs_div,abs_of_pos hh]; ring
  simp_rw [he]
  refine (expect_le_expect (fun R _ => dominate
    (fun i => ⟪v,signVec (R i)⟫) (div_nonneg hc hh.le) hk hk')).trans ?_
  simp only [← mul_expect,expect_sum_comm]
  unfold rate
  rw [← mul_div_assoc,mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha (i : Fin m) :
      (𝔼 R : Sketch m d, (1 + ⟪v,signVec (R i)⟫^6)) ≤ 1000000 := by
    rw [CappedProximalSampling.uniform_coordinate_mean i
      (fun r => 1+⟪v,signVec r⟫^6),expect_add_distrib,expect_const univ_nonempty]
    linarith only [sixth hv]
  apply (sum_le_sum fun i _ => ha i).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  exact le_trans (by nlinarith : (m:ℝ)*1000000 ≤ (1000*(m+1:ℝ))^2)
    (pow_le_pow_left₀ (by positivity) (le_self_pow₀ (by linarith : 1 ≤ 1000*(m+1:ℝ)) hk.ne') 2)

lemma control {x v : Space d} (hh : 0 < h) (hn : √d < (n:ℝ)*h) (hx : ‖x‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (m : ℕ) :
    Bound (fun u : Label m d n => fun t => weight h (x+t • v) u) (rate m h) := by
  refine ⟨fun i k => ((along hh hn hx i.1 v).1 i.2 k).div_const _,fun k hk => ?_⟩
  by_cases hp : k = 0
  · simpa [hp] using (total hh hn hx m).le
  have hc : (0:ℝ) < Fintype.card (Sketch m d) := by exact_mod_cast Fintype.card_pos
  simp only [PowerMarginMesh.weight,Fintype.sum_prod_type,iteratedDeriv_div_const,div_pow,sq_sqrt hc.le,← sum_div]
  rw [← Fintype.expect_eq_sum_div_card]
  exact (expect_le_expect (fun R _ => (along hh hn hx R v).2 k hk)).trans
    (moments hv hh (Nat.pos_of_ne_zero hp) hk)

end LongTails.Proofs.PowerMarginMoment

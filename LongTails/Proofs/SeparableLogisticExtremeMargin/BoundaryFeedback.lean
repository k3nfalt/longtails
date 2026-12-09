import LongTails.Proofs.SeparableLogisticExtremeMargin.WeakFeedback

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Boundary
open LongTails.Proofs.SeparableLogisticExtremeMargin.Feedback
variable {E : Fin 5→Type*} [∀i,MetricSpace (E i)] [∀i,CompleteSpace (E i)] [∀i,Nonempty (E i)]

lemma solve {h : ℝ} (hh : 2^100≤h) (f : ∀ i,(∀ j,E j)→E i)
    (lip : ∀ (i : Fin 5) (x y : ∀ j,E j) (K : ℝ),0≤K → (∀ j : Fin 5,j.val < i.val → dist (x j) (y j)≤K) →
      dist (f i x) (f i y)≤h^8*K+dist x y/h^60) :
    ∃ z : ∀ j,E j,∀ i,z i=f i z := by
  let full := fun x i => f i x
  have h1 : 1≤h := by linarith only [hh]
  have h0 : 0<h := by linarith only [hh]
  have d : 1/h^60∈Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one (pow_pos h0 _)).mpr (one_le_pow₀ h1)⟩
  have cube : h^8+1≤2*h^8 := by linarith only [one_le_pow₀ h1 (n:=8)]
  have P := pow_le_pow_left₀ (by positivity : 0≤h^8+1) cube 5
  have extra : 320≤h^20 := by
    have m := pow_le_pow_right₀ h1 (show 1≤20 by norm_num)
    rw [pow_one] at m
    linarith only [m,hh]
  have small : (5:ℝ)*(1/h^60)*(h^8+1)^5≤1/2 := by
    apply (mul_le_mul_of_nonneg_left P (by positivity : 0≤5*(1/h^60))).trans
    rw [show h^60=h^40*h^20 by ring];field_simp
    nlinarith only [extra]
  obtain ⟨z,hz⟩ := fixed (m:=5) full (fun i x y => dist (x i) (y i)) (pow_nonneg h0.le 8) d
    (fun i x y => dist_le_pi_dist x y i) (fun _ _ r hr h => (dist_pi_le_iff hr).mpr h)
    (fun i x y a ha bound => by
      change dist (f i x) (f i y)≤_
      simpa only [div_eq_mul_inv,one_mul,mul_comm (h^60)⁻¹] using lip i x y a ha bound) (by exact_mod_cast small)
  exact ⟨z,fun i => (congrFun hz i).symm⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.Boundary

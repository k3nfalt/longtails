import LongTails.Proofs.SeparableLogisticTrajectory
import LongTails.Proofs.SeparableLogisticCounting

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticMass

namespace LongTails.Proofs.SeparableLogisticCoverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def touch (x : ι → E) (B θ : ℝ) (t : ℕ) : Finset ι :=
  Finset.univ.filter fun i => θ ≤ weight x B t i

omit [DecidableEq ι] in
lemma norm_point_le (x : ι → E) (B : ℝ) (hx : ∀ i, ‖x i‖ ≤ 1) (t : ℕ) :
    ‖point x B t‖ ≤ total x B t := by
  simpa [point, total, coeff] using norm_diff_le x B hx (Nat.zero_le t)

lemma full_block (x : ι → E) {B θ γ : ℝ} (u : E) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hu : ‖u‖ = 1) (hsep : ∀ i, γ ≤ ⟪u, x i⟫) (hγ : 0 < γ) (hB : 0 < B) (hθ : 0 < θ)
    (A : Finset ι) {s t v T : ℕ} (hst : s ≤ t) (htv : t ≤ v) (hvT : v ≤ T)
    (hfeas : ∀ i, 0 ≤ ⟪point x B s, x i⟫)
    (ha : ∀ k, s ≤ k → k < v → touch x B θ k ⊆ A)
    (hfull : ∀ i ∈ A, ∃ k, t ≤ k ∧ k < v ∧ i ∈ touch x B θ k) :
    let S := total x B v - total x B s
    let M := total x B v - total x B t
    γ ^ 2 * S ^ 2 ≤ (1 / (B * θ) + M) * S +
      total x B T * ((Fintype.card ι : ℝ) * T * θ) := by
  let c := fun i => coeff x B v i - coeff x B s i
  have hvt := total_mono x B hvT
  have htc := total_mono x B htv
  have hmT : 0 ≤ total x B T := Finset.sum_nonneg fun i _ => coeff_nonneg x B T i
  have he : point x B s + ∑ i, c i • x i = point x B v := point_interval x B s v
  have hs : (∑ i, c i) = total x B v - total x B s := Finset.sum_sub_distrib _ _
  have hc (i : ι) : 0 ≤ c i := sub_nonneg.mpr (coeff_mono x B i (hst.trans htv))
  have hg (i : ι) (hi : i ∉ A) : c i ≤ (T : ℝ) * θ := by
    calc
      _ ≤ ((v - s : ℕ) : ℝ) * θ := by
        apply coeff_interval_le x B θ s v (hst.trans htv) i
        intro k hsk hkv
        by_contra! h
        exact hi (ha k hsk hkv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le⟩))
      _ ≤ _ := by gcongr; omega
  have hsum : ∑ i ∈ Aᶜ, c i ≤ (Fintype.card ι : ℝ) * T * θ := by
    calc
      _ ≤ ∑ _i ∈ Aᶜ, (T : ℝ) * θ :=
        Finset.sum_le_sum fun i hi => hg i (Finset.mem_compl.mp hi)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        gcongr
        exact Finset.card_le_univ _
  have h := covering_mass x c (point x B s) u A (γ := γ) (τ := 1 / (B * θ))
    (M := total x B v - total x B t) (H := total x B T) hu hγ.le hc hsep hfeas
  have hh := h (by
      intro i hi
      obtain ⟨k, htk, hkv, hk⟩ := hfull i hi
      have hθk := (Finset.mem_filter.mp hk).2
      have hh := margin_touched x hB hθ k i hθk
      have hm := (abs_le.mp (margin_move x B hx hkv.le i)).2
      rw [he]
      linarith [total_mono x B htk]) (by
      intro i _
      rw [he]
      have hh := real_inner_le_norm (point x B v) (x i)
      have hn := mul_le_mul_of_nonneg_left (hx i) (norm_nonneg (point x B v))
      linarith [norm_point_le x B hx v]) (add_nonneg (by positivity) (sub_nonneg.mpr htc))
  dsimp only
  rw [hs] at hh
  linarith [mul_le_mul_of_nonneg_left hsum hmT]

lemma fraction_of_mass {γ m S M τ U : ℝ} (hm : 0 < m) (hS : m ≤ S)
    (hτ : τ ≤ γ^2*m/4) (hU : U ≤ γ^2*m^2/4)
    (h : γ^2*S^2 ≤ (τ+M)*S + U) : (γ^2/2)*S ≤ M := by
  apply (mul_le_mul_iff_left₀ (hm.trans_le hS)).mp
  have h₁ : τ ≤ γ^2*S/4 := by nlinarith [mul_le_mul_of_nonneg_left hS (sq_nonneg γ)]
  have h₂ : U ≤ γ^2*S^2/4 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hS 2) (sq_nonneg γ)]
  nlinarith [mul_le_mul_of_nonneg_right h₁ (hm.le.trans hS)]

lemma missing_block (x : ι → E) {B θ γ m : ℝ} (u : E) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hu : ‖u‖ = 1) (hsep : ∀ i, γ ≤ ⟪u, x i⟫) (hγ : 0 < γ) (hB : 0 < B)
    (hθ : 0 < θ) (hm : 0 < m) {s l K T : ℕ} (hl : 0 < l) (hend : s+(K+1)*l ≤ T)
    (A : Finset ι) (hfeas : ∀ i, 0 ≤ ⟪point x B s, x i⟫)
    (ha : ∀ t, s ≤ t → t < s+(K+1)*l → touch x B θ t ⊆ A)
    (hmass : m ≤ ∑ i, weight x B s i)
    (htau : 1 / (B*θ) ≤ γ^2*m/4)
    (hghost : total x B T * ((Fintype.card ι : ℝ) * T * θ) ≤ γ^2*m^2/4)
    (hgrowth : total x B T < (1+γ^2/2)^K*m) :
    ∃ k < K+1, ∃ i ∈ A, ∀ j < l, i ∉ touch x B θ (s+k*l+j) := by
  let P := fun j : ℕ => total x B (s+j*l) - total x B s
  have hmono : Monotone P := fun i j hij =>
    sub_le_sub_right (total_mono x B (Nat.add_le_add_left (Nat.mul_le_mul_right l hij) s)) _
  have hfirst : m ≤ P 1 := by
    dsimp [P]; rw [one_mul]
    have hi := total_mono x B (show s+1 ≤ s+l by omega)
    rw [total_succ] at hi
    linarith
  have hnon : 0 ≤ total x B s := Finset.sum_nonneg fun i _ => coeff_nonneg x B s i
  have hp : P (K+1) < (1+γ^2/2)^K*m := by
    dsimp only [P]; linarith [total_mono x B hend]
  obtain ⟨k, hk, hsmall⟩ := SeparableLogisticCounting.small_block
    (by positivity : 0 ≤ γ^2/2) hmono hfirst hp
  refine ⟨k+1, by omega, ?_⟩
  by_contra! h
  let t := s+(k+1)*l
  let v := s+(k+2)*l
  have hsv : s ≤ t := by dsimp [t]; omega
  have htv : t ≤ v := Nat.add_le_add_left (Nat.mul_le_mul_right l (by omega)) s
  have he : v ≤ s+(K+1)*l := Nat.add_le_add_left (Nat.mul_le_mul_right l (by omega)) s
  have hcov := full_block x u hx hu hsep hγ hB hθ A hsv htv (he.trans hend) hfeas
    (fun j hj hj' => ha j hj (hj'.trans_le he)) (by
      intro i hi
      obtain ⟨j, hj, hmem⟩ := h i hi
      have hv : v = t + l := by
        dsimp [v,t]
        rw [show k+2 = (k+1)+1 by omega, Nat.add_mul, one_mul, Nat.add_assoc]
      exact ⟨t+j, Nat.le_add_right _ _, hv ▸ Nat.add_lt_add_left hj t, hmem⟩)
  have hS : m ≤ P (k+2) := hfirst.trans (hmono (by omega))
  have hf := fraction_of_mass hm hS htau hghost hcov
  dsimp only [P] at hsmall hf
  dsimp only [t,v] at hf
  linarith

end LongTails.Proofs.SeparableLogisticCoverage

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


lemma singleton_weight (x : ι → E) (B : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (t : ℕ) (i : ι)
    (hsub : touch x B θ t ⊆ {i}) :
    (∑ j, weight x B t j) ≤ weight x B t i + (Fintype.card ι : ℝ)*θ := by
  have hj (j : ι) (hj : j ∈ Finset.univ.erase i) : weight x B t j ≤ θ := by
    by_contra! h
    exact Finset.ne_of_mem_erase hj (Finset.mem_singleton.mp (hsub
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le⟩)))
  have h := Finset.sum_le_sum (s := Finset.univ.erase i) hj
  rw [Finset.sum_const, nsmul_eq_mul] at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Finset.card_le_univ (Finset.univ.erase i)
  linarith [mul_le_mul_of_nonneg_right hcard hθ]

lemma singleton_margin (x : ι → E) {B θ γ : ℝ} (u : E) (i : ι) (t : ℕ)
    (hx : ∀ j, ‖x j‖ ≤ 1) (hu : ‖u‖ = 1) (hsep : γ ≤ ⟪u, x i⟫) (hγ : 0 ≤ γ)
    (hθ : 0 ≤ θ) (hw : 0 ≤ ⟪point x B t, x i⟫) (hsub : touch x B θ t ⊆ {i}) :
    weight x B t i * γ^2 - (Fintype.card ι : ℝ)*θ ≤ ⟪point x B (t+1), x i⟫ := by
  have hγ' := hsep.trans (real_inner_le_norm _ _)
  rw [hu, one_mul] at hγ'
  have hsq := pow_le_pow_left₀ hγ hγ' 2
  have hterm (j : ι) (hj : j ∈ Finset.univ.erase i) :
      -θ ≤ weight x B t j * ⟪x j, x i⟫ := by
    have hq : weight x B t j ≤ θ := by
      by_contra! h
      exact Finset.ne_of_mem_erase hj (Finset.mem_singleton.mp (hsub
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le⟩)))
    have hi : -⟪x j, x i⟫ ≤ 1 := by
      calc
        _ ≤ |-⟪x j, x i⟫| := le_abs_self _
        _ = |⟪x j, x i⟫| := abs_neg _
        _ ≤ ‖x j‖ * ‖x i‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul (hx j) (hx i) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hq' : 0 ≤ weight x B t j := Real.sigmoid_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hi hq']
  have h := Finset.sum_le_sum (s := Finset.univ.erase i) hterm
  rw [Finset.sum_const, nsmul_eq_mul] at h
  change _ ≤ ⟪point x B t + ∑ j, weight x B t j • x j, x i⟫
  rw [inner_add_left, sum_inner]
  simp only [real_inner_smul_left]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq]
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Finset.card_le_univ (Finset.univ.erase i)
  nlinarith [mul_le_mul_of_nonneg_right hcard hθ,
    mul_le_mul_of_nonneg_left hsq (show 0 ≤ weight x B t i from Real.sigmoid_nonneg _)]

lemma no_singleton (x : ι → E) {B θ γ m : ℝ} (u : E) (i : ι) (t : ℕ)
    (hx : ∀ j, ‖x j‖ ≤ 1) (hu : ‖u‖ = 1) (hsep : γ ≤ ⟪u, x i⟫)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hm : 0 < m) (hB : 0 < B) (hθ : 0 < θ)
    (hsize : (Fintype.card ι : ℝ)*θ ≤ γ^2*m/8) (hτ : 1/(B*θ) ≤ γ^2*m/4)
    (hw : 0 ≤ ⟪point x B t, x i⟫) (h₀ : m ≤ ∑ j, weight x B t j)
    (h₁ : m ≤ ∑ j, weight x B (t+1) j) :
    ¬ (touch x B θ t ⊆ {i} ∧ touch x B θ (t+1) ⊆ {i}) := by
  rintro ⟨hs₀, hs₁⟩
  let d := (Fintype.card ι : ℝ)*θ
  have hγsq : γ^2 ≤ 1 := pow_le_one₀ hγ.le hγ'
  have hd : d ≤ m/8 := by dsimp [d]; nlinarith [mul_le_mul_of_nonneg_right hγsq hm.le]
  have hd' : θ ≤ d := by
    have hc : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩)
    simpa [d] using mul_le_mul_of_nonneg_right hc hθ.le
  have hw₀ := singleton_weight x B hθ.le t i hs₀
  have hw₁ := singleton_weight x B hθ.le (t+1) i hs₁
  change _ ≤ _ + d at hw₀ hw₁
  have hq : m/2 ≤ weight x B t i := by linarith
  have hq' : θ ≤ weight x B (t+1) i := by linarith
  have hlo := singleton_margin x u i t hx hu hsep hγ.le hθ.le hw hs₀
  have hhi := margin_touched x hB hθ (t+1) i hq'
  nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg γ), mul_pos (sq_pos_of_pos hγ) hm]

end LongTails.Proofs.SeparableLogisticCoverage

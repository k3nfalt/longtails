import LongTails.Proofs.AgingChainSpread
import LongTails.Proofs.AgingChainSmooth
import LongTails.Proofs.EllSmoothChain

open scoped BigOperators RealInnerProductSpace Topology

namespace LongTails.Proofs.AgingChainFunction

open LongTails.Proofs.AgingChainProfiles LongTails.Proofs.AgingChainModes
open LongTails.Proofs.AgingChainLine LongTails.Proofs.AgingChainUpper
open LongTails.Proofs.AgingChainHeavy LongTails.Proofs.AgingChainSmooth
open LongTails.Proofs.EllSmoothChain (Chain prj prj_apply coord_hasFDerivAt)

variable {n : ℕ}

noncomputable def ext (u : Chain n) : ℕ → ℝ := fun i => if h : i < n + 1 then u ⟨i, h⟩ else 0

lemma ext_of_lt (u : Chain n) {i : ℕ} (h : i < n + 1) : ext u i = u ⟨i, h⟩ := by
  unfold ext
  simp only [h, ↓reduceDIte]

lemma ext_of_ge (u : Chain n) {i : ℕ} (h : n + 1 ≤ i) : ext u i = 0 := by
  unfold ext
  have h' : ¬i < n + 1 := by omega
  simp only [h', ↓reduceDIte]

lemma ext_apply (u : Chain n) (i : Fin (n + 1)) : ext u i.val = u i := by
  rw [ext_of_lt u i.isLt]

lemma ext_line (u w : Chain n) (t : ℝ) : ext (u + t • w) = line (ext u) (ext w) t := by
  funext i
  unfold line
  by_cases h : i < n + 1
  · rw [ext_of_lt _ h, ext_of_lt _ h, ext_of_lt _ h]
    simp
  · rw [ext_of_ge _ (by omega), ext_of_ge _ (by omega), ext_of_ge _ (by omega)]
    simp

lemma ext_sq_sum (w : Chain n) : ∑ i ∈ Finset.range (n + 1), ext w i ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun i => ext w i ^ 2) (n + 1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ext_apply]

lemma ext_diff (i : ℕ) : Differentiable ℝ (fun u : Chain n => ext u i) := by
  by_cases h : i < n + 1
  · have e : (fun u : Chain n => ext u i) = fun u : Chain n => u ⟨i, h⟩ := by
      funext u; exact ext_of_lt u h
    rw [e]
    exact fun u => (coord_hasFDerivAt ⟨i, h⟩ u).differentiableAt
  · have e : (fun u : Chain n => ext u i) = fun _ => (0 : ℝ) := by
      funext u; exact ext_of_ge u (by omega)
    rw [e]
    exact differentiable_const _

noncomputable def softC (u : Chain n) : ℝ := soft (n + 1) (ext u)

lemma tau_diff (m : ℕ) : Differentiable ℝ (fun y : ℝ => tau y m) :=
  fun y => (tau_hasDerivAt y m).differentiableAt

lemma gate_diff : Differentiable ℝ gate := fun y => (gate_hasDerivAt y).differentiableAt

lemma cost_diff (k : ℕ) : Differentiable ℝ (fun u : Chain n => cost (ext u) k) := by
  unfold cost
  apply Differentiable.fun_sum
  intro i _
  exact (tau_diff (k - i)).comp (ext_diff i)

lemma Em_diff (k : ℕ) : Differentiable ℝ (fun u : Chain n => Em (ext u) k) := by
  unfold Em
  exact ((differentiable_const _).sub (cost_diff k)).exp

lemma gq_diff (k : ℕ) : Differentiable ℝ (fun u : Chain n => gq (ext u) k) := by
  unfold gq
  by_cases hk : k < 2
  · simp only [ifPos hk]
    exact differentiable_const _
  · simp only [ifNeg hk]
    exact gate_diff.comp (ext_diff (k - 2))

lemma Zs_diff : Differentiable ℝ (fun u : Chain n => Zs (n + 1) (ext u)) := by
  unfold Zs am
  apply Differentiable.fun_sum
  intro k _
  exact (gq_diff k).mul (Em_diff k)

lemma softC_diff : Differentiable ℝ (softC (n := n)) := by
  unfold softC soft
  exact ((Zs_diff.log (fun u => (Zs_pos (n + 1) (ext u)).ne')).const_mul 8).neg

lemma softC_line (u w : Chain n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => softC (u + s • w))
      (dsoft (n + 1) (line (ext u) (ext w) t) (ext w)) t := by
  have h := soft_line (n + 1) (ext u) (ext w) t
  have e : (fun s : ℝ => softC (u + s • w)) = fun s => soft (n + 1) (line (ext u) (ext w) s) := by
    funext s
    unfold softC
    rw [ext_line]
  rw [e]
  exact h

lemma dsoftC_line (u w : Chain n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => dsoft (n + 1) (line (ext u) (ext w) s) (ext w))
      (ddsoft (n + 1) (line (ext u) (ext w) t) (ext w)) t :=
  dsoft_line (n + 1) (ext u) (ext w) t

lemma inner_grad (u w : Chain n) :
    ⟪gradient softC u, w⟫ = dsoft (n + 1) (ext u) (ext w) := by
  have hg := (softC_diff u).hasGradientAt
  have hl : HasDerivAt (fun s : ℝ => u + s • w) w 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
    simpa using h
  have hu : (fun s : ℝ => u + s • w) 0 = u := by simp
  have hf : HasFDerivAt softC (InnerProductSpace.toDual ℝ (Chain n) (gradient softC u))
      ((fun s : ℝ => u + s • w) 0) := by
    rw [hu]; exact hg.hasFDerivAt
  have h3 : HasDerivAt (softC ∘ fun s : ℝ => u + s • w)
      ((InnerProductSpace.toDual ℝ (Chain n) (gradient softC u)) w) 0 :=
    hf.comp_hasDerivAt (0 : ℝ) hl
  rw [InnerProductSpace.toDual_apply_apply] at h3
  have h2 := softC_line u w 0
  rw [line_zero] at h2
  have h4 : HasDerivAt (fun s : ℝ => softC (u + s • w)) ⟪gradient softC u, w⟫ 0 := h3
  exact h4.unique h2

section bounds

variable (Γ : ℝ) (hΓ0 : 0 ≤ Γ) (hΓ : (16 / 5) ^ 2 * SS (n + 1) ≤ Γ ^ 2)

include hΓ0 hΓ in
lemma grad_norm_le (u : Chain n) : ‖gradient softC u‖ ≤ 8 * (140 + Γ) := by
  set g := gradient softC u with hg
  have h1 : ⟪g, g⟫ = dsoft (n + 1) (ext u) (ext g) := inner_grad u g
  have h2 := dsoft_abs (n + 1) (ext u) (ext g) ‖g‖ Γ (norm_nonneg g)
    (le_of_eq (ext_sq_sum g)) hΓ0 hΓ
  rw [real_inner_self_eq_norm_sq] at h1
  have h3 : ‖g‖ ^ 2 ≤ 8 * (140 + Γ) * ‖g‖ := by
    rw [h1]; exact (le_abs_self _).trans h2
  rcases eq_or_lt_of_le (norm_nonneg g) with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

include hΓ0 hΓ in
lemma quadratic (u w : Chain n) :
    |softC (u + w) - softC u - ⟪gradient softC u, w⟫| ≤
      8 * (4449 + 280 * Γ + Γ ^ 2 + (140 + Γ) ^ 2) * ‖w‖ ^ 2 := by
  have h := second_order (fun s : ℝ => softC (u + s • w))
    (fun s => dsoft (n + 1) (line (ext u) (ext w) s) (ext w))
    (fun s => ddsoft (n + 1) (line (ext u) (ext w) s) (ext w))
    (8 * (4449 + 280 * Γ + Γ ^ 2 + (140 + Γ) ^ 2) * ‖w‖ ^ 2)
    (fun t => softC_line u w t) (fun t => dsoftC_line u w t)
    (fun t => ddsoft_abs (n + 1) (line (ext u) (ext w) t) (ext w) ‖w‖ Γ (norm_nonneg w)
      (le_of_eq (ext_sq_sum w)) hΓ0 hΓ)
  simp only [one_smul, zero_smul, add_zero, line_zero] at h
  rw [inner_grad]
  exact h

include hΓ0 hΓ in
lemma grad_lipschitz (u u' : Chain n) :
    ‖gradient softC u - gradient softC u'‖ ≤
      48 * (4449 + 280 * Γ + Γ ^ 2 + (140 + Γ) ^ 2) * ‖u - u'‖ := by
  have h := lipschitz_of_quadratic softC (gradient softC)
    (8 * (4449 + 280 * Γ + Γ ^ 2 + (140 + Γ) ^ 2)) (fun x v => quadratic Γ hΓ0 hΓ x v) u u'
  linarith

end bounds

lemma softC_nonpos (u : Chain n) : softC u ≤ 0 := by
  unfold softC soft
  have := Real.log_nonneg (one_le_Zs (n + 1) (ext u))
  linarith

lemma Em_le (y : ℕ → ℝ) (k : ℕ) : Em y k ≤ Real.exp ((k : ℝ) / 8) := by
  unfold Em
  apply Real.exp_le_exp.mpr
  have := cost_nonneg y k
  linarith

lemma softC_ge (u : Chain n) : -(9 * ((n : ℝ) + 1)) ≤ softC u := by
  have hZ := Zs_pos (n + 1) (ext u)
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : Zs (n + 1) (ext u) ≤ ((n : ℝ) + 2) * Real.exp (((n : ℝ) + 1) / 8) := by
    unfold Zs
    calc ∑ k ∈ Finset.range (n + 1 + 1), am (ext u) k
        ≤ ∑ _k ∈ Finset.range (n + 1 + 1), Real.exp (((n : ℝ) + 1) / 8) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' := Finset.mem_range.mp hk
          have h2 : am (ext u) k ≤ Em (ext u) k := by
            unfold am
            have := gq_le_one (ext u) k
            have := (Em_pos (ext u) k).le
            nlinarith
          refine h2.trans ((Em_le _ k).trans (Real.exp_le_exp.mpr ?_))
          have : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_iff.mp hk'
          linarith
      _ = ((n : ℝ) + 2) * Real.exp (((n : ℝ) + 1) / 8) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have h3 : Real.log (Zs (n + 1) (ext u)) ≤ Real.log ((n : ℝ) + 2) + ((n : ℝ) + 1) / 8 := by
    have := Real.log_le_log hZ h1
    rwa [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have h4 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos hN
    linarith
  unfold softC soft
  linarith

end LongTails.Proofs.AgingChainFunction

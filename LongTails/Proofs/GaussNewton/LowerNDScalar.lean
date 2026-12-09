import LongTails.Proofs.GaussNewton.LowerElbow
import LongTails.Proofs.GaussNewton.LowerScaling

noncomputable section
namespace GaussNewton.Lower
open scoped Gradient
open Finset

def coordsUntil (n T t : ℕ) : Submodule ℝ (V n) where
  carrier := {x | ∀ i : Fin n, t ≤ i.val → i.val < T → x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi hj
    simp [PiLp.add_apply, hx i hi hj, hy i hi hj]
  smul_mem' := by
    intro c x hx i hi hj
    simp [PiLp.smul_apply, hx i hi hj]

lemma coordsUntil_mono (n T : ℕ) : Monotone (coordsUntil n T) :=
  fun _ _ h _ hx i hi hj ↦ hx i (h.trans hi) hj

lemma coord_hidden_until {n T t i : ℕ} {x : V n} (hx : x ∈ coordsUntil n T t) (hi : t ≤ i)
    (hj : i < T) : coord x (i+1) = 0 := by
  by_cases h : i < n
  · simp [coord, h, hx ⟨i,h⟩ hi hj]
  · simp [coord, h]

lemma elbow_extend_hidden {n k t : ℕ} {x : V n} (hx : x ∈ coordsUntil n (k+2) t) :
    ∇ (elbow k) x ∈ coordsUntil n (k+2) (t+1) := by
  intro j hj hj'
  have hu := coord_hidden_until hx (by omega : t ≤ k) (by omega : k < k+2)
  have hv := coord_hidden_until hx (by omega : t ≤ k+1) (by omega : k+1 < k+2)
  obtain ⟨i, hi⟩ : ∃ i, j.val = i+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have h₁ := coord_hidden_until hx (by omega : t ≤ i) (by omega : i < k+2)
  have h₂ := coord_hidden_until hx (by omega : t ≤ j.val) hj'
  rw [hi] at h₂
  simp [elbow_gradient, chain_gradient, hu, hv, hi, h₁, h₂]

lemma elbow_support {n : ℕ} (k : ℕ) (x : V n) : ∇ (elbow k) x ∈ coords n (k+2) := by
  intro j hj
  simp [elbow_gradient, chain_gradient, show ¬j.val < k+1 by omega, show ¬j.val+1 < k+1 by omega,
    show j.val ≠ k by omega, show j.val ≠ k+1 by omega]

def ray {n : ℕ} (T : ℕ) (t : ℝ) : V n := WithLp.toLp 2 (fun i ↦ if i.val<T then t else 0)

lemma coord_ray {n T j : ℕ} (hT : T ≤ n) (hj : j < T) (t : ℝ) :
    coord (ray (n := n) T t) (j+1) = t := by simp [coord, hj.trans_le hT, ray, hj]

lemma elbow_ray {n k : ℕ} (hT : k+2 ≤ n) {t : ℝ} (ht : 2 ≤ t) :
    elbow k (ray (n := n) (k+2) t) = -3*((k : ℝ)+1) - 2*t := by
  let x := ray (n := n) (k+2) t
  have hs (i : ℕ) (hi : i < k+2) : coord x (i+1) = t := coord_ray hT hi t
  have ho : oddBlock t = t-1/2 := by
    simp [oddBlock, smoothPlus_right (by linarith : 1 ≤ t), smoothPlus_left (by linarith : -t ≤ 0)]
  have hc : chain (k+1) x = -3*((k : ℝ)+1) := by
    unfold chain
    calc
      _ = ∑ _ ∈ range (k+1), (-3 : ℝ) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        have hu : 1 ≤ coord x i := by
          cases i with
          | zero => rfl
          | succ i => rw [hs i (by omega)]; linarith
        simp [chainTerm, hs i (by omega), gate_left (by linarith : -coord x i ≤ 0),
          gate_plateau hu, ramp_plateau ht]
      _ = _ := by simp; ring
  change chain (k+1) x + elbowTerm (coord x (k+1)) (coord x (k+2)) = _
  rw [hc, hs k (by omega), hs (k+1) (by omega), elbowTerm, ho,
    smoothPlus_right (by linarith)]
  ring

lemma elbow_diff {n : ℕ} (k : ℕ) : Differentiable ℝ (elbow (n := n) k) :=
  fun x ↦ ((chain_deriv (k+1) x).fun_add
    (elbowTerm_deriv (coord_deriv x (k+1)) (coord_deriv x (k+2)))).differentiableAt

def ndLength (L μ f₀ : ℝ) : ℕ := ⌊L*f₀/(51*μ)+5/6⌋₊

lemma nd_length {L μ f₀ : ℝ} (hL : 0 < L) (hm : 0 < μ) (hf : 60*μ/L ≤ f₀) :
    2 ≤ ndLength L μ f₀ ∧ 0 ≤ f₀ - (17*μ/L)*(3*(ndLength L μ f₀ : ℝ)-5/2) := by
  have hh := (div_le_iff₀ hL).mp hf
  have hr : 2 ≤ L*f₀/(51*μ)+5/6 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    linarith
  constructor
  · exact Nat.le_floor (by simpa using hr)
  · have h := Nat.floor_le (show 0 ≤ L*f₀/(51*μ)+5/6 by linarith)
    have hh' := (le_div_iff₀ (show 0 < 51*μ by positivity)).mp
      (show (ndLength L μ f₀ : ℝ)-5/6 ≤ L*f₀/(51*μ) by dsimp [ndLength]; linarith)
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hL]
    nlinarith

theorem scalar_nd_witness {L μ f₀ : ℝ} (hL : 0 < L) (hm : 0 < μ) (hf : 60*μ/L ≤ f₀)
    {n : ℕ} (hn : ndLength L μ f₀ ≤ n) :
    ∃ (R : V n → ℝ) (g : V n → V n),
      (∀ x, HasGradientAt R (g x) x) ∧ (∀ x y, ‖g x-g y‖ ≤ L*‖x-y‖) ∧
      (∀ x, μ ≤ ‖g x‖^2) ∧ R 0 = f₀ ∧
      (∃ z ∈ coords n (ndLength L μ f₀), R z = 0) ∧
      (∀ x, g x ∈ coords n (ndLength L μ f₀)) ∧
      (∀ t x, x ∈ coordsUntil n (ndLength L μ f₀) t →
        g x ∈ coordsUntil n (ndLength L μ f₀) (t+1)) ∧
      ∀ x ∈ coordsUntil n (ndLength L μ f₀) (ndLength L μ f₀-1), 17*μ/L ≤ R x := by
  obtain ⟨hT, hC⟩ := nd_length hL hm hf
  let k := ndLength L μ f₀-2
  have hTk : ndLength L μ f₀ = k+2 := by dsimp [k]; omega
  rw [hTk] at hn hC ⊢
  let a := 17*μ/L
  let b := L/(17*Real.sqrt μ)
  let C := f₀-a*(3*((k : ℝ)+2)-5/2)
  have hC' : 0 ≤ C := by simpa [C,a] using hC
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hs := Real.sq_sqrt hm.le
  have hab : a*b = Real.sqrt μ := by dsimp [a,b]; field_simp; nlinarith
  have h2 : a*b^2*17 = L := by dsimp [a,b]; field_simp; nlinarith [congrArg (L*·) hs]
  let R : V n → ℝ := scaled (elbow k) a b (a*(3*((k : ℝ)+2))+C)
  let g : V n → V n := fun x ↦ (a*b) • ∇ (elbow k) (b • x)
  have hd (x : V n) : HasGradientAt R (g x) x :=
    scaled_deriv x ((elbow_diff k) _).hasGradientAt
  have hi : R 0 = f₀ := by simp [R, scaled, elbow_zero, C]; ring
  refine ⟨R,g,hd,?_,?_,hi,?_,?_,?_,?_⟩
  · intro x y
    rw [← (hd x).gradient, ← (hd y).gradient, ← h2]
    exact scaled_lipschitz ha hb (elbow_diff k) (elbow_lipschitz k) x y
  · intro x
    have he := elbow_grad_lower hn (b • x)
    simp only [g, norm_smul, Real.norm_eq_abs, hab, abs_of_nonneg (Real.sqrt_nonneg μ), mul_pow, hs]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ ‖∇ (elbow k) (b • x)‖^2 by nlinarith) hm.le]
  · let t := 2+C/a
    let z := b⁻¹ • ray (n := n) (k+2) t
    have ht : 2 ≤ t := by dsimp [t]; linarith [div_nonneg hC' ha.le]
    have hzr : R z ≤ 0 := by
      simp only [R, scaled, z, smul_smul, mul_inv_cancel₀ hb.ne', one_smul, elbow_ray hn ht]
      have hc : a*t = 2*a+C := by dsimp [t]; field_simp
      nlinarith
    have hzp : z ∈ coords n (k+2) := by
      apply Submodule.smul_mem
      intro i hi'
      simp [ray, not_lt.mpr hi']
    let p : ℝ → ℝ := fun s ↦ R (s • z)
    have hc : Continuous p :=
      (show Continuous R from (show Differentiable ℝ R from
        fun x ↦ (hd x).differentiableAt).continuous).comp
        (continuous_id.smul continuous_const)
    have h₁ : p 1 ≤ 0 := by simpa [p] using hzr
    have h₀ : 0 ≤ p 0 := by simpa [p, hi] using (show 0 ≤ f₀ from (by positivity : (0:ℝ) ≤ 60*μ/L).trans hf)
    obtain ⟨s, hs'⟩ := intermediate_value_univ (1:ℝ) 0 hc ⟨h₁,h₀⟩
    exact ⟨s • z, (coords n (k+2)).smul_mem s hzp, hs'⟩
  · intro x
    exact (coords n (k+2)).smul_mem _ (elbow_support k _)
  · intro t x hx
    exact (coordsUntil n (k+2) (t+1)).smul_mem _ (elbow_extend_hidden
      ((coordsUntil n (k+2) t).smul_mem b hx))
  · intro x hx
    have hv := coord_hidden_until ((coordsUntil n (k+2) (k+2-1)).smul_mem b hx)
      (i := k+1) (by omega) (by omega)
    have he := elbow_floor hv
    change a ≤ a*elbow k (b • x)+(a*(3*((k : ℝ)+2))+C)
    nlinarith [mul_le_mul_of_nonneg_left he ha.le]

end GaussNewton.Lower

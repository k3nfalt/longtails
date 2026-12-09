import LongTails.Proofs.GaussNewton.LowerScalar
import LongTails.Proofs.GaussNewton.LowerScaling

noncomputable section
namespace GaussNewton.Lower
open InnerProductSpace Set
open scoped Gradient RealInnerProductSpace

def statLength (L Δ ε : ℝ) : ℕ := ⌊L*Δ/(816*ε^2)+1/2⌋₊

def nModel {n m : ℕ} (r : V m) (J : V n →L[ℝ] V m) (L : ℝ) (h : V n) :=
  ‖r+J h‖ + L/2*‖h‖^2

def tModel {n m : ℕ} (r : V m) (J : V n →L[ℝ] V m) (L : ℝ) (h : V n) :=
  ‖r‖/2 + ‖r+J h‖^2/(2*‖r‖) + L/2*‖h‖^2

def historySpan {n m : ℕ} (J : V n → V n →L[ℝ] V m) (query : ℕ → V n) :=
  seen (fun k u ↦ (J (query k)).adjoint u)

theorem stationarity_lower_bound {L ε Δ ρ : ℝ} (hL : 0 < L) (he : 0 < ε)
    (hΔ : 408*ε^2/L ≤ Δ) (hρ : 0 ≤ ρ) {n m : ℕ} (hm : 0 < m)
    (hn : statLength L Δ ε ≤ n) :
    ∃ (F : V n → V m) (J : V n → V n →L[ℝ] V m),
      (∀ x, HasFDerivAt F (J x) x) ∧ (∀ x y, ‖J x-J y‖ ≤ L*‖x-y‖) ∧
      IsLeast (range fun x ↦ ‖F x‖) ρ ∧ ‖F 0‖-ρ ≤ Δ ∧
      ∀ (q : ℕ → V n), (∀ k, q k ∈ historySpan J q k) →
        ∀ x ∈ historySpan J q (statLength L Δ ε-1),
          4*ε ≤ ‖∇ (fun y ↦ ‖F y‖) x‖ ∧
          ∀ hN hT, IsMinOn (nModel (F x) (J x) L) univ hN →
            IsMinOn (tModel (F x) (J x) L) univ hT → 2*ε ≤ L*‖hN‖ ∧ 4/3*ε ≤ L*‖hT‖ := by
  let T := statLength L Δ ε
  let a := 272*ε^2/L
  let b := L/(68*ε)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a*b = 4*ε := by dsimp [a,b]; field_simp; ring
  have hab2 : a*b^2*17 = L := by dsimp [a,b]; field_simp; ring
  have hΔ' := (div_le_iff₀ hL).mp hΔ
  have hinter : 1 ≤ L*Δ/(816*ε^2)+1/2 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    linarith
  have hT : 0 < T := (Nat.one_le_floor_iff _).mpr hinter
  have hflo : (T : ℝ) ≤ L*Δ/(816*ε^2)+1/2 := Nat.floor_le (by linarith)
  have hgap : a*(-3/2+3*(T : ℝ)) ≤ Δ := by
    have hh : (T : ℝ)-1/2 ≤ L*Δ/(816*ε^2) := by linarith
    have hh' := (le_div_iff₀ (by positivity)).mp hh
    dsimp [a]
    rw [div_mul_eq_mul_div, div_le_iff₀ hL]
    nlinarith
  let R : V n → ℝ := scaled (chain T) a b (a*(3*(T : ℝ))+ρ)
  let g : V n → V n := fun x ↦ (a*b) • ∇ (chain T) (b • x)
  have hg (x : V n) : HasGradientAt R (g x) x :=
    scaled_deriv x (chain_deriv T _).differentiableAt.hasGradientAt
  have hgl (x y : V n) : ‖g x-g y‖ ≤ L*‖x-y‖ := by
    rw [← (hg x).gradient, ← (hg y).gradient, ← hab2]
    exact scaled_lipschitz ha hb (fun w ↦ (chain_deriv T w).differentiableAt) (chain_lipschitz T) x y
  have hlo (x : V n) : ρ ≤ R x := by
    dsimp [R, scaled]
    nlinarith [mul_le_mul_of_nonneg_left (chain_bounds T (b • x)).1 ha.le]
  have hmin : R (b⁻¹ • twos n) = ρ := by
    simp [R, scaled, smul_smul, hb.ne', chain_twos hn, T]
  have hinit : R 0-ρ ≤ Δ := by
    simp only [R, scaled, smul_zero, chain_zero hT]
    linarith
  let i : Fin m := ⟨0,hm⟩
  let F := vectorize i R
  let J := fun x ↦ rankOne ℝ (basisVec i) (g x)
  have fn (x : V n) : ‖F x‖ = R x := (vectorize_norm i R x).trans (abs_of_nonneg (hρ.trans (hlo x)))
  refine ⟨F,J,fun x ↦ vectorize_deriv i (hg x), vectorize_lipschitz i hgl,
    ⟨⟨_, (fn _).trans hmin⟩, ?_⟩, by simpa only [fn] using hinit, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (hlo x).trans_eq (fn x).symm
  intro q hq x hx
  have hs := one_coordinate (coords n) (coords_mono n) q (fun k u ↦ (J (q k)).adjoint u)
    hq (fun k h u ↦ by
      rw [show (J (q k)).adjoint u = u i • g (q k) from vectorize_rows i _ _]
      apply Submodule.smul_mem
      apply Submodule.smul_mem
      exact chain_hidden T ((coords n k).smul_mem b h))
  have hx' : x ∈ coords n (T-1) := hs _ hx
  have hh : ∃ j < T, |coord (b • x) (j+1)| ≤ 1 :=
    ⟨T-1, by omega, by simp [coord_hidden ((coords n (T-1)).smul_mem b hx') le_rfl]⟩
  have hgrad : 4*ε ≤ ‖g x‖ := by
    dsimp [g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos ha hb), hab]
    nlinarith [mul_le_mul_of_nonneg_left (chain_grad_lower hn hh) he.le]
  have heq : (fun y ↦ ‖F y‖) = R := funext fn
  refine ⟨by rw [heq, (hg x).gradient]; exact hgrad, ?_⟩
  intro hN hT hn' ht'
  have hnrm (w : V n) : ‖F x+J x w‖ = |R x+⟪g x,w⟫_ℝ| := by
    change ‖R x • basisVec i + (rankOne ℝ (basisVec i) (g x)) w‖ = _
    rw [rankOne_apply, ← add_smul, norm_smul]
    simp [basisVec]
  have hbnd := nonnegative_gradient_bound R g hL hg hgl (fun w ↦ hρ.trans (hlo w)) x
  have hpos : 0 < R x := by
    by_contra! h
    nlinarith [sq_pos_of_pos (show 0 < ‖g x‖ by linarith), mul_nonpos_of_nonneg_of_nonpos hL.le h]
  apply model_step_lower he hL hpos hbnd hgrad
  · have hnEq : nModel (F x) (J x) L = scalarNormModel (R x) L (g x) :=
      funext fun w ↦ by simp only [nModel, hnrm, scalarNormModel]
    exact hnEq ▸ hn'
  · have htEq : tModel (F x) (J x) L = scalarThreeModel (R x) L (g x) :=
      funext fun w ↦ by simp only [tModel, hnrm, fn, sq_abs, scalarThreeModel]
    exact htEq ▸ ht'

end GaussNewton.Lower

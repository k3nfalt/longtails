import LongTails.Algorithms.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticSparseDepth
import LongTails.Proofs.SeparableLogisticFeasibleTimes
import LongTails.Proofs.SeparableLogisticNormalization

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticFeasibleTimes
open LongTails.Proofs.SeparableLogisticCoverage
open LongTails.Proofs.SeparableLogisticSparseDepth
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSparseHorizon

lemma reaches {p : Params} (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) :
    let C := 4*(p.R/p.γ)^2
    let m := min (1/2) ((p.n : ℝ)*p.ε/2)
    let T := sparseCount C p.n p.ε
    let B := sparseScale C m p.n T
    ∃ j < T,loss D.val ((step D.val (B*(p.n : ℝ)/p.R^2))^[j] 0) ≤ p.ε := by
  dsimp only
  obtain ⟨hR,x,u,hu,hx,hs,hr⟩ := rows_scaled D hγ
  let n := (p.n : ℝ)
  let g := p.γ/(2*p.R)
  let C := 4*(p.R/p.γ)^2
  let m := min (1/2) (n*p.ε/2)
  let T := sparseCount C n p.ε
  let B := sparseScale C m n T
  let θ := m/(8*(1+C)*n*T)
  let δ := 1/(64*C)
  let U := 2*n*C
  let K := ⌊Real.log (4*C*max n (1/p.ε))/Real.log (1+δ)⌋₊+1
  let H := ⌊2*C⌋₊+1
  let F := (K+1)^H
  have hn : 0 < n := by dsimp [n]; exact_mod_cast p.n.pos
  have hg : 0 < g := div_pos hγ (by positivity)
  have hg' : g ≤ 1 := by
    have hh := real_inner_le_norm u (x (0 : Fin p.n))
    rw [hu,one_mul] at hh
    exact (hs 0).trans (hh.trans (hx 0))
  have hCp : 0 < C := by dsimp [C]; positivity
  have hCeq : C=1/g^2 := by dsimp only [C,g]; field_simp; ring
  have hC : 1 ≤ C := by rw [hCeq,le_div_iff₀ (sq_pos_of_pos hg)]; nlinarith [pow_le_pow_left₀ hg.le hg' 2]
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  have hT : T=⌈4*n*C⌉₊+F+1 := rfl
  have hTp : 0 < (T : ℝ) := by exact_mod_cast (by omega : 0<T)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hB₁ : 2/m ≤ B := le_max_left _ _
  have hB₂ : 64*C/(m*θ) ≤ B := le_max_right _ _
  have hB : 0 < B := (div_pos (by norm_num) hm).trans_le hB₁
  have hBm := (div_le_iff₀ hm).mp hB₁
  have hτ : 1/(B*θ) ≤ δ*m := by
    rw [div_le_iff₀ (by positivity)]
    dsimp only [δ]; field_simp
    nlinarith only [(div_le_iff₀ (mul_pos hm hθ)).mp hB₂]
  have hghost : (1+C)*((Fintype.card (Fin p.n) : ℝ)*T*θ) ≤ m/8 := by
    rw [Fintype.card_fin]
    change (1+C)*(n*T*θ) ≤ m/8
    dsimp only [θ]; field_simp; norm_num
  have hratio : U/m=4*C*max n (1/p.ε) := by
    by_cases h : 1 ≤ n*p.ε
    · have hmax : 1/p.ε ≤ n := (div_le_iff₀ hε).mpr h
      rw [max_eq_left hmax]
      dsimp only [U,m]
      rw [min_eq_left (by linarith : (1/2:ℝ) ≤ n*p.ε/2)]; ring
    · have hmax : n ≤ 1/p.ε := (le_div_iff₀ hε).mpr (le_of_not_ge h)
      rw [max_eq_right hmax]
      dsimp only [U,m]
      rw [min_eq_right (by linarith : n*p.ε/2 ≤ 1/2)]; field_simp; norm_num
  have hgrowth : U < (1+δ)^K*m := by
    have hh := Nat.lt_floor_add_one (Real.log (4*C*max n (1/p.ε))/Real.log (1+δ))
    have hh' : Real.log (4*C*max n (1/p.ε))/Real.log (1+δ) < (K : ℝ) := by simpa [K] using hh
    rw [← hratio,div_lt_iff₀ (Real.log_pos (by linarith))] at hh'
    rw [← div_lt_iff₀ hm,← Real.log_lt_log_iff (by dsimp [U]; positivity) (by positivity),Real.log_pow]
    exact hh'
  change ∃ j < T, _ ≤ _
  by_contra! bad
  have hf (t : ℕ) (ht : t<T) : m ≤ ∑ i,weight x B t i := by
    have hh := bad t ht
    change p.ε < loss D.val ((step D.val (B*(p.n : ℝ)/p.R^2))^[t] 0) at hh
    rw [path_scaled D.val x hR.ne' hr] at hh
    unfold loss at hh
    simp_rw [score_scaled D.val x hR.ne' hr] at hh
    rw [lt_div_iff₀ hn] at hh
    simpa [m,n] using mass_of_failure x B p.ε t (by simpa [mul_comm] using hh)
  have htotal : total x B T ≤ U := by
    have hb := total_bound x u B hg hu hs hx hm hBm T hf
    rw [Fintype.card_fin] at hb
    apply hb.trans_eq
    dsimp only [U]; rw [hCeq]; ring
  have hneg : 2*total x B T+(F : ℝ) < T := by
    have ht := htotal
    rw [hT] at ht ⊢; push_cast
    dsimp only [U] at ht
    linarith [Nat.le_ceil (4*n*C)]
  obtain ⟨σ,hσ,hend,hfeas⟩ := selected x hB.le T F hneg
  let w := g⁻¹ • u
  have hw : ‖w‖^2=C := by simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos hg,hu,hCeq]
  have hH : C < (H : ℝ)/2 := by
    have hh := Nat.lt_floor_add_one (2*C)
    have hh' : 2*C < (H : ℝ) := by simpa [H] using hh
    linarith
  exact depth x T K F hx hC hθ hB hm hδ.le (by dsimp only [δ]; field_simp; norm_num) hτ hghost hf
    (htotal.trans_lt hgrowth) σ hσ hend hfeas H 0 Finset.univ w (hw ▸ hH) hw.le
    (fun i _ => by rw [show ⟪w,x i⟫=⟪u,x i⟫/g by rw [show w=g⁻¹ • u from rfl,real_inner_smul_left,div_eq_inv_mul],
      le_div_iff₀ hg,one_mul]; exact hs i)
    (by simp [F]) (fun _ _ _ => Finset.subset_univ _)

end LongTails.Proofs.SeparableLogisticSparseHorizon

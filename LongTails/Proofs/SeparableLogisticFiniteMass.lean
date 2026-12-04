import LongTails.Algorithms.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticNormalization
import LongTails.Proofs.SeparableLogisticMassWindows

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticNormalization
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticFiniteMass

lemma reaches {p : Params} (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (hcard : 2 ≤ (p.n:ℕ)) :
    let m := min (1/2) ((p.n : ℝ)*p.ε/2)
    let g := p.γ/(2*p.R)
    let U := 2*(p.n:ℝ)/g^2
    let K := ⌊Real.log (U/m)/Real.log (1+g^2/2)⌋₊+1
    let J := ⌊Real.log (U/(max ((p.n:ℝ)/2) (U*m)))/Real.log (1+g^2/2)⌋₊+1
    let T := ⌈2*U⌉₊+(⌈U⌉₊+1+J*(2*(K+1)^((p.n:ℕ)-2)))+1
    let B := scale g m p.n T
    ∃ j < T, loss D.val ((step D.val (B*(p.n : ℝ)/p.R^2))^[j] 0) ≤ p.ε := by
  obtain ⟨hR,x,u,hu,hx,hs,hr⟩ := rows_scaled D hγ
  let m := min (1/2) ((p.n : ℝ)*p.ε/2)
  let g := p.γ/(2*p.R)
  let U := 2*(p.n : ℝ)/g^2
  let M := max ((p.n:ℝ)/2) (U*m)
  let K := ⌊Real.log (U/m)/Real.log (1+g^2/2)⌋₊+1
  let J := ⌊Real.log (U/M)/Real.log (1+g^2/2)⌋₊+1
  let T := ⌈2*U⌉₊+(⌈U⌉₊+1+J*(2*(K+1)^((p.n:ℕ)-2)))+1
  let θ := min (g^2*m/(8*(p.n : ℝ))) (g^2*m^2/(4*U*(p.n : ℝ)*T))
  let B := scale g m p.n T
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have hn' : (1:ℝ) ≤ p.n := by exact_mod_cast p.n.pos
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  have hm' : m ≤ 1/2 := min_le_left _ _
  have hg : 0 < g := by dsimp [g]; positivity
  have hg' : g ≤ 1 := by
    have hh := real_inner_le_norm u (x (0 : Fin p.n))
    rw [hu,one_mul] at hh
    exact (hs 0).trans (hh.trans (hx 0))
  have hU : 0 < U := by dsimp [U]; positivity
  have hM : 0 < M := lt_of_lt_of_le (by positivity : 0 < (p.n:ℝ)/2) (le_max_left _ _)
  have hTp : 0 < (T : ℝ) := by exact_mod_cast (by dsimp only [T]; omega : 0 < T)
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hB₁ : 2/m ≤ B := le_max_left _ _
  have hB₂ : 4/(θ*g^2*m) ≤ B := le_max_right _ _
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < 2/m) hB₁
  have hBm := (div_le_iff₀ hm).mp hB₁
  have hBt := (div_le_iff₀ (by positivity)).mp hB₂
  have hsize := (le_div_iff₀ (show 0 < 8*(p.n : ℝ) by positivity)).mp (show θ ≤ _ from min_le_left _ _)
  have hghost := (le_div_iff₀ (show 0 < 4*U*(p.n : ℝ)*T by positivity)).mp
    (show θ ≤ g^2*m^2/(4*U*(p.n : ℝ)*T) from min_le_right _ _)
  have htau : 1/(B*θ) ≤ g^2*m/4 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hBt]
  have hbase : 1 < 1+g^2/2 := by nlinarith [sq_pos_of_pos hg]
  have choose (z : ℝ) (hz : 0 < z) :
      U < (1+g^2/2)^(⌊Real.log (U/z)/Real.log (1+g^2/2)⌋₊+1)*z := by
    let k := ⌊Real.log (U/z)/Real.log (1+g^2/2)⌋₊+1
    have hk : Real.log (U/z)/Real.log (1+g^2/2) < (k:ℝ) := by
      simpa only [k,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (Real.log (U/z)/Real.log (1+g^2/2))
    rw [div_lt_iff₀ (Real.log_pos hbase)] at hk
    rw [← div_lt_iff₀ hz, ← Real.log_lt_log_iff (div_pos hU hz) (pow_pos (by linarith) _),Real.log_pow]
    exact hk
  change ∃ j < T, _ ≤ _
  by_contra! h
  have hf (t : ℕ) (ht : t < T) : m ≤ ∑ i, weight x B t i := by
    have hh := h t ht
    rw [path_scaled D.val x hR.ne' hr B t] at hh
    unfold loss at hh
    simp_rw [score_scaled D.val x hR.ne' hr B] at hh
    rw [lt_div_iff₀ hn] at hh
    simpa [m] using mass_of_failure x B p.ε t (by simpa [mul_comm] using hh)
  have hbound : total x B T ≤ U := by
    simpa [U] using total_bound x u B hg hu hs hx hm hBm T hf
  apply SeparableLogisticMassWindows.horizon x u hx hu hs hg hg' hB hθ hm K J T
    (by simpa using hcard) _ htau _ (choose m hm) hbound _ hf _
  · rw [Fintype.card_fin]; nlinarith only [hsize]
  · rw [Fintype.card_fin]
    have hh := mul_le_mul_of_nonneg_right hbound (show 0 ≤ (p.n : ℝ)*T*θ by positivity)
    nlinarith only [hh,hghost]
  · simpa only [Fintype.card_fin] using choose M hM
  · simp only [T,Fintype.card_fin]

end LongTails.Proofs.SeparableLogisticFiniteMass

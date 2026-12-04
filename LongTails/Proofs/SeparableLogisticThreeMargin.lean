import LongTails.Proofs.SeparableLogisticWeakPairs

namespace LongTails.Proofs.SeparableLogisticThreeMargin

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Proofs.SeparableLogisticWeakPairs
open scoped RealInnerProductSpace

lemma reaches {p : Params} (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε)
    (hgeom : 3-1/(512*(p.n:ℝ)) ≤ 9*(p.γ/p.R)^2) :
    let N := (p.n:ℝ)
    let m := min (1/2) (N*p.ε/2)
    let κ := 1/(512*N)
    let θ := κ*m/(8*N)
    let B := max (2/m) (max (128/θ) (4/(θ*κ*m)))
    ∃ j<4096*(p.n:ℕ)+3,loss D.val ((step D.val (B*N/p.R^2))^[j] 0) ≤ p.ε := by
  obtain ⟨hR,x,u,hu,hx,hs,hr⟩ := rows_scaled D hγ
  have heq : x=row D.val := by
    funext i; rw [row,hr,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  subst x
  let N := (p.n:ℝ)
  let U := 32*N
  let κ := 1/(512*N)
  let m := min (1/2) (N*p.ε/2)
  let θ := κ*m/(8*N)
  let B := max (2/m) (max (128/θ) (4/(θ*κ*m)))
  let T := 4096*(p.n:ℕ)+3
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast p.n.pos
  have hn : 0 < N := by linarith
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hB₁ : 2/m ≤ B := le_max_left _ _
  have hB₂ : 128/θ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₃ : 4/(θ*κ*m) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < 2/m) hB₁
  have hBm := (div_le_iff₀ hm).mp hB₁
  have hBθ := (div_le_iff₀ hθ).mp hB₂
  have hBθκ := (div_le_iff₀ (by positivity)).mp hB₃
  have hκU : 1/(16*U)=κ := by dsimp only [κ,U]; ring
  have hg' : 1/4 ≤ (p.γ/p.R)^2 := by
    have hsmall : 1/(512*(p.n:ℝ)) ≤ 1/2 := by
      change 1/(512*N) ≤ 1/2
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  change ∃ j<T,_ ≤ _
  by_contra! h
  have hf (t) (ht : t<T) : m ≤ ∑ i,weight (row D.val) B t i := by
    have hh := h t ht
    rw [path_scaled D.val _ hR.ne' hr B t] at hh
    unfold loss at hh
    simp_rw [score_scaled D.val _ hR.ne' hr B] at hh
    rw [lt_div_iff₀ hn] at hh
    simpa [m,N,Fintype.card_fin] using mass_of_failure (row D.val) B p.ε t (by simpa [mul_comm] using hh)
  have hbound := total_bound (row D.val) u B (show 0 < p.γ/(2*p.R) by positivity)
    hu hs hx hm hBm T hf
  apply weak_horizon D hR hγ hB hθ hm (show 1 ≤ U by dsimp [U]; linarith) (hκU ▸ hgeom) T _ _ _ _ hf
  · have he : 128*U=((4096*(p.n:ℕ):ℕ):ℝ) := by dsimp [U,N]; push_cast; ring
    rw [he,Nat.ceil_natCast]
  · rw [hκU]; change N*θ ≤ κ*m/8
    dsimp [θ]; field_simp; linarith
  · rw [hκU]; apply le_min <;> rw [div_le_iff₀ (by positivity)] <;> nlinarith only [hBθ,hBθκ]
  · apply hbound.trans
    rw [Fintype.card_fin,div_le_iff₀ (by positivity)]
    have he : (p.γ/(2*p.R))^2 = (p.γ/p.R)^2/4 := by ring
    rw [he]
    change 2*N ≤ 32*N*((p.γ/p.R)^2/4)
    nlinarith only [mul_le_mul_of_nonneg_left hg' hn.le]

end LongTails.Proofs.SeparableLogisticThreeMargin

import LongTails.Proofs.SeparableLogisticChainCount

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Proofs.SeparableLogisticBinomialCount
open LongTails.Proofs.SeparableLogisticChainRoot
open LongTails.Proofs.SeparableLogisticChainCount
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticFeasibleTimes
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticChainWindow

lemma slow {S : ℕ → ℝ} {δ m : ℝ} (J : ℕ) (hδ : 0≤δ) (h₀ : m≤S 0)
    (hJ : S J < (1+δ)^J*m) : ∃ j<J, S (j+1)-S j ≤ δ*S j := by
  by_contra! h
  have grow (j : ℕ) (hj : j≤J) : (1+δ)^j*m ≤ S j := by
    induction j with
    | zero => simpa using h₀
    | succ j ih =>
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0≤1+δ),h j (by omega)]
  exact (not_lt_of_ge (grow J le_rfl)) hJ

lemma bound {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ)
    {B θ m e U κ : ℝ} (T K J d : ℕ) (hB : 0<B) (hθ : 0<θ) (hm : 0<m)
    (he : 0≤e) (hk : 0<κ) (hk' : κ≤1) (hnm : m≤(p.n:ℝ)/2)
    (hT : 2*U+(1+J*(2*volume K d):ℕ)<T)
    (htau : 1/(B*θ)≤e*m) (hτ : 1/(B*θ)≤κ*m/4)
    (hsize : (p.n:ℝ)*θ≤κ*m/8) (hθ' : (p.n:ℝ)*θ≤e*m) (hwork : 2*(p.n:ℝ)*T/B≤e*m^2)
    (hJ : U<2^J*((p.n:ℝ)/2)) (hK : U<2^K*m)
    (hterm : let z := (d:ℝ)+1
      z+2-1/(4*U)+(z+6)*e+2*κ≤(z+2)^2*(p.γ/p.R)^2)
    (hmass : ∀ t<T,m≤∑ i,weight (row D.val) B t i) (hU : total (row D.val) B T≤U) : False := by
  let x := row D.val
  let L := 2*volume K d
  let F := 1+J*L
  have hF : 2*total x B T+(F:ℝ)<T := by
    change 2*U+(F:ℝ)<T at hT
    linarith
  obtain ⟨σ,hσ,hend,hfeas⟩ := selected x hB.le T F hF
  let s := fun j : ℕ => 1+j*L
  let S := fun j => total x B (σ (s j))
  have hL : 0<L := by dsimp only [L]; have h := positive K d; omega
  have hs₁ (j : ℕ) : 1≤σ (s j) := (show 1≤s j by dsimp [s]; omega).trans (hσ.id_le _)
  have h₀ : (p.n:ℝ)/2≤S 0 := by simpa [S] using first_mass x B (hs₁ 0)
  have hsJ : S J≤U := (total_mono x B hend).trans hU
  obtain ⟨j,hj,hslow⟩ := slow (δ:=1) J (by norm_num) h₀ (by norm_num; exact hsJ.trans_lt hJ)
  have hnext : s j+L=s (j+1) := by dsimp only [s]; ring
  have hlast : s (j+1)≤F := Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  have hst : σ (s j)<σ (s (j+1)) := hσ (by rw [← hnext]; omega)
  have hlate := (hσ.monotone hlast).trans hend
  have hmass' := hmass (σ (s j)) (by omega)
  have hsmall : (Fintype.card (Fin p.n):ℝ)*θ < ∑ i,weight x B (σ (s j)) i := by
    rw [Fintype.card_fin]
    apply lt_of_lt_of_le _ hmass'
    nlinarith only [hsize,mul_le_mul_of_nonneg_right hk' hm.le,hm]
  have hbase := first_mass x B (hs₁ j)
  have hM : m≤S j := hnm.trans (by simpa [S] using hbase)
  let P := root x (hs₁ j) hB hθ he (row_norm D hR) hM (by
    change 1/(B*θ)≤S j/2
    nlinarith only [hτ,hM,mul_le_mul_of_nonneg_right hk' hm.le,hm]) ((total_mono x B (hst.le.trans hlate)).trans hU) hsmall
  have hb := depth D hR hγ x rfl T F (row_norm D hR) hθ hB hm he hk hk' hsize hτ hθ' htau hwork hmass σ
    hσ hend hfeas K d 1 (s j) L P (by simpa only [Nat.cast_add,Nat.cast_one,add_comm (1:ℝ) (d:ℝ)] using hterm)
    (hnext.le.trans hlast) (by change total x B (σ (s j+L))-S j≤S j; rw [hnext]; simpa [S] using hslow) (by
      change total x B (σ (s j+L))-S j<2^K*m
      rw [hnext]
      linarith only [(total_mono x B hlate).trans hU,hK,hM,hm])
  change 2*volume K d+1≤2*volume K d at hb
  omega

end LongTails.Proofs.SeparableLogisticChainWindow

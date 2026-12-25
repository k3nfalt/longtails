import LongTails.Proofs.SeparableLogisticModerateHorizon
import LongTails.Proofs.SeparableLogisticRareExecution

open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticRareGeometry
open LongTails.Proofs.SeparableLogisticRareDynamics
open LongTails.Proofs.SeparableLogisticRareExecution

namespace LongTails.Proofs.SeparableLogisticCoarseInstance

lemma oscillating_loss {g c m α h : ℝ} (hm : 1/3 ≤ m) (hm' : m ≤ 1/2)
    (ha : 0 ≤ α) (hs : 2*m+α = 1) (hc : 1/16 ≤ c) (hk : 8192 ≤ h*c)
    (t : ℕ) (ht : (t:ℝ)*g^2 ≤ 1/1048576) :
    Real.log 2 ≤ risk g c m α h (path g c m α h t) := by
  have hm0 : 0 ≤ m := by linarith
  have hc0 : 0 < c := by linarith
  let s := path g c m α h
  have hb (j : ℕ) (hj : j ≤ t) : |axial g c (s j)| ≤ 1/32 := by
    have hx : |(s j).x| ≤ 2*j := (path_bounds hm0 hm' ha (by linarith) j).1
    rw [axial,abs_div,abs_of_pos hc0,abs_mul,abs_of_nonneg (show 0 ≤ 2*g^2 by positivity),
      div_le_iff₀ hc0]
    have hxt := hx.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by norm_num))
    nlinarith only [hc,ht,mul_le_mul_of_nonneg_left hxt (sq_nonneg g)]
  cases t with
  | zero =>
    norm_num [risk,softplus,firstScore,secondScore,rareScore,path,axial]
    linear_combination -(Real.log 2)*hs
  | succ t =>
    have amp : 3/16 ≤ |(s (t+1)).y| := by
      apply SeparableLogisticOscillation.trace_at hk
        (fun j => axial g c (s (j+1))) (fun j => (s (j+1)).y) t
      · norm_num [s,path,advance,axial]
      · exact fun j hj => hb _ (by omega)
      · intro j _
        unfold s; rw [path_succ _ _ _ _ _ (j+1)]; rfl
    let v := s (t+1)
    have bound : axial g c v ≤ 1/32 := (abs_le.mp (hb _ le_rfl)).2
    have drop : firstScore g c h v ≤ -1024 ∨ secondScore g c h v ≤ -1024 := by
      change 3/16 ≤ |v.y| at amp
      rcases le_abs.mp amp with hp | hn
      · right; unfold secondScore
        nlinarith only [hk,mul_le_mul_of_nonneg_left (show axial g c v-v.y ≤ -(1/8) by linarith)
          (show 0 ≤ h*c by linarith)]
      · left; unfold firstScore
        nlinarith only [hk,mul_le_mul_of_nonneg_left (show axial g c v+2*v.y ≤ -(1/8) by linarith)
          (show 0 ≤ h*c by linarith)]
    have one (x : ℝ) (hx : x ≤ -1024) : Real.log 2 ≤ m*softplus x := by
      have h := mul_le_mul_of_nonneg_left (show 1024 ≤ softplus x by linarith [neg_le_softplus x]) hm0
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    change Real.log 2 ≤ risk g c m α h v
    unfold risk
    apply le_add_of_le_of_nonneg _ (mul_nonneg ha (softplus_nonneg _))
    rcases drop with bad | bad
    · exact le_add_of_le_of_nonneg (one _ bad) (mul_nonneg hm0 (softplus_nonneg _))
    · exact le_add_of_nonneg_of_le (mul_nonneg hm0 (softplus_nonneg _)) (one _ bad)

lemma exists_coarse (p : Params) (hn : 5 ≤ (p.n : ℕ)) (hγ : 0 < p.γ) (hR : 0 < p.R)
    (hg : p.γ/p.R ≤ 1/8) (he : p.ε < Real.log 2) (hε : 0 < p.ε)
    (η : ℝ) (hη : 0 < η) (t : ℕ)
    (ht : (t : ℝ) ≤ (Real.log 2-p.ε)*(p.R/p.γ)^2/1048576) :
    ∃ D : Instance p, p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  let g := p.γ/p.R
  let h := η*p.R^2
  have g0 : 0 < g := div_pos hγ hR
  have h0 : 0 < h := by unfold h; positivity
  have np : 0 < (p.n:ℝ) := by positivity
  have cost : (t:ℝ)*g^2 ≤ (Real.log 2-p.ε)/1048576 := by
    refine (mul_le_mul_of_nonneg_right ht (sq_nonneg g)).trans_eq ?_
    unfold g; field_simp
  by_cases short : h ≤ 131072
  · let B := h/(p.n:ℝ)
    have hB : 0 < B := div_pos h0 np
    have bn : B*(p.n:ℝ) = h := div_mul_cancel₀ _ np.ne'
    have point : 5*(t:ℝ)*(B*(p.n:ℝ))*g^2 < Real.log 2-p.ε := by
      rw [bn]
      nlinarith only [he,cost,mul_le_mul_of_nonneg_right short (by positivity : 0 ≤ (t:ℝ)*g^2)]
    obtain ⟨D,fail⟩ := SeparableLogisticShortStep.hard (p := p) (by omega)
      g0 hg hR (by unfold g; field_simp) hB hε t (Or.inr point)
    rw [bn,show h/p.R^2=η by unfold h; field_simp] at fail
    exact ⟨D,fail t le_rfl⟩
  let k := ((p.n:ℕ)-1)/2
  let r := (p.n:ℕ)-2*k
  have count : k+k+r=p.n := by omega
  let m := (k:ℝ)/p.n
  let α := (r:ℝ)/p.n
  have hm : 1/3 ≤ m := by
    unfold m
    rw [div_le_div_iff₀ (by norm_num) np,one_mul,mul_comm]
    exact_mod_cast (show (p.n:ℕ) ≤ 3*k by omega)
  have hs : 2*m+α=1 := by
    dsimp only [m,α]
    rw [← mul_div_assoc,← add_div,div_eq_iff np.ne',one_mul]
    exact_mod_cast (show 2*k+r = (p.n:ℕ) by omega)
  have ha : 0 ≤ α := by unfold α; positivity
  obtain ⟨hc,D,run⟩ := sample p (by omega) (by omega) count hR hγ hg hm
  refine ⟨D,run η t ?_⟩
  intro j hj
  apply he.trans_le
  have hk : 8192 ≤ h*(m*slope g^2) := by
    nlinarith only [short,mul_le_mul_of_nonneg_left hc h0.le]
  apply oscillating_loss hm (by linarith) ha hs hc hk j
  have hj' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ) ≤ t) (sq_nonneg g)
  linarith only [hj',cost,hε,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end LongTails.Proofs.SeparableLogisticCoarseInstance

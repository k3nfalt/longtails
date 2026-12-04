import LongTails.Proofs.SeparableLogisticTripleScores
import LongTails.Proofs.SeparableLogisticPairGrowth

open scoped RealInnerProductSpace BigOperators

namespace LongTails.Proofs.SeparableLogisticTriplePair

open SeparableLogisticTripleScores SeparableLogisticTrajectory SeparableLogisticCoverage

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι → E} {g : ℝ}

lemma sum_three (e : Fin 3 ≃ ι) (f : ι → ℝ) :
    ∑ i,f i=f (e 0)+f (e 1)+f (e 2) := by rw [← e.sum_comp f,Fin.sum_univ_three]

noncomputable def mass (z : Rows x g) (B : ℝ) (s t : ℕ) (i : ι) :=
  (coeff x B t i-coeff x B s i)*z.l i

lemma total_mass (z : Rows x g) (B : ℝ) (s t : ℕ) : ∑ i,mass z B s t i=z.used B t-z.used B s := by
  simp only [mass,Rows.used,sub_mul,Finset.sum_sub_distrib]

lemma score_change (z : Rows x g) (B : ℝ) (s t : ℕ) (i : ι) :
    z.score B t i-z.score B s i = ∑ j,mass z B s t j*⟪z.e j,z.e i⟫ := by
  simp only [z.score_sum B,←Finset.sum_sub_distrib,mass,sub_mul]

noncomputable def angle (z : Rows x g) (e : Fin 3 ≃ ι) := 1+⟪z.e (e 0),z.e (e 1)⟫

noncomputable def pairScore (z : Rows x g) (e : Fin 3 ≃ ι) (B : ℝ) (s : ℕ) :=
  z.score B s (e 0)+z.score B s (e 1)

lemma corr (z : Rows x g) (i j : ι) : |⟪z.e i,z.e j⟫| ≤ 1 := by
  exact (abs_real_inner_le_norm ..).trans_eq (by rw [z.unit,z.unit,one_mul])

lemma pair_angle (z : Rows x g) (e : Fin 3 ≃ ι) (u : E) (hu : ‖u‖=1) (hg : 0≤g)
    (sep : ∀ i,g ≤ ⟪u,z.e i⟫) : 2*g^2 ≤ angle z e ∧ angle z e ≤ 2 := by
  let v := z.e (e 0)+z.e (e 1)
  have h := real_inner_le_norm u v
  dsimp only [v] at h
  rw [hu,one_mul,inner_add_right] at h
  have lo : 2*g ≤ ‖v‖ := by linarith only [h,sep (e 0),sep (e 1)]
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*g) lo 2
  have eq : ‖v‖^2 = 2*angle z e := by
    dsimp only [v,angle]
    rw [norm_add_sq_real,z.unit,z.unit]; ring
  exact ⟨by linarith only [sq,eq,show (2*g)^2=4*g^2 by ring],
    by dsimp only [angle];linarith only [(abs_le.mp (corr z (e 0) (e 1))).2]⟩

lemma pair_motion (z : Rows x g) (e : Fin 3 ≃ ι) (B : ℝ) (s t : ℕ) :
    let F := mass z B s t (e 2)
    let K := ⟪z.e (e 2),z.e (e 0)⟫+⟪z.e (e 2),z.e (e 1)⟫
    pairScore z e B t=pairScore z e B s +
      angle z e*(z.used B t-z.used B s-F)+K*F := by
  intro F K
  have h₀ := score_change z B s t (e 0)
  have h₁ := score_change z B s t (e 1)
  have full := total_mass z B s t
  rw [sum_three e] at h₀ h₁ full
  simp only [real_inner_self_eq_norm_sq,z.unit,one_pow,mul_one] at h₀ h₁
  rw [←real_inner_comm (z.e (e 1)) (z.e (e 0))] at h₀
  dsimp only [pairScore,angle,K,F]
  rw [←full]; linarith only [h₀,h₁]

lemma pair_step (z : Rows x g) (hg : 0≤g) (e : Fin 3 ≃ ι) (B θ μ τ : ℝ)
    (s : ℕ) (m0 : 0≤μ) (reserve : τ ≤ μ/64)
    (contacts : ∀ i : Fin 3,i≠2 → ∃ j,s≤j ∧ j≤s+1 ∧ z.score B j (e i)≤τ)
    (cold : ∀ j,s≤j → j<s+2 → e 2 ∉ touch x B θ j)
    (trunc : 128*θ ≤ angle z e*μ) (step : μ ≤ z.used B (s+2)-z.used B s) :
    (1+angle z e/4)*(pairScore z e B s+μ) ≤ pairScore z e B (s+2)+μ := by
  let δ := angle z e
  have hδ := abs_le.mp (corr z (e 0) (e 1))
  have hf : 0≤mass z B s (s+2) (e 2) :=
    mul_nonneg (sub_nonneg.mpr (coeff_mono x B _ (by omega))) (hg.trans (z.len _).1)
  have upper : coeff x B (s+2) (e 2)-coeff x B s (e 2) ≤ 2*θ := by
    have b := coeff_interval_le x B θ s (s+2) (by omega) (e 2) (by
      intro j hs ht
      by_contra! h
      exact cold j hs ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.le⟩))
    simpa only [Nat.add_sub_cancel_left,Nat.cast_ofNat] using b
  have fc := (mul_le_of_le_one_right (sub_nonneg.mpr (coeff_mono x B (e 2) (by omega : s≤s+2)))
    (z.len (e 2)).2).trans upper
  apply SeparableLogisticPairGrowth.block (F:=mass z B s (s+2) (e 2))
    (c₃:=⟪z.e (e 2),z.e (e 0)⟫+⟪z.e (e 2),z.e (e 1)⟫)
  · dsimp only [angle];linarith only [hδ.1]
  · dsimp only [angle];linarith only [hδ.2]
  · exact m0
  · exact reserve
  · exact hf
  · change mass z B s (s+2) (e 2) ≤ 2*θ at fc
    linarith only [fc,trunc]
  · linarith only [(abs_le.mp (corr z (e 2) (e 0))).1,(abs_le.mp (corr z (e 2) (e 1))).1]
  · exact step
  · apply z.pair_cover hg B (e 0) (e 1)
    · obtain ⟨j,a,b,h⟩ := contacts 0 (by decide)
      exact ⟨j,a,by omega,h⟩
    · obtain ⟨j,a,b,h⟩ := contacts 1 (by decide)
      exact ⟨j,a,by omega,h⟩
  · exact pair_motion z e B s (s+2)

end LongTails.Proofs.SeparableLogisticTriplePair

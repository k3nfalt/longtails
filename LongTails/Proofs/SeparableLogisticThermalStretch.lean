import LongTails.Proofs.SeparableLogisticPairGrowth
import LongTails.Proofs.SeparableLogisticTriplePair

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalStretch

open SeparableLogisticTriplePair SeparableLogisticTripleScores

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g : ℝ}

lemma block {δ μ S D S' M F r : ℝ} (dp : 0≤δ) (du : δ≤2) (mp : 0≤μ)
    (leak : 64*F≤δ*μ) (fp : 0≤F) (rp : -2≤r ∧ r≤2) (mass : μ≤M)
    (cover : S≤D+2*M) (move : S'=S+δ*(M-F)+r*F) :
    (1+δ/4)*(S-D+μ) ≤ S'-D+μ ∧ S'-S≤2*δ*M := by
  refine ⟨SeparableLogisticPairGrowth.block (τ:=0) (S:=S-D) (S':=S'-D) dp du mp (by linarith only [mp])
    fp leak rp.1 mass (by linarith only [cover]) (by linarith only [move]),?_⟩
  nlinarith only [move,leak,mul_nonneg dp fp,mul_le_mul_of_nonneg_right rp.2 fp,mul_le_mul_of_nonneg_left mass dp,
    mul_nonneg dp mp]

lemma length {δ μ D : ℝ} (dp : 0<δ) (du : δ≤2) (mp : 0<μ) {k : ℕ} (S V : ℕ→ℝ)
    (init : D≤S 0) (pay : ∀ j<k,(1+δ/4)*(S j-D+μ)≤S (j+1)-D+μ ∧
      S (j+1)-S j≤2*δ*(V (j+1)-V j)) :
    δ*k≤8*Real.log (1+2*δ*(V k-V 0)/μ) := by
  have total (j : ℕ) (hj : j≤k) : S j-S 0≤2*δ*(V j-V 0) := by
    induction j with
    | zero => simp
    | succ j ih => linarith only [ih (by omega),(pay j (by omega)).2]
  apply SeparableLogisticPairGrowth.run_length dp du mp (fun j => S j-S 0) (t:=k) (by simp)
    (total k le_rfl)
  intro j hj
  nlinarith only [(pay j hj).1,mul_le_mul_of_nonneg_left init dp.le]

lemma physical (z : Rows x g) (e : Fin 3≃ι) (B μ τ₀ τ₁ : ℝ) (s t : ℕ) (hg : 0≤g)
    (mp : 0≤μ) (dp : 0≤angle z e)
    (h₀ : ∃ j,s≤j ∧ j≤t ∧ z.score B j (e 0)≤τ₀)
    (h₁ : ∃ j,s≤j ∧ j≤t ∧ z.score B j (e 1)≤τ₁)
    (paid : μ≤z.used B t-z.used B s) (leak : 64*mass z B s t (e 2)≤angle z e*μ) :
    let D:=τ₀+τ₁
    (1+angle z e/4)*(pairScore z e B s-D+μ)≤pairScore z e B t-D+μ ∧
      pairScore z e B t-pairScore z e B s≤2*angle z e*(z.used B t-z.used B s) := by
  intro D
  have st : s≤t := by obtain ⟨j,a,b,_⟩ := h₀;exact a.trans b
  have cap := (abs_le.mp (corr z (e 0) (e 1))).2
  have a := abs_le.mp (corr z (e 2) (e 0))
  have b := abs_le.mp (corr z (e 2) (e 1))
  apply block dp (by dsimp only [angle];linarith only [cap]) mp leak
    (mul_nonneg (sub_nonneg.mpr (SeparableLogisticTrajectory.coeff_mono x B _ st)) (hg.trans (z.len _).1))
    (r:=⟪z.e (e 2),z.e (e 0)⟫+⟪z.e (e 2),z.e (e 1)⟫) ⟨by linarith only [a.1,b.1],by linarith only [a.2,b.2]⟩ paid
  · dsimp only [pairScore,D]
    linarith only [z.touched_by hg B _ h₀,z.touched_by hg B _ h₁]
  · exact pair_motion z e B s t

end LongTails.Proofs.SeparableLogisticThermalStretch

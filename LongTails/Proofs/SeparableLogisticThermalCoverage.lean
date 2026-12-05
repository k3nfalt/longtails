import LongTails.Proofs.SeparableLogisticTriplePair

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalCoverage

open SeparableLogisticTriplePair SeparableLogisticTripleScores SeparableLogisticTrajectory

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B p : ℝ}

lemma touched (z : Rows x g) (e : Fin 3≃ι) {s t : ℕ} {τ : ℝ} (gp : 0≤g) (non : 0≤p)
    (cross : -p≤⟪z.e (e 1),z.e (e 0)⟫) (hit : ∃ j,s≤j ∧ j≤t ∧ z.score B j (e 0)≤τ) :
    z.score B s (e 0)≤τ+p*mass z B s t (e 1)+mass z B s t (e 2) := by
  obtain ⟨j,sj,jt,cap⟩ := hit
  have move := score_change z B s j (e 0)
  rw [sum_three e,real_inner_self_eq_norm_sq,z.unit,one_pow,mul_one] at move
  have fn (i : Fin 3) : 0≤mass z B s j (e i) :=
    mul_nonneg (sub_nonneg.mpr (coeff_mono x B _ sj)) (gp.trans (z.len _).1)
  have mono (i : Fin 3) : mass z B s j (e i)≤mass z B s t (e i) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right (coeff_mono x B _ jt) _) (gp.trans (z.len _).1)
  nlinarith only [move,cap,mul_le_mul_of_nonneg_left cross (fn 1),
    mul_le_mul_of_nonneg_left (abs_le.mp (corr z (e 2) (e 0))).1 (fn 2),fn 0,
    mul_le_mul_of_nonneg_left (mono 1) non,mono 2]

lemma second (z : Rows x g) (e : Fin 3≃ι) {s t : ℕ} {τ : ℝ} (gp : 0≤g) (non : 0≤p)
    (cross : -p≤⟪z.e (e 0),z.e (e 1)⟫) (hit : ∃ j,s≤j ∧ j≤t ∧ z.score B j (e 1)≤τ) :
    z.score B s (e 1)≤τ+p*mass z B s t (e 0)+mass z B s t (e 2) := by
  let v : Fin 3≃ι := (Equiv.swap 0 1).trans e
  have a : v 0=e 1 := by simp [v]
  have b : v 1=e 0 := by simp [v]
  have c : v 2=e 2 := by simp [v,Equiv.swap_apply_of_ne_of_ne (by decide : (2:Fin 3)≠0) (by decide : (2:Fin 3)≠1)]
  simpa only [a,b,c] using touched z v (s:=s) (t:=t) gp non (by simpa only [a,b] using cross)
    (by simpa only [a] using hit)

lemma pair (z : Rows x g) (e : Fin 3≃ι) {s t : ℕ} {τ₀ τ₁ : ℝ} (gp : 0≤g) (non : 0≤p)
    (cross : -p≤⟪z.e (e 0),z.e (e 1)⟫)
    (hit₀ : ∃ j,s≤j ∧ j≤t ∧ z.score B j (e 0)≤τ₀) (hit₁ : ∃ j,s≤j ∧ j≤t ∧ z.score B j (e 1)≤τ₁) :
    pairScore z e B s≤τ₀+τ₁+p*(z.used B t-z.used B s-mass z B s t (e 2))+2*mass z B s t (e 2) := by
  have l := touched z e gp non (by rw [real_inner_comm];exact cross) hit₀
  have r := second z e gp non cross hit₁
  have eq := total_mass z B s t
  rw [sum_three e] at eq
  dsimp only [pairScore]
  linarith only [l,r,congrArg (fun x : ℝ => p*x) eq]

lemma geometric {δ μ α S D S' M F r : ℝ} (dp : 1/2≤δ) (du : δ≤2) (mp : 0≤μ)
    (ap : 0<α) (au : α≤1/64) (fp : 0≤F) (leak : F≤α*μ) (rp : -2≤r) (paid : μ≤M)
    (cover : S≤D+α*(M-F)+2*F) (move : S'=S+δ*(M-F)+r*F) :
    (1+1/(32*α))*(S-D+α*μ)≤S'-D+α*μ := by
  have pos := mp.trans paid
  have cap : S-D≤3*α*M := by nlinarith only [cover,leak,mul_le_mul_of_nonneg_left paid ap.le,mul_nonneg ap.le fp]
  have gain : M/4≤S'-S := by
    nlinarith only [move,mul_le_mul_of_nonneg_right dp pos,mul_le_mul_of_nonneg_right du fp,
      mul_le_mul_of_nonneg_right rp fp,leak,mul_le_mul_of_nonneg_right au mp,paid]
  have inc : (S-D+α*μ)/(32*α)≤S'-S := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [cap,mul_le_mul_of_nonneg_left gain ap.le,mul_le_mul_of_nonneg_left paid ap.le,mul_nonneg ap.le pos]
  linarith only [inc,show (1+1/(32*α))*(S-D+α*μ)=S-D+α*μ+(S-D+α*μ)/(32*α) by ring]

end LongTails.Proofs.SeparableLogisticThermalCoverage

import LongTails.Proofs.GaussNewton.ConvexModels

namespace GaussNewton.ConvexModels

open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem slater_distance {ι : Type*} {F : ι → E → ℝ} (cv : ∀ i, ConvexOn ℝ univ (F i))
    {x b : E} {η v : ℝ} (hη : 0 < η) (hv : 0 ≤ v)
    (hb : ∀ i, F i b ≤ -η) (hx : ∀ i, F i x ≤ v) :
    η * Metric.infDist x {z | ∀ i, F i z ≤ 0} ≤ v * ‖x-b‖ := by
  let t := η/(η+v)
  have hsum : 0 < η+v := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h1 : 0 ≤ 1-t := by dsimp [t]; rw [sub_nonneg, div_le_one hsum]; linarith
  let z := (1-t) • b + t • x
  have hz : z ∈ {z | ∀ i, F i z ≤ 0} := by
    intro i
    have hc := (cv i).2 (mem_univ b) (mem_univ x) h1 ht (show 1-t+t=1 by ring)
    change F i z ≤ _
    have hc' : F i z ≤ (1-t)*(-η)+t*v := hc.trans
      (add_le_add (mul_le_mul_of_nonneg_left (hb i) h1) (mul_le_mul_of_nonneg_left (hx i) ht))
    apply hc'.trans
    dsimp [t]
    field_simp
    linarith
  have hd : x-z = (1-t) • (x-b) := by dsimp [z]; module
  have hd' := Metric.infDist_le_dist_of_mem (x := x) hz
  rw [dist_eq_norm, hd, norm_smul, Real.norm_of_nonneg h1] at hd'
  apply (mul_le_mul_of_nonneg_left hd' hη.le).trans
  have hratio : η*(1-t) ≤ v := by
    dsimp [t]
    field_simp
    nlinarith [sq_nonneg v]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hratio (norm_nonneg _)

omit [InnerProductSpace ℝ E] in

theorem prox_is_nearest {m : E → ℝ} {x p : E} {β : ℝ} (hβ : 0 < β)
    (hp : IsProx m (1/β) x p) (z : E) (hz : m z ≤ m p) : ‖p-x‖ ≤ ‖z-x‖ := by
  have hx := hp z
  have hm := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1/β)
  by_contra! hh
  nlinarith only [hx,hm,mul_self_lt_mul_self (norm_nonneg _) hh]

theorem level_fejer {m : E → ℝ} {s : ℝ} {x p z : E} (hc : ConvexOn ℝ univ m)
    (hp : m p ≤ s) (hnear : ‖x-p‖ = ⨅ w : {w : E // m w ≤ s}, ‖x-w.1‖)
    (hz : m z ≤ s) : ‖p-z‖^2 ≤ ‖x-z‖^2 - ‖p-x‖^2 := by
  have cv : Convex ℝ {w : E | m w ≤ s} := by simpa using hc.convex_le s
  have hi := (norm_eq_iInf_iff_real_inner_le_zero cv hp).mp hnear z hz
  have hd : x-z = (x-p) - (z-p) := by abel
  rw [hd, norm_sub_sq_real (x-p) (z-p), norm_sub_rev p z, norm_sub_rev p x]
  linarith

theorem level_estimates {f : E → ℝ} {m : E → E → ℝ} {L γ M s : ℝ} {x p z : E}
    (hm : Model f m L 0) (hL : 0 ≤ L) (hγ : 0 < γ) (hM : 0 < M)
    (hz : f z = s) (hp : m x p ≤ s)
    (nearest : ‖x-p‖ = ⨅ w : {w : E // m x w ≤ s}, ‖x-w.1‖)
    (hz' : ‖x-z‖ = Metric.infDist x {w | f w = s}) :
    let d := Metric.infDist x {w | f w = s}
    let d' := Metric.infDist p {w | f w = s}
    f p-s ≤ L/2 * ‖p-x‖^2 ∧ ‖p-x‖^2 ≤ d^2 ∧
    (γ*d' ≤ f p-s → d' ≤ L/(2*γ)*d^2) ∧
    (γ*d ≤ f x-s → f x-m x p ≤ M*‖p-x‖ → d'^2 ≤ (1-γ^2/M^2)*d^2) := by
  dsimp only
  let d := Metric.infDist x {w | f w = s}
  let d' := Metric.infDist p {w | f w = s}
  have hfe := level_fejer (hm.convex x) hp nearest (show m x z ≤ s by
    simpa [hz] using hm.lower x z)
  rw [hz'] at hfe
  have hdist : ‖p-x‖^2 ≤ d^2 := by dsimp [d]; linarith [sq_nonneg ‖p-z‖]
  have hup := hm.upper x p
  have hu : f p-s ≤ L/2*‖p-x‖^2 := by linarith
  refine ⟨hu, hdist, ?_, ?_⟩
  · intro hsharp
    change d' ≤ L/(2*γ)*d^2
    have hh := mul_le_mul_of_nonneg_left hdist (show 0 ≤ L/2 by positivity)
    apply (mul_le_mul_iff_right₀ hγ).mp
    have he : γ*(L/(2*γ)*d^2) = L/2*d^2 := by field_simp
    rw [he]
    exact hsharp.trans (hu.trans hh)
  · intro hsharp hmodel
    have h1 : γ*d ≤ M*‖p-x‖ := by dsimp [d]; linarith
    have h2 : (γ*d)^2 ≤ (M*‖p-x‖)^2 := by
      exact pow_le_pow_left₀ (mul_nonneg hγ.le Metric.infDist_nonneg) h1 2
    have hd' : d' ≤ ‖p-z‖ := by
      simpa [d', dist_eq_norm] using (Metric.infDist_le_dist_of_mem (x := p)
        (show z ∈ {w | f w = s} from hz))
    have hsq := pow_le_pow_left₀ (show 0 ≤ d' from Metric.infDist_nonneg) hd' 2
    have hterm : (γ^2/M^2)*d^2 ≤ ‖p-x‖^2 := by
      field_simp
      nlinarith only [h2]
    change d'^2 ≤ (1-γ^2/M^2)*d^2
    dsimp [d] at hterm ⊢
    nlinarith only [hfe, hterm, hsq]

theorem sharp_segment {f : E → ℝ} {m : E → E → ℝ} {L : ℝ} {x p z : E}
    (hm : Model f m L 0) (hL : 0 < L) (hc : ConvexOn ℝ univ f)
    (hp : IsProx (m x) (1/L) x p) {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    f p-f z ≤ (1-t)*(f x-f z) + L/2*t^2*‖z-x‖^2 := by
  let v := (1-t) • x + t • z
  have hv := hc.2 (mem_univ x) (mem_univ z) (sub_nonneg.mpr h1) ht (show 1-t+t=1 by ring)
  change f v ≤ (1-t)*f x + t*f z at hv
  have hh := plain_step hm hL hp v
  have he : v-x = t • (z-x) := by dsimp [v]; module
  rw [he, norm_smul, Real.norm_of_nonneg ht] at hh
  nlinarith only [hh,hv,mul_nonneg hL.le (sq_nonneg ‖v-p‖)]

end GaussNewton.ConvexModels

import LongTails.Proofs.ExploratorySecant

open Matrix LongTails.Setups.AdaptiveNormMixture LongTails.Algorithms.ExploratoryAcceleration
open LongTails.Proofs.BFGSMatrix LongTails.Proofs.BFGSLogPotential LongTails.Proofs.BFGSLogDet

namespace LongTails.Proofs.ExploratoryAcceleration

variable {d : ℕ} {F Q : Mat d} {r : Vec d}

noncomputable def volume (F Q : Mat d) : ℝ :=
  Real.log (F + Q).det - Real.log F.det

lemma volume_nonneg (hF : F.PosDef) (hQ : Q.PosSemidef) : 0 ≤ volume F Q :=
  sub_nonneg.mpr (Real.log_le_log hF.det_pos (det_le_det_add hF hQ))

lemma volume_start {σ : ℝ} (hσ : 0 < σ) (hQ : Q.PosSemidef) :
    volume (σ • (1 : Mat d)) (σ • Q) = Real.log (1 + Q).det := by
  have h : 0 < (1 + Q).det := (PosDef.one.add_posSemidef hQ).det_pos
  rw [volume, ← smul_add, det_smul_fin, det_smul_fin, det_one, mul_one,
    Real.log_mul (pow_pos hσ d).ne' h.ne']
  ring

lemma learn_psd (hq : 0 < r ⬝ᵥ (F⁻¹ *ᵥ r)) :
    ((r ⬝ᵥ (F⁻¹ *ᵥ r))⁻¹ • vecMulVec r r).PosSemidef := by
  have h : (vecMulVec r r).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star r
  exact h.smul (inv_pos.mpr hq).le

lemma learn_mono (hq : 0 < r ⬝ᵥ (F⁻¹ *ᵥ r)) : LeQ F (learn F r) := by
  intro v
  have h := (learn_psd hq).dotProduct_mulVec_nonneg v
  rw [learn, add_mulVec, dotProduct_add]
  exact le_add_of_nonneg_right (by simpa using h)

lemma volume_drop (hF : F.PosDef) (hQ : Q.PosSemidef)
    (hq : 0 < r ⬝ᵥ (F⁻¹ *ᵥ r))
    (hr : 4 * (r ⬝ᵥ ((F + Q)⁻¹ *ᵥ r)) ≤ r ⬝ᵥ (F⁻¹ *ᵥ r)) :
    volume (learn F r) Q + 1 / 4 ≤ volume F Q := by
  have hM := hF.add_posSemidef hQ
  have hq' := posDef_quad_nonneg hM.inv r
  let a := (r ⬝ᵥ (F⁻¹ *ᵥ r))⁻¹ * (r ⬝ᵥ ((F + Q)⁻¹ *ᵥ r))
  have ha : a ≤ 1 / 4 := by
    unfold a
    rw [inv_mul_le_iff₀ hq]
    linarith
  have ha' : 0 < 1 + a := by dsimp [a]; positivity
  have hdet : (learn F r).det = F.det * 2 := by
    rw [learn, det_add_rankOne F ((isUnit_iff_isUnit_det _).mp hF.isUnit), inv_mul_cancel₀ hq.ne']
    ring
  have hd : (learn F r + Q).det = (F + Q).det * (1 + a) := by
    rw [learn, add_right_comm, det_add_rankOne (F + Q) ((isUnit_iff_isUnit_det _).mp hM.isUnit)]
  rw [volume, volume, hdet, hd, Real.log_mul hM.det_pos.ne' ha'.ne',
    Real.log_mul hF.det_pos.ne' (by norm_num)]
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h2
  linarith [Real.log_le_sub_one_of_pos ha']

variable {p : Params} {f : Vec p.d → ℝ} {g : Vec p.d → Vec p.d} {U : Vec p.d}

def Upper (p : Params) (f : Vec p.d → ℝ) (g : Vec p.d → Vec p.d) (P : Mat p.d) :=
  ∀ x v, f (x + v) ≤ f x + g x ⬝ᵥ v + p.ρ * (v ⬝ᵥ v + v ⬝ᵥ (P *ᵥ v)) / 2

lemma inverse_bound (hp : Valid p) (h : Model p f g U) {A P : Mat p.d}
    (hP : P.PosSemidef) (hu : Upper p f g P) {σ : ℝ} (hs : p.ρ ≤ σ)
    (hF : A.PosDef) (hL : LeQ (σ • 1) A) (x y : Vec p.d) :
    (g x - g y) ⬝ᵥ ((A + σ • P)⁻¹ *ᵥ (g x - g y)) ≤ (g x - g y) ⬝ᵥ (x - y) := by
  let v := (A + σ • P)⁻¹ *ᵥ (g x - g y)
  have hM := hF.add_posSemidef (hP.smul (hp.2.2.2.1.trans hs))
  have hv : (A + σ • P) *ᵥ v = g x - g y := mulVec_inv_mulVec hM _
  have hn : 0 ≤ v ⬝ᵥ (P *ᵥ v) := by simpa using hP.dotProduct_mulVec_nonneg v
  have hn' : 0 ≤ v ⬝ᵥ v := by simpa using posDef_quad_nonneg PosDef.one v
  have h1 := mul_le_mul_of_nonneg_right hs (add_nonneg hn' hn)
  have h2 := hL v
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h2
  have h3 := congrArg (fun w => v ⬝ᵥ w) hv
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v (g x - g y)] at h3
  have h4 : 2 * ((g x - g y) ⬝ᵥ v) ≤ (g x - g y) ⬝ᵥ (x - y) +
      p.ρ * (v ⬝ᵥ v + v ⬝ᵥ (P *ᵥ v)) := by
    have a := (h.tangent y (x + -v)).trans (hu x (-v))
    have b := (h.tangent x (y + v)).trans (hu y v)
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_add, mulVec_neg, neg_dotProduct,
      dotProduct_neg] at a b ⊢
    linarith
  change (g x - g y) ⬝ᵥ v ≤ _
  linarith

def Tracks (p : Params) (f : Vec p.d → ℝ) (g : Vec p.d → Vec p.d) (u : Vec p.d)
    (T b : ℕ) (F : Mat p.d) : Prop :=
  u = 0 ∨ ∃ P : Mat p.d, P.PosSemidef ∧ Upper p f g P ∧
    (∀ x (s : ℝ), f (x + s • u) ≤ f x + s * (g x ⬝ᵥ u) + p.B * s ^ 2 / 2) ∧
    (∀ σ : ℝ, σ = scale p.toPublic T / p.R ^ 2 → p.ρ ≤ σ →
      (b : ℝ) + 4 * volume F (σ • P) ≤ 4 * p.J ∧
      u ⬝ᵥ (F *ᵥ u) ≤ scale p.toPublic T + p.B * b / 4)

lemma tracks_start (hp : Valid p) {u : Vec p.d} (he : Extra p f g u) {T : ℕ} {σ : ℝ}
    (hσ : 0 < σ) (hs : σ = scale p.toPublic T / p.R ^ 2) :
    Tracks p f g u T 0 (σ • 1) := by
  rcases he with he | ⟨hr, ⟨P, hP, hJ, hu⟩, hd⟩
  · exact Or.inl he
  refine Or.inr ⟨P, hP, hu, hd, fun w hw _ => ?_⟩
  rw [hw.trans hs.symm, volume_start hσ hP, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, Nat.cast_zero]
  have hb : σ * p.R ^ 2 ≤ scale p.toPublic T := by
    rw [hs]
    exact le_of_eq (div_mul_cancel₀ _ (sq_pos_of_pos hp.2.2.1).ne')
  constructor <;> linarith [mul_le_mul_of_nonneg_left hr hσ.le]

lemma tracks_learn (hp : Valid p) (h : Model p f g U) {u : Vec p.d} {T b : ℕ}
    {A : Mat p.d} (ht : Tracks p f g u T b A) (hA : A.PosDef)
    (hl : LeQ ((scale p.toPublic T / p.R ^ 2) • 1) A) (x y : Vec p.d)
    (hq : 4 * ((g x - g y) ⬝ᵥ (x - y)) < (g x - g y) ⬝ᵥ (A⁻¹ *ᵥ (g x - g y))) :
    Tracks p f g u T (b + 1) (learn A (g x - g y)) := by
  rcases ht with he | ⟨P, hP, hu, hd, hb⟩
  · exact Or.inl he
  refine Or.inr ⟨P, hP, hu, hd, fun σ hs hρ => ?_⟩
  obtain ⟨h1, h2⟩ := hb σ hs hρ
  rw [← hs] at hl
  have hq0 : 0 < (g x - g y) ⬝ᵥ (A⁻¹ *ᵥ (g x - g y)) := by
    linarith [secant_nonneg h x y]
  have hi := inverse_bound hp h hP hu hρ hA hl x y
  have hv := volume_drop hA (hP.smul (hp.2.2.2.1.trans hρ)) hq0 (by linarith)
  have hd' := secant_ray h x y u hp.2.2.2.2.1 hd
  have hc : ((g x - g y) ⬝ᵥ (A⁻¹ *ᵥ (g x - g y)))⁻¹ *
      ((g x - g y) ⬝ᵥ u) ^ 2 ≤ p.B / 4 := by
    rw [inv_mul_le_iff₀ hq0]
    linarith [mul_le_mul_of_nonneg_left hq.le hp.2.2.2.2.1]
  rw [Nat.cast_add, Nat.cast_one]
  refine ⟨by linarith, ?_⟩
  rw [learn, add_mulVec, smul_mulVec, vecMulVec_mulVec', smul_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_comm u (g x - g y)]
  linarith

end LongTails.Proofs.ExploratoryAcceleration

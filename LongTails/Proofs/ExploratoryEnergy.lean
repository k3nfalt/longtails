import LongTails.Proofs.ExploratoryMetric
import LongTails.Proofs.ExploratoryEntropy

open Matrix LongTails.Setups.AdaptiveNormMixture LongTails.Algorithms.ExploratoryAcceleration
open LongTails.Proofs.BFGSMatrix LongTails.Proofs.BFGSLogPotential LongTails.Proofs.BFGSLogDet

namespace LongTails.Proofs.ExploratoryAcceleration

variable {d : ℕ} {A : Mat d}

noncomputable def charge (T b : ℕ) (F : Mat d) (G : Vec d) :=
  if b < T then (G ⬝ᵥ (F⁻¹ *ᵥ G)) / 2 else 0

lemma charge_nn (hA : A.PosDef) (T b : ℕ) (G : Vec d) : 0 ≤ charge T b A G := by
  unfold charge
  split
  · exact div_nonneg (posDef_quad_nonneg hA.inv G) (by norm_num)
  · exact le_rfl

lemma charge_drop (hA : A.PosDef) {T b : ℕ} (hb : b < T) (G S : Vec d)
    (hq : 0 < S ⬝ᵥ (A⁻¹ *ᵥ S)) :
    charge T (b + 1) (learn A S) G ≤ charge T b A G := by
  rw [charge, charge, ite_eq_left hb]
  split
  · exact div_le_div_of_nonneg_right
      (inv_anti hA (hA.add_posSemidef (learn_psd hq)) (learn_mono hq) G) (by norm_num)
  · exact div_nonneg (posDef_quad_nonneg hA.inv _) (by norm_num)

lemma charge_support (hA : A.PosDef) {T b : ℕ} (hb : b < T) (G u : Vec d) :
    G ⬝ᵥ u ≤ charge T b A G + (u ⬝ᵥ (A *ᵥ u)) / 2 := by
  have h := posDef_quad_nonneg hA (A⁻¹ *ᵥ G - u)
  rw [mulVec_sub, mulVec_inv_mulVec hA, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    ← symm_dot (posDef_symm hA), mulVec_inv_mulVec hA, dotProduct_comm u G,
    dotProduct_comm _ G] at h
  rw [charge, ite_eq_left hb]
  linarith

lemma charge_move (hA : A.PosDef) (T b : ℕ) (G H S : Vec d) {q : ℝ} (hq : 0 ≤ q)
    (h : b < T → S ⬝ᵥ (A⁻¹ *ᵥ S) ≤ 4 * q) (a : ℝ) :
    2 * a * (S ⬝ᵥ ((if b < T then A⁻¹ *ᵥ G else 0) -
      (if b < T then A⁻¹ *ᵥ H else 0))) +
      (G - H) ⬝ᵥ (if b < T then A⁻¹ *ᵥ H else 0) ≤
      charge T b A G - charge T b A H + 8 * a ^ 2 * q := by
  by_cases hb : b < T
  · simp only [charge, ite_eq_left hb]
    have hs (x y : Vec d) : x ⬝ᵥ (A⁻¹ *ᵥ y) = y ⬝ᵥ (A⁻¹ *ᵥ x) := by
      rw [← symm_dot (posDef_symm hA.inv), dotProduct_comm]
    have ht := posDef_quad_nonneg hA.inv (G - H - (2 * a) • S)
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at ht ⊢
    rw [hs H G, hs G S, hs H S] at ht
    linarith [mul_le_mul_of_nonneg_left (h hb) (sq_nonneg a)]
  · simp only [charge, ite_eq_right hb, sub_zero, dotProduct_zero, mul_zero, zero_add]
    positivity

lemma mass_add (t : ℕ) : mass (t + 1) = mass t + weight t := by
  simp only [mass, weight, Nat.cast_add, Nat.cast_one]
  ring

lemma mass_pos (t : ℕ) : 0 < mass (t + 1) := by unfold mass; positivity

lemma weight_pos (t : ℕ) : 0 < weight t := by unfold weight; positivity

lemma weight_sq (t : ℕ) : 16 * weight t ^ 2 ≤ mass (t + 1) := by
  simp only [mass, weight, Nat.cast_add, Nat.cast_one]
  nlinarith [Nat.cast_nonneg (α := ℝ) t]

lemma blend_dot {p : Public} (s : State p) (G v : Vec p.d) :
    mass (s.t + 1) * (v ⬝ᵥ blend s G) =
      mass s.t * (v ⬝ᵥ s.y) + weight s.t * (v ⬝ᵥ center s G) := by
  rw [blend, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, mul_inv_cancel_left₀ (mass_pos _).ne']

noncomputable def potential (p : Public) (T b : ℕ) (m : Fin p.k → ℝ) (F : Mat p.d)
    (G : Vec p.d) :=
  pool p (scale p T) m G + charge T b F G

lemma move {p : Public} (hk : 0 < p.k) (s : State p) (hW : 0 < scale p s.T)
    (hm : ∀ i, 0 < s.m i) (hF : s.F.PosDef) (v S : Vec p.d) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q = S ⬝ᵥ (probe s - trial s v))
    (hn : ¬ ∃ i, violation s S q i)
    (he : ¬ (s.b < s.T ∧ 4 * q < S ⬝ᵥ (s.F⁻¹ *ᵥ S))) :
    mass (s.t + 1) * q + weight s.t * (v ⬝ᵥ center s (nextG s v)) ≤
      potential p s.T s.b s.m s.F s.G - potential p s.T s.b s.m s.F (nextG s v) := by
  let H := nextG s v
  have hL := pool_move hk hW hm s.G H S hq (weight_pos s.t)
    (fun i => le_of_not_gt (fun h => hn ⟨i, h⟩))
  have hM := charge_move hF s.T s.b s.G H S hq
    (fun h => le_of_not_gt (fun hh => he ⟨h, hh⟩)) (weight s.t)
  have h : 2 * weight s.t * (S ⬝ᵥ (center s s.G - center s H)) + (s.G - H) ⬝ᵥ center s H ≤
      potential p s.T s.b s.m s.F s.G - potential p s.T s.b s.m s.F H +
        16 * weight s.t ^ 2 * q := by
    simp only [center, potential, dotProduct_sub, dotProduct_add] at hL hM ⊢
    linarith
  have ht : mass (s.t + 1) * q = weight s.t * (S ⬝ᵥ (center s s.G - center s H)) := by
    rw [hq', probe, trial, dotProduct_sub, mul_sub, blend_dot, blend_dot, dotProduct_sub]
    unfold H
    ring
  rw [show s.G - H = weight s.t • v by unfold H nextG; abel, smul_dotProduct,
    smul_eq_mul] at h
  change _ + _ * (v ⬝ᵥ center s H) ≤ _ - potential p s.T s.b s.m s.F H
  linarith [mul_le_mul_of_nonneg_right (weight_sq s.t) hq]

variable {p : Params} {f : Vec p.d → ℝ} {g : Vec p.d → Vec p.d} {U : Vec p.d}

lemma tangent_step (h : Model p f g U) (s : State p.toPublic) (v w : Vec p.d)
    (hv : v = g (probe s)) (hw : w = g (trial s v)) :
    mass (s.t + 1) * (f (trial s v) - f U) ≤ mass s.t * (f s.y - f U) +
      weight s.t * (v ⬝ᵥ center s (nextG s v) - v ⬝ᵥ U) +
      mass (s.t + 1) * ((v - w) ⬝ᵥ (probe s - trial s v)) := by
  have h1 := h.tangent (probe s) s.y
  have h2 := h.tangent (probe s) U
  have h3 := h.tangent (trial s v) (probe s)
  rw [← hv, dotProduct_sub] at h1 h2
  rw [← hw, dotProduct_sub] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ mass s.t by unfold mass; positivity)
  have h5 := mul_le_mul_of_nonneg_left h2 (weight_pos s.t).le
  have h6 := mul_le_mul_of_nonneg_left h3 (mass_pos s.t).le
  have h7 := blend_dot s s.G v
  have h8 := blend_dot s (nextG s v) v
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
  rw [mass_add] at h6 h7 h8 ⊢
  unfold trial probe at *
  linarith

def Energy (p : Params) (f : Vec p.d → ℝ) (U : Vec p.d) (s : State p.toPublic) :=
  mass s.t * (f s.y - f U) + potential p.toPublic s.T s.b s.m s.F s.G - s.G ⬝ᵥ U ≤
    scale p.toPublic s.T

lemma energy_step (hp : Valid p) (h : Model p f g U) (s : State p.toPublic)
    (hW : 0 < scale p.toPublic s.T) (hm : ∀ i, 0 < s.m i) (hF : s.F.PosDef)
    (hb : Energy p f U s) (v w : Vec p.d) (hv : v = g (probe s)) (hw : w = g (trial s v))
    {S : Vec p.d} {q : ℝ} (hs : S = v - w) (hq : q = S ⬝ᵥ (probe s - trial s v))
    (hn : ¬ ∃ i, violation s S q i)
    (he : ¬ (s.b < s.T ∧ 4 * q < S ⬝ᵥ (s.F⁻¹ *ᵥ S))) :
    Energy p f U { s with t := s.t + 1, y := trial s v, G := nextG s v } := by
  subst S q
  have hq0 := secant_nonneg h (probe s) (trial s v)
  rw [← hv, ← hw] at hq0
  have h1 := move hp.1 s hW hm hF v _ hq0 rfl hn he
  have h2 := tangent_step h s v w hv hw
  simp only [Energy] at hb ⊢
  rw [show nextG s v ⬝ᵥ U = s.G ⬝ᵥ U - weight s.t * (v ⬝ᵥ U) by
    rw [nextG, sub_dotProduct, smul_dotProduct, smul_eq_mul]]
  linarith

end LongTails.Proofs.ExploratoryAcceleration

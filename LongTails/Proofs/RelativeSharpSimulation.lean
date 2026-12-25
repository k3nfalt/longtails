import LongTails.Proofs.RelativeSharpExposure
import LongTails.Proofs.RelativeSharpTree

open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeSharpSimulation

open RelativeSharpFacet RelativeSharpChain RelativeSharpInstance RelativeSharpExposure
  RelativeSharpTree EscapeChainFamily SharpChainGeometry

noncomputable section

variable {α β D ε : ℝ} (T : Tuning α β) {d k b : ℕ}
  (hnb : (k + 1) * b ≤ d) (hb : 0 < b)

def axes (θ : Hid (k + 1) b) (i : ℕ) := dirOf hnb θ ⟨min i k, by omega⟩

lemma axis (θ : Hid (k + 1) b) (i : ℕ) (hi : i ≤ k) :
    axes hnb θ i = dirOf hnb θ ⟨i, by omega⟩ := by simp [axes, min_eq_left hi]

include hb in
lemma frameOf (θ : Hid (k + 1) b) : Frame (axes hnb θ) k where
  unit i hi := by
    have h : ⟪axes hnb θ i, axes hnb θ i⟫ = 1 := by simp only [axes, dirOf_inner hnb hb, ite_true]
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (axes hnb θ i)]
  orth i j hij hj := by
    rw [axis hnb θ i (by omega), axis hnb θ j hj, dirOf_inner hnb hb, ite_eq_right]
    intro h
    exact hij.ne (congrArg Fin.val h)

def label : Face k → Fin (k + 1)
  | some (some i) => i.castSucc
  | _ => Fin.last k

def simulate (L D : ℝ) (θ : Hid (k + 1) b) (j : ℕ) (i : Fin (k + 1))
    (x : EuclideanSpace ℝ (Fin d)) :=
  L • if i.val ≤ j ∧ i.val < k then
    report T (axes hnb θ i) (partialTarget (axes hnb θ) (16 * β) D i) (gap (16 * β) D i) x
  else normal x

lemma predictable (L D : ℝ) (θ : Hid (k + 1) b) (j : Fin (k + 1)) (σ : Fin b → Bool)
    (t : ℕ) (ht : t < j.val) :
    simulate T hnb L D (θ.1, Function.update θ.2 (θ.1 j) σ) t = simulate T hnb L D θ t := by
  let θ' : Hid (k + 1) b := (θ.1, Function.update θ.2 (θ.1 j) σ)
  have hu (i : ℕ) (hi : i ≤ t) : axes hnb θ' i = axes hnb θ i := by
    have h : θ.1 ⟨i, by omega⟩ ≠ θ.1 j := by
      intro he
      have hh := congrArg Fin.val (θ.1.injective he)
      change i = j.val at hh
      omega
    rw [axis hnb θ' i (by omega), axis hnb θ i (by omega)]
    simp [dirOf, θ', h]
  have hp (i : ℕ) (hi : i ≤ t) :
      partialTarget (axes hnb θ') (16 * β) D i = partialTarget (axes hnb θ) (16 * β) D i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [partialTarget, partialTarget, ih (by omega), hu i (by omega)]
  funext i x
  change simulate T hnb L D θ' t i x = _
  unfold simulate
  split
  · next h => rw [hu _ h.1, hp _ h.1]
  · rfl

variable (hD : 0 < D) (he : 0 < ε) (heD : 16 * ε ≤ D)
  (hk : 6 * ε ≤ gap (16 * β) D k)

include hb hD he heD hk in
lemma coupling (L : ℝ) (θ : Hid (k + 1) b) (j : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (hj : j < k) (hs : ∀ i : Fin (k + 1), j ≤ i.val →
      |⟪dirOf hnb θ i, x⟫| < tol β ε D * (D + ‖x‖)) :
    L • oracle T (axes hnb θ) D k x =
      simulate T hnb L D θ j (label (active T (axes hnb θ) D k x)) x := by
  have h := exposed T (frameOf hnb hb θ) hD he heD hk x hj (by
    intro i hi hi'
    rw [axis hnb θ i hi']
    exact hs _ hi)
  unfold oracle
  rcases h with h|⟨i, hi, h⟩
  · simp [h, reply, label, simulate]
  · simp [h, reply, label, simulate, hi, i.isLt]

include T hb hD he hk in
lemma barrier (θ : Hid (k + 1) b) (x : EuclideanSpace ℝ (Fin d))
    (hs : |⟪dirOf hnb θ (Fin.last k), x⟫| < tol β ε D * (D + ‖x‖)) :
    4 * ε ≤ ‖x - target (axes hnb θ) (16 * β) D k‖ := by
  let u := axes hnb θ
  have F := frameOf hnb hb θ
  have ht := length T F hD
  have hr : gap (16 * β) D k ≤ D := by
    simpa [gap] using gap_anti _ _ (RelativeSharpMargins.small T) hD (Nat.zero_le k)
  by_cases hx : ‖x‖ ≤ 8 * D
  · have h1 : |⟪u k, x⟫| ≤ β ^ 3 * gap (16 * β) D k := by
      apply tiny T hD he hk le_rfl hx
      simpa [u, axes, Fin.last] using hs
    have h2 := (abs_le.mp (abs_real_inner_le_norm (u k) (x - target u (16 * β) D k))).2
    have hu : ‖u k‖ = 1 := F.unit k le_rfl
    rw [hu, one_mul, inner_sub_right] at h2
    have h3 : ⟪u k, target u (16 * β) D k⟫ = -gap (16 * β) D k := by
      rw [target, inner_sub_right, before F _ _ le_rfl le_rfl, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu]
      ring
    have h4 : β ^ 3 ≤ 1 / 4 := by
      nlinarith [T.hβ, T.hsmall, T.hα,
        mul_le_mul_of_nonneg_left (RelativeSharpMargins.small T).le T.hβ.le]
    change 4 * ε ≤ ‖x - target u (16 * β) D k‖
    linarith [(abs_le.mp h1).1, mul_le_mul_of_nonneg_right h4
      (show 0 ≤ gap (16 * β) D k by linarith)]
  · have h := norm_sub_le_norm_sub_add_norm_sub x (target (axes hnb θ) (16 * β) D k) 0
    rw [sub_zero, sub_zero, ht] at h
    linarith

end

end LongTails.Proofs.RelativeSharpSimulation

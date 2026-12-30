import LongTails.Proofs.RelativeSharpHiding

open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeSharpTree

open EscapeChainFamily RelativeSharpHiding

variable {d b k : ℕ} {S : Type}

noncomputable def scale (D : ℝ) (x : EuclideanSpace ℝ (Fin d)) := (D + ‖x‖)⁻¹ • x

lemma scale_norm {D : ℝ} (hD : 0 < D) (x : EuclideanSpace ℝ (Fin d)) : ‖scale D x‖ ≤ 1 := by
  rw [scale, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_one]
  linarith

lemma scale_inner {D δ : ℝ} (hD : 0 < D) {x u : EuclideanSpace ℝ (Fin d)} (h : |⟪u, scale D x⟫| < δ) :
    |⟪u, x⟫| < δ * (D + ‖x‖) := by
  rw [scale, real_inner_smul_right, abs_mul, abs_of_pos (by positivity),
    inv_mul_lt_iff₀ (by positivity), mul_comm] at h
  exact h

variable (query output : S → EuclideanSpace ℝ (Fin d)) (update : S → EuclideanSpace ℝ (Fin d) → S)
  (branch : Hid (k + 1) b → ℕ → Fin (k + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (init : S)

noncomputable def sim (π : Fin (k + 1) → Fin (k + 1)) (θ : Hid (k + 1) b) : ℕ → S
  | 0 => init
  | t + 1 =>
    let s := sim π θ t
    update s (branch θ t (π ⟨min t k, by omega⟩) (query s))

noncomputable def test (D : ℝ) (r : Test (k + 1)) (θ : Hid (k + 1) b) : EuclideanSpace ℝ (Fin d) :=
  let s := sim query update branch init r.1 θ r.2.1
  if r.2.1 ≤ r.2.2 then scale D (if r.2.1.val < k then query s else output s) else 0

lemma independent (hbr : ∀ (θ : Hid (k + 1) b) (j : Fin (k + 1)) σ t, t < j.val →
    branch (θ.1, Function.update θ.2 (θ.1 j) σ) t = branch θ t)
    (D : ℝ) (r : Test (k + 1)) (θ : Hid (k + 1) b) (σ : Fin b → Bool) :
    test query output update branch init D r (θ.1, Function.update θ.2 (θ.1 r.2.2) σ) =
      test query output update branch init D r θ := by
  have he (t : ℕ) (ht : t ≤ r.2.2.val) :
      sim query update branch init r.1 (θ.1, Function.update θ.2 (θ.1 r.2.2) σ) t =
      sim query update branch init r.1 θ t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [sim, ih (by omega), hbr θ r.2.2 σ t ht]
  unfold test
  by_cases h : r.2.1 ≤ r.2.2
  · simp only [he _ h]
  · simp only [ite_eq_right h]

lemma tree (hnb : (k + 1) * b ≤ d) (hb : 0 < b)
    {D δ ε : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hε : 0 < ε)
    (hs : 8 * (((k + 1 : ℕ):ℝ) + 1) ^ 2 ≤ δ ^ 2 * b / 2)
    (hbr : ∀ (θ : Hid (k + 1) b) (j : Fin (k + 1)) σ t, t < j.val →
      branch (θ.1, Function.update θ.2 (θ.1 j) σ) t = branch θ t)
    (full : Hid (k + 1) b → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (code : Hid (k + 1) b → EuclideanSpace ℝ (Fin d) → Fin (k + 1))
    (hc : ∀ θ t x, t < k →
      (∀ j : Fin (k + 1), t ≤ j.val → |⟪dirOf hnb θ j, x⟫| < δ * (D + ‖x‖)) →
      full θ x = branch θ t (code θ x) x)
    (loss : Hid (k + 1) b → S → ℝ) (hl : ∀ θ s, 0 ≤ loss θ s)
    (hout : ∀ θ s, |⟪dirOf hnb θ (Fin.last k), output s⟫| < δ * (D + ‖output s‖) →
      4 * ε ≤ loss θ s) :
    2 * ε * Fintype.card (Hid (k + 1) b) ≤
      ∑ θ : Hid (k + 1) b, loss θ ((fun s => update s (full θ (query s)))^[k] init) := by
  apply average hnb (Nat.succ_pos k) hb hδ hε hs (test query output update branch init D)
    (independent query output update branch init hbr D) _ (fun θ => hl θ _)
  intro θ hg
  let real := fun t : ℕ => (fun s => update s (full θ (query s)))^[t] init
  let π := fun t : Fin (k + 1) => code θ (query (real t))
  let s := sim query update branch init π θ
  have htest (t j : Fin (k + 1)) (h : t ≤ j) :
      let x := if t.val < k then query (s t) else output (s t)
      |⟪dirOf hnb θ j, x⟫| < δ * (D + ‖x‖) := by
    have h' := hg (π, t, j)
    simp only [test, ite_eq_left h] at h'
    exact scale_inner hD (h' (scale_norm hD _))
  have he (t : ℕ) (ht : t ≤ k) : real t = s t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht' : t < k := ht
      have hm : min t k = t := min_eq_left ht'.le
      have hq := hc θ t (query (real t)) ht' (by
        intro j hj
        rw [ih ht'.le]
        simpa only [ite_eq_left ht'] using htest ⟨t, by omega⟩ j hj)
      change (fun a => update a (full θ (query a)))^[t + 1] init = _
      rw [Function.iterate_succ_apply']
      change update (real t) (full θ (query (real t))) = _
      rw [hq]
      have hπ : π ⟨min t k, by omega⟩ = code θ (query (real t)) := by simp [π, hm]
      change _ = sim query update branch init π θ (t + 1)
      rw [sim, hπ]
      rw [← show real t = sim query update branch init π θ t from ih ht'.le]
  apply hout
  change |⟪dirOf hnb θ (Fin.last k), output (real k)⟫| < δ * (D + ‖output (real k)‖)
  rw [he k le_rfl]
  simpa only [Fin.val_last, lt_self_iff_false, ite_false] using htest (Fin.last k) (Fin.last k) le_rfl

end LongTails.Proofs.RelativeSharpTree

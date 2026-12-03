import LongTails.Proofs.AgingChainHard

open scoped BigOperators RealInnerProductSpace Topology

namespace LongTails.Proofs.AgingChainHardLip

open LongTails.Proofs.AgingChainField LongTails.Proofs.AgingChainWall LongTails.Proofs.AgingChainLip
open LongTails.Proofs.AgingChainHard LongTails.Proofs.AgingChainSmooth
open LongTails.Proofs.EllSmoothChain (Chain)
open LongTails.Proofs.EllSmoothHard (Space normSq_hasFDerivAt)
open LongTails.Proofs.AbcHardFunction (sel sel_apply sel_norm sel_opNorm sel_adjoint adjoint_norm)

variable {d n : ℕ} {R : ℝ}

noncomputable def wallFn (R : ℝ) (w : Space d) : ℝ := 16 * R * Vw (‖w‖ ^ 2 / R ^ 2)

lemma line_sq_hasDerivAt (w v : Space d) (τ : ℝ) :
    HasDerivAt (fun s : ℝ => ‖w + s • v‖ ^ 2) (2 * ⟪w + τ • v, v⟫) τ := by
  have hl : HasDerivAt (fun s : ℝ => w + s • v) v τ := by
    have h := ((hasDerivAt_id τ).smul_const v).const_add w
    simpa using h
  have h := (normSq_hasFDerivAt (w + τ • v)).comp_hasDerivAt τ hl
  have h' : HasDerivAt (fun s : ℝ => ‖w + s • v‖ ^ 2) ((2 • innerSL ℝ (w + τ • v)) v) τ := h
  refine h'.congr_deriv ?_
  simp [innerSL_apply_apply]
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [RCLike.conj_to_real]
  ring

lemma line_inner_hasDerivAt (w v : Space d) (τ : ℝ) :
    HasDerivAt (fun s : ℝ => 2 * ⟪w + s • v, v⟫) (2 * ‖v‖ ^ 2) τ := by
  have e : (fun s : ℝ => 2 * ⟪w + s • v, v⟫) = fun s : ℝ => 2 * (⟪w, v⟫ + s * ‖v‖ ^ 2) := by
    funext s
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp
  rw [e]
  have h := (((hasDerivAt_id' τ).mul_const (‖v‖ ^ 2)).const_add ⟪w, v⟫).const_mul 2
  simpa using h

lemma wall_quadratic (hR : 0 < R) (w v : Space d) :
    |wallFn R (w + v) - wallFn R w - ⟪wco R w • w, v⟫| ≤ 160 / R * ‖v‖ ^ 2 := by
  let s : ℝ → ℝ := fun τ => ‖w + τ • v‖ ^ 2
  let s' : ℝ → ℝ := fun τ => 2 * ⟪w + τ • v, v⟫
  have hs : ∀ τ, HasDerivAt s (s' τ) τ := fun τ => line_sq_hasDerivAt w v τ
  have hs' : ∀ τ, HasDerivAt s' (2 * ‖v‖ ^ 2) τ := fun τ => line_inner_hasDerivAt w v τ
  let φ : ℝ → ℝ := fun τ => 16 * R * Vw (s τ / R ^ 2)
  let dφ : ℝ → ℝ := fun τ => 16 / R * (dVw (s τ / R ^ 2) * s' τ)
  let ddφ : ℝ → ℝ := fun τ =>
    16 / R * (ddVw (s τ / R ^ 2) * (s' τ / R ^ 2) * s' τ + dVw (s τ / R ^ 2) * (2 * ‖v‖ ^ 2))
  have h1 : ∀ τ, HasDerivAt φ (dφ τ) τ := by
    intro τ
    have h := ((Vw_hasDerivAt (s τ / R ^ 2)).comp τ ((hs τ).div_const (R ^ 2))).const_mul (16 * R)
    have h' : HasDerivAt φ (16 * R * (dVw (s τ / R ^ 2) * (s' τ / R ^ 2))) τ := h
    refine h'.congr_deriv ?_
    simp only [dφ]
    field_simp
  have h2 : ∀ τ, HasDerivAt dφ (ddφ τ) τ := by
    intro τ
    have ha0 : HasDerivAt (dVw ∘ fun x => s x / R ^ 2)
        (ddVw (s τ / R ^ 2) * (s' τ / R ^ 2)) τ :=
      (dVw_hasDerivAt (s τ / R ^ 2)).comp τ ((hs τ).div_const (R ^ 2))
    have ha : HasDerivAt (fun x => dVw (s x / R ^ 2))
        (ddVw (s τ / R ^ 2) * (s' τ / R ^ 2)) τ := ha0
    have h := (ha.mul (hs' τ)).const_mul (16 / R)
    exact h
  have hB : ∀ τ, |ddφ τ| ≤ 160 / R * ‖v‖ ^ 2 := by
    intro τ
    have ht0 : 0 ≤ s τ / R ^ 2 := by positivity
    have hA := ddVw_mul_le ht0
    have hD0 := dVw_nonneg (s τ / R ^ 2)
    have hD1 := dVw_le (s τ / R ^ 2)
    have hcs : s' τ ^ 2 ≤ 4 * s τ * ‖v‖ ^ 2 := by
      have h := abs_real_inner_le_norm (w + τ • v) v
      have h3 : ⟪w + τ • v, v⟫ ^ 2 ≤ (‖w + τ • v‖ * ‖v‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      simp only [s, s']
      nlinarith
    have hterm1 : |ddVw (s τ / R ^ 2) * (s' τ / R ^ 2) * s' τ| ≤ 9 * ‖v‖ ^ 2 := by
      have e : ddVw (s τ / R ^ 2) * (s' τ / R ^ 2) * s' τ =
          ddVw (s τ / R ^ 2) * (s' τ ^ 2 / R ^ 2) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s' τ ^ 2 / R ^ 2)]
      have h4 : s' τ ^ 2 / R ^ 2 ≤ 4 * (s τ / R ^ 2) * ‖v‖ ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : 4 * (s τ / R ^ 2) * ‖v‖ ^ 2 * R ^ 2 = 4 * s τ * ‖v‖ ^ 2 := by field_simp
        rw [this]; exact hcs
      calc |ddVw (s τ / R ^ 2)| * (s' τ ^ 2 / R ^ 2)
          ≤ |ddVw (s τ / R ^ 2)| * (4 * (s τ / R ^ 2) * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = 4 * (|ddVw (s τ / R ^ 2)| * (s τ / R ^ 2)) * ‖v‖ ^ 2 := by ring
        _ ≤ 4 * (9 / 4) * ‖v‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            linarith
        _ = 9 * ‖v‖ ^ 2 := by ring
    have hterm2 : |dVw (s τ / R ^ 2) * (2 * ‖v‖ ^ 2)| ≤ ‖v‖ ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg ‖v‖]
    simp only [ddφ]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 16 / R)]
    have hsum := abs_add_le (ddVw (s τ / R ^ 2) * (s' τ / R ^ 2) * s' τ)
      (dVw (s τ / R ^ 2) * (2 * ‖v‖ ^ 2))
    have h16 : (0 : ℝ) < 16 / R := by positivity
    calc 16 / R * |ddVw (s τ / R ^ 2) * (s' τ / R ^ 2) * s' τ +
          dVw (s τ / R ^ 2) * (2 * ‖v‖ ^ 2)|
        ≤ 16 / R * (9 * ‖v‖ ^ 2 + ‖v‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ h16.le
          linarith
      _ = 160 / R * ‖v‖ ^ 2 := by ring
  have h := second_order φ dφ ddφ (160 / R * ‖v‖ ^ 2) h1 h2 hB
  have e1 : φ 1 = wallFn R (w + v) := by simp [φ, s, wallFn]
  have e0 : φ 0 = wallFn R w := by simp [φ, s, wallFn]
  have ed : dφ 0 = ⟪wco R w • w, v⟫ := by
    simp only [dφ, s, s', zero_smul, add_zero, wco]
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    ring
  rw [e1, e0, ed] at h
  exact h

lemma wall_lipschitz (hR : 0 < R) (x y : Space d) :
    ‖wco R x • x - wco R y • y‖ ≤ 960 / R * ‖x - y‖ := by
  have h := lipschitz_of_quadratic (wallFn R) (fun w : Space d => wco R w • w) (160 / R)
    (fun w v => wall_quadratic hR w v) x y
  have e : 6 * (160 / R) = 960 / R := by ring
  rw [e] at h
  exact h

lemma hgrad_split (π : Fin (n + 1) ↪ Fin d) (w : Space d) :
    hgrad R π w = cutR R (‖w‖ ^ 2) • vfield π w +
      dcutR R (‖w‖ ^ 2) • ((2 * fC (sel π w)) • w) + wco R w • w := by
  unfold hgrad bco
  rw [add_smul, smul_smul]
  have e : dcutR R (‖w‖ ^ 2) * (2 * fC (sel π w)) = 2 * dcutR R (‖w‖ ^ 2) * fC (sel π w) := by
    ring
  rw [e]
  abel

lemma hgrad_lipschitz (hR : 0 < R) (hR12 : 12 * ((n : ℝ) + 1) ≤ R) (Gf Lf : ℝ)
    (hGf0 : 0 ≤ Gf) (hLf0 : 0 ≤ Lf) (hGf : ∀ u : Chain n, ‖fgrad u‖ ≤ Gf)
    (hLf : ∀ u u' : Chain n, ‖fgrad u - fgrad u'‖ ≤ Lf * ‖u - u'‖)
    (π : Fin (n + 1) ↪ Fin d) (x y : Space d) :
    ‖hgrad R π x - hgrad R π y‖ ≤ (Lf + (5 * Gf + 1000) / R) * ‖x - y‖ := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd := norm_nonneg (x - y)
  have hsel : ∀ a b : Space d, ‖sel π a - sel π b‖ ≤ ‖a - b‖ := by
    intro a b
    rw [← map_sub]; exact sel_norm π _
  have hF : ∀ a b : Space d, |fC (sel π a) - fC (sel π b)| ≤ Gf * ‖a - b‖ := by
    intro a b
    have := lipschitz_of_grad_bound fC fgrad Gf fC_hasGradientAt hGf (sel π a) (sel π b)
    exact this.trans (mul_le_mul_of_nonneg_left (hsel a b) hGf0)
  have hT1 : ‖cutR R (‖x‖ ^ 2) • vfield π x - cutR R (‖y‖ ^ 2) • vfield π y‖ ≤
      (1 * Lf + Gf * (5 / (24 * R ^ 2) * (2 * (4 * R)))) * ‖x - y‖ := by
    apply lip_smul_support (fun w : Space d => cutR R (‖w‖ ^ 2)) (vfield π) Set.univ 1
      (5 / (24 * R ^ 2) * (2 * (4 * R))) Gf Lf (by norm_num) (by positivity) hGf0 hLf0
    · intro w
      rw [abs_of_nonneg (cutR_nonneg R _)]; exact cutR_le_one R _
    · intro w hw; exact absurd (Set.mem_univ w) hw
    · intro a b
      exact comp_normSq_lipschitz (cutR R) (dcutR R) (4 * R) (5 / (24 * R ^ 2)) (by positivity)
        (by positivity) (cutR_hasDerivAt R) (dcutR_abs hR)
        (fun s hs => by
          rw [cutR_of_ge hR (by nlinarith), cutR_of_ge hR (by nlinarith)]) a b
    · intro w _; rw [vfield_norm]; exact hGf _
    · intro a _ b _
      unfold vfield
      rw [← map_sub]
      exact (adjoint_norm π _).trans ((hLf _ _).trans (mul_le_mul_of_nonneg_left (hsel a b) hLf0))
  have hT2 : ‖dcutR R (‖x‖ ^ 2) • ((2 * fC (sel π x)) • x) -
      dcutR R (‖y‖ ^ 2) • ((2 * fC (sel π y)) • y)‖ ≤
      (5 / (24 * R ^ 2) * (2 * (9 * ((n : ℝ) + 1) + 4 * R) + 2 * Gf * (4 * R)) +
        2 * (9 * ((n : ℝ) + 1) + 4 * R) * (4 * R) * (1 / (16 * R ^ 4) * (2 * (4 * R)))) *
        ‖x - y‖ := by
    have hFb : ∀ w : Space d, ‖w‖ ≤ 4 * R → |fC (sel π w)| ≤ 9 * ((n : ℝ) + 1) + 4 * R := by
      intro w hw
      rw [abs_le]
      have h1 := fC_ge (sel π w)
      have h2 := (fC_le (sel π w)).trans (sel_norm π w)
      constructor <;> linarith
    apply lip_smul_support (fun w : Space d => dcutR R (‖w‖ ^ 2))
      (fun w : Space d => (2 * fC (sel π w)) • w) {w : Space d | ‖w‖ ≤ 4 * R}
      (5 / (24 * R ^ 2)) (1 / (16 * R ^ 4) * (2 * (4 * R)))
      (2 * (9 * ((n : ℝ) + 1) + 4 * R) * (4 * R))
      (2 * (9 * ((n : ℝ) + 1) + 4 * R) + 2 * Gf * (4 * R))
      (by positivity) (by positivity) (by positivity) (by positivity)
    · exact fun w => dcutR_abs hR _
    · intro w hw
      simp only [Set.mem_ofPred_eq, not_le] at hw
      exact dcutR_of_ge hR (by nlinarith)
    · intro a b
      exact comp_normSq_lipschitz (dcutR R) (ddcutR R) (4 * R) (1 / (16 * R ^ 4)) (by positivity)
        (by positivity) (dcutR_hasDerivAt R) (ddcutR_abs hR)
        (fun s hs => by
          rw [dcutR_of_ge hR (by nlinarith), dcutR_of_ge hR (by nlinarith)]) a b
    · intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := hFb w hw
      have h2 := mul_le_mul h1 hw (norm_nonneg w) (by positivity)
      linarith
    · intro a ha b hb
      simp only [Set.mem_ofPred_eq] at ha hb
      have e : (2 * fC (sel π a)) • a - (2 * fC (sel π b)) • b =
          (2 * fC (sel π a)) • (a - b) + (2 * (fC (sel π a) - fC (sel π b))) • b := by
        rw [smul_sub, mul_sub, sub_smul]; abel
      rw [e]
      calc ‖(2 * fC (sel π a)) • (a - b) + (2 * (fC (sel π a) - fC (sel π b))) • b‖
          ≤ ‖(2 * fC (sel π a)) • (a - b)‖ + ‖(2 * (fC (sel π a) - fC (sel π b))) • b‖ :=
            norm_add_le _ _
        _ = 2 * |fC (sel π a)| * ‖a - b‖ + 2 * |fC (sel π a) - fC (sel π b)| * ‖b‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (9 * ((n : ℝ) + 1) + 4 * R) * ‖a - b‖ + 2 * (Gf * ‖a - b‖) * (4 * R) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right (by linarith [hFb a ha]) (norm_nonneg _)
            · exact mul_le_mul (by linarith [hF a b]) hb (norm_nonneg _)
                (by have := norm_nonneg (a - b); positivity)
        _ = (2 * (9 * ((n : ℝ) + 1) + 4 * R) + 2 * Gf * (4 * R)) * ‖a - b‖ := by ring
  have hT3 := wall_lipschitz hR x y
  rw [hgrad_split, hgrad_split]
  have e : cutR R (‖x‖ ^ 2) • vfield π x + dcutR R (‖x‖ ^ 2) • ((2 * fC (sel π x)) • x) +
        wco R x • x -
      (cutR R (‖y‖ ^ 2) • vfield π y + dcutR R (‖y‖ ^ 2) • ((2 * fC (sel π y)) • y) +
        wco R y • y) =
      (cutR R (‖x‖ ^ 2) • vfield π x - cutR R (‖y‖ ^ 2) • vfield π y) +
      (dcutR R (‖x‖ ^ 2) • ((2 * fC (sel π x)) • x) -
        dcutR R (‖y‖ ^ 2) • ((2 * fC (sel π y)) • y)) +
      (wco R x • x - wco R y • y) := by abel
  rw [e]
  have hsum := (norm_add₃_le (a := cutR R (‖x‖ ^ 2) • vfield π x - cutR R (‖y‖ ^ 2) • vfield π y)
    (b := dcutR R (‖x‖ ^ 2) • ((2 * fC (sel π x)) • x) -
        dcutR R (‖y‖ ^ 2) • ((2 * fC (sel π y)) • y)) (c := wco R x • x - wco R y • y))
  refine hsum.trans ?_
  have hc1 : 1 * Lf + Gf * (5 / (24 * R ^ 2) * (2 * (4 * R))) = Lf + 5 / 3 * Gf / R := by
    field_simp; ring
  have hc2 : 5 / (24 * R ^ 2) * (2 * (9 * ((n : ℝ) + 1) + 4 * R) + 2 * Gf * (4 * R)) +
        2 * (9 * ((n : ℝ) + 1) + 4 * R) * (4 * R) * (1 / (16 * R ^ 4) * (2 * (4 * R))) ≤
      (21 + 5 / 3 * Gf) / R := by
    have h9 : 9 * ((n : ℝ) + 1) ≤ 3 / 4 * R := by linarith
    have e2 : 5 / (24 * R ^ 2) * (2 * (9 * ((n : ℝ) + 1) + 4 * R) + 2 * Gf * (4 * R)) +
        2 * (9 * ((n : ℝ) + 1) + 4 * R) * (4 * R) * (1 / (16 * R ^ 4) * (2 * (4 * R))) =
        (53 / 12 * (9 * ((n : ℝ) + 1) + 4 * R) / R + 5 / 3 * Gf) / R := by
      field_simp; ring
    rw [e2]
    apply div_le_div_of_nonneg_right _ hR.le
    have : 53 / 12 * (9 * ((n : ℝ) + 1) + 4 * R) / R ≤ 21 := by
      rw [div_le_iff₀ hR]; nlinarith
    linarith
  rw [hc1] at hT1
  have hT2' := hT2.trans (mul_le_mul_of_nonneg_right hc2 hd)
  have e3 : (Lf + (5 * Gf + 1000) / R) * ‖x - y‖ =
      (Lf + 5 / 3 * Gf / R) * ‖x - y‖ + (21 + 5 / 3 * Gf) / R * ‖x - y‖ +
        960 / R * ‖x - y‖ + (5 / 3 * Gf + 19) / R * ‖x - y‖ := by
    field_simp; ring
  rw [e3]
  have hextra : 0 ≤ (5 / 3 * Gf + 19) / R * ‖x - y‖ := by positivity
  linarith

end LongTails.Proofs.AgingChainHardLip

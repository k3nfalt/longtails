import LongTails.Proofs.CurvatureFamily

set_option exponentiation.threshold 1024

namespace LongTails.Proofs.CurvatureExposure

open scoped RealInnerProductSpace Topology BigOperators
open Filter
open LongTails.Setups.StochasticFullHessianSosp
open CurvatureBits CurvatureBlock CurvatureFamily EscapeChainHiding EscapeChainFunction
open EscapeChainGates EscapeChainCertificate EscapeChainInvariance EscapeChainSimulator

variable {d M K B : ℕ} [NeZero M]
variable (h : 2 * K * M ≤ d) (θ : Labels K M)

noncomputable def layer (ω : Coin B M) (l : ℕ) (x : Space d) : ℝ :=
  link (U h θ) (V h θ) l x + prevGam (U h θ) l x *
    (window (U h θ) (V h θ) l x * (boost ω * sgn (ω.2 (idx θ l)) *
      block (axis h (2 * l + 1)) (fun i => sgn (ω.2 i)) x))

lemma sample_eq (ω : Coin B M) (x : Space d) :
    sample h θ ω x =
      RelativeHessianCutoffSpatial.value (radius K) x *
        (∑ l ∈ Finset.range K, layer h θ ω l x) +
        (1 / 2 : ℝ) * FullGeneralizedSmoothZeroQuery.quadratic 2 (0 : Space d) x := by
  unfold sample base objective EscapeChainFunction.hidden noise
  rw [add_right_comm, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hb (a : Fin M) (w : Fin M → Space d) :
      block w (coeff ω a) x = boost ω * sgn (ω.2 a) *
        block w (fun i => sgn (ω.2 i)) x - RidgeJets.value sad (w a) x := by
    simp only [block, coeff, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
  unfold patch layer saddle
  rw [hb]
  unfold V
  ring

lemma off (ω : Coin B M) (l : ℕ) (x : Space d) (hp : ⟪U h θ l, x⟫ ≤ 1 / 2) :
    layer h θ ω (l + 1) x = 0 := by
  have hg := (gam_flat (show ⟪U h θ l, x⟫ ≤ 3 / 5 by linarith)).1
  simp [layer, link, prevPsi, prevGam, RidgeJets.value, (psi_flat hp).1, hg]

def hit (x : Space d) (l : Fin K) (i : Fin M) : Prop :=
  ‖x‖ ≤ 2 * radius K ∧
    (1 / 128 < |⟪axis h (2 * l.val) i, x⟫| ∨ 1 / 128 < |⟪axis h (2 * l.val + 1) i, x⟫|)

omit [NeZero M] in
lemma few (x : Space d) (l : Fin K) :
    ∑ a, ind (hit h x l a) ≤ 2 ^ 278 * ((K : ℝ) + 1) := by
  classical
  by_cases hx : ‖x‖ ≤ 2 * radius K
  · let u := axis h (2 * l.val)
    let v := axis h (2 * l.val + 1)
    have hu := CurvatureBlock.energy (ortho h (show 2 * l.val < 2 * K by omega)) x
    have hv := CurvatureBlock.energy (ortho h (show 2 * l.val + 1 < 2 * K by omega)) x
    have hr := pow_le_pow_left₀ (norm_nonneg x) hx 2
    unfold radius at hr
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hr
    calc
      _ ≤ ∑ a, 2 ^ 14 * (⟪u a, x⟫ ^ 2 + ⟪v a, x⟫ ^ 2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        unfold ind
        split
        next ha =>
          rcases ha.2 with ha | ha
          · change 1 / 128 < |⟪u a, x⟫| at ha
            nlinarith [sq_abs ⟪u a, x⟫, sq_nonneg ⟪v a, x⟫]
          · change 1 / 128 < |⟪v a, x⟫| at ha
            nlinarith [sq_abs ⟪v a, x⟫, sq_nonneg ⟪u a, x⟫]
        next => positivity
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        unfold u v
        norm_num at hr ⊢
        linarith [Nat.cast_nonneg (α := ℝ) K]
  · simp [ind, hit, hx]
    positivity

def Quiet (θ : Labels K M) (m c : ℕ) (x : Space d) : Prop :=
  ∀ l : Fin K, c < (l.val + 1) * m → ¬ hit h x l (θ l)

def Small (θ : Labels K M) (m c : ℕ) (x : Space d) : Prop :=
  ∀ l : ℕ, l < K → c < (l + 1) * m →
    ⟪U h θ l, x⟫ ≤ 1 / 2 ∧ ⟪V h θ l, x⟫ ^ 2 ≤ 1 / 4096

lemma small_near {m c : ℕ} {x : Space d} (hq : Quiet h θ m c x)
    (hx : ‖x‖ ≤ 2 * radius K) : ∀ᶠ y in 𝓝 x, Small h θ m c y := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ i : Fin K, c < (i.val + 1) * m →
      ⟪U h θ i.val, y⟫ ≤ 1 / 2 ∧ ⟪V h θ i.val, y⟫ ^ 2 ≤ 1 / 4096 := by
    rw [eventually_all]
    intro i
    by_cases hc : c < (i.val + 1) * m
    · have h0 := hq i hc
      unfold hit at h0
      have ha : |⟪U h θ i.val, x⟫| ≤ 1 / 128 ∧ |⟪V h θ i.val, x⟫| ≤ 1 / 128 := by
        simpa [U, V, idx, hx, not_or] using h0
      have h1 : Continuous (fun y => ⟪U h θ i.val, y⟫) := by fun_prop
      have h2 : Continuous (fun y => ⟪V h θ i.val, y⟫ ^ 2) := by fun_prop
      have a1 : ⟪U h θ i.val, x⟫ < 1 / 2 :=
        lt_of_le_of_lt ((le_abs_self _).trans ha.1) (by norm_num)
      have a2 : ⟪V h θ i.val, x⟫ ^ 2 < 1 / 4096 := by linarith [clean_sq ha.2]
      filter_upwards [h1.continuousAt.eventually (gt_mem_nhds a1),
        h2.continuousAt.eventually (gt_mem_nhds a2)] with y hy hy' _
      exact ⟨le_of_lt hy, le_of_lt hy'⟩
    · exact Eventually.of_forall fun _ he => (hc he).elim
  filter_upwards [hall] with y hy l hl hc
  exact hy ⟨l, hl⟩ hc

lemma layer_eq {θ' : Labels K M} {m c : ℕ} {x : Space d} {ω : Coin B M}
    {i : Fin K} (hd : ∀ j, j ≠ i → θ j = θ' j)
    (ha : Small h θ m c x) (hb : Small h θ' m c x) (hi : c < (i.val + 1) * m)
    (hs : ω.1.val = 0 → i.val * m ≤ c → ω.2 (θ i) = ω.2 (θ' i))
    (l : ℕ) (hl : l < K) : layer h θ ω l x = layer h θ' ω l x := by
  have he (j : ℕ) (hj : j < i.val) : idx θ j = idx θ' j := by
    have hj' : j < K := by omega
    simp only [idx, dite_eq_left hj']
    exact hd _ (by intro e; have := congrArg Fin.val e; simp at this; omega)
  have hu (j : ℕ) (hj : j < i.val) : U h θ j = U h θ' j := by unfold U; rw [he j hj]
  have hv (j : ℕ) (hj : j < i.val) : V h θ j = V h θ' j := by unfold V; rw [he j hj]
  by_cases hprev : l ≠ 0 ∧ c < l * m
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hprev.1
    rw [off h θ ω j x (ha j (by omega) hprev.2).1,
      off h θ' ω j x (hb j (by omega) hprev.2).1]
  have hle : l ≤ i.val := by
    by_contra! hh
    exact hprev ⟨by omega, hi.trans_le (Nat.mul_le_mul_right m hh)⟩
  have hp : prevGam (U h θ) l = prevGam (U h θ') l := by
    cases l with
    | zero => rfl
    | succ j => simp only [prevGam, hu j (by omega)]
  have hw : window (U h θ) (V h θ) l = window (U h θ') (V h θ') l := by
    unfold window quarter
    rw [resid_congr (fun j hj => hu j (by omega)) (fun j hj => hv j (by omega))]
  unfold layer
  rw [hp, hw]
  rcases hle.eq_or_lt with heq | hlt
  · subst l
    have hlink (τ : Labels K M) (ht : Small h τ m c x) :
        link (U h τ) (V h τ) i.val x = 0 :=
      (link_dead_value _ _ _ _ (Or.inl (ht i.val i.isLt hi).2)).1
    rw [hlink θ ha, hlink θ' hb]
    have hi' : i.val * m ≤ c := by
      by_contra! hh
      exact hprev ⟨fun he0 => by rw [he0, zero_mul] at hh; omega, hh⟩
    by_cases hon : ω.1.val = 0
    · simp [idx, hs hon hi']
    · simp [boost, hon]
  · rw [he l hlt, link_congr (fun j hj => hu j (by omega)) (hv l hlt)]

lemma concealed {θ' : Labels K M} {m c : ℕ} {x : Space d} {ω : Coin B M}
    {i : Fin K} (hd : ∀ j, j ≠ i → θ j = θ' j)
    (ha : Quiet h θ m c x) (hb : Quiet h θ' m c x) (hi : c < (i.val + 1) * m)
    (hs : ω.1.val = 0 → i.val * m ≤ c → ω.2 (θ i) = ω.2 (θ' i)) :
    sample h θ ω =ᶠ[𝓝 x] sample h θ' ω := by
  by_cases hx : ‖x‖ ≤ 2 * radius K
  · filter_upwards [small_near h θ ha hx, small_near h θ' hb hx] with y hy hy'
    rw [sample_eq, sample_eq]
    exact congrArg (fun a => RelativeHessianCutoffSpatial.value (radius K) y * a +
      (1 / 2 : ℝ) * FullGeneralizedSmoothZeroQuery.quadratic 2 (0 : Space d) y)
      (Finset.sum_congr rfl fun l hl => layer_eq h θ hd hy hy' hi hs l (Finset.mem_range.mp hl))
  · filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx))]
      with y hy
    rw [sample_eq, sample_eq,
      (RelativeHessianCutoffSpatial.outside_jets (radius_pos K) y (le_of_lt hy)).1]
    simp

end LongTails.Proofs.CurvatureExposure

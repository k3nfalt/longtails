import LongTails.Proofs.SeparableLogisticStableDescent
import LongTails.Proofs.SeparableLogisticNormalization

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticComparator
open LongTails.Proofs.SeparableLogisticStable
open LongTails.Proofs.SeparableLogisticStableDescent
open scoped RealInnerProductSpace

namespace LongTails.Proofs.LogisticNeighborDistance

variable {p : Params}

lemma max_separator (D : Instance p) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, p.γ ≤ ⟪u, signed D.val i⟫ := by
  let e : Point p := EuclideanSpace.single (0 : Fin p.n) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨e, he⟩⟩
  let f := fun u : Point p => Finset.univ.inf' Finset.univ_nonempty (fun i => ⟪u, signed D.val i⟫)
  have cont : Continuous f := Continuous.finset_inf'_apply _ fun i _ => by fun_prop
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : Point p) 1).exists_isMaxOn
    ⟨e, by simpa using he⟩ cont.continuousOn
  refine ⟨u, by simpa using hu, fun i => ?_⟩
  refine D.property.1.symm.le.trans (ciSup_le fun w => ?_)
  have h₁ : (⨅ j, ⟪w.val, signed D.val j⟫) ≤ f w.val :=
    Finset.le_inf' _ _ fun j _ => ciInf_le (Finite.bddBelow_range _) j
  exact (h₁.trans (hmax (by simpa using w.property))).trans (Finset.inf'_le _ (Finset.mem_univ i))

lemma radius_pos (D : Instance p) (hγ : 0 < p.γ) : 0 < p.R :=
  (SeparableLogisticNormalization.rows_scaled D hγ).1

lemma distance_step (D : Instance p) {u : Point p} (hs : ∀ i, p.γ ≤ ⟪u, signed D.val i⟫)
    (hγ : 0 < p.γ) (w : Point p) {η l c : ℝ} (hη : 0 < η) (hρ : 0 ≤ l+c) :
    let y := ((l+c)/p.γ) • u
    ‖step D.val η w-y‖^2 + 2*η*(loss D.val w-term l) + η*(2*c-η*p.R^2)*mass D.val w ≤
      ‖w-y‖^2 := by
  intro y
  let q := fun i => Real.sigmoid (-⟪w, signed D.val i⟫)
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hy (i : Fin p.n) : l+c ≤ ⟪y, signed D.val i⟫ := by
    rw [real_inner_smul_left]
    calc
      _ = (l+c)/p.γ*p.γ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs i) (div_nonneg hρ hγ.le)
  have hi (i : Fin p.n) : term ⟪w, signed D.val i⟫-term l+c*q i ≤
      q i*⟪y-w, signed D.val i⟫ := by
    rw [inner_sub_left]
    have h := softplus_tangent ⟪w, signed D.val i⟫ l
    change term _ + _ * q i ≤ term l at h
    nlinarith only [h, mul_le_mul_of_nonneg_left (hy i) (show 0 ≤ q i from Real.sigmoid_nonneg _)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hg : loss D.val w-term l+c*mass D.val w ≤ ⟪w-y, gradient D.val w⟫ := by
    have e₁ : ⟪w-y, gradient D.val w⟫ = (∑ i, q i*⟪y-w, signed D.val i⟫)/(p.n:ℝ) := by
      rw [← neg_sub y w]
      simp only [gradient, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_right, inner_sum,
        div_eq_inv_mul, q]
    have e₂ : loss D.val w-term l+c*mass D.val w =
        ((∑ i, term ⟪w, signed D.val i⟫)-(p.n:ℝ)*term l+c*∑ i, q i)/(p.n:ℝ) := by
      simp only [loss, mass, term, q]; field_simp
    rw [e₁, e₂]
    exact div_le_div_of_nonneg_right hsum hn.le
  have hsq := gradient_sq_le D.val w
  rw [D.property.2] at hsq
  unfold step
  rw [sub_right_comm, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hη, mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*η),
    mul_le_mul_of_nonneg_left hsq (sq_nonneg η)]

lemma weight_bound (D : Instance p) (hγ : 0 < p.γ) {h l : ℝ} (hh : 0 < h) (hl : 0 ≤ l) (N : ℕ)
    (hmiss : ∀ t < N, term l ≤ loss D.val ((step D.val (h/p.R^2))^[t] 0)) :
    ∑ t ∈ Finset.range N, mass D.val ((step D.val (h/p.R^2))^[t] 0) ≤
      (p.R/p.γ)^2*(1+l/h)^2 := by
  obtain ⟨u, hu, hs⟩ := max_separator D
  have hR := radius_pos D hγ
  let η := h/p.R^2
  have hη : 0 < η := by dsimp only [η]; positivity
  have he : η*p.R^2 = h := by dsimp only [η]; field_simp
  let y := ((l+h)/p.γ) • u
  let w := fun t : ℕ => (step D.val η)^[t] (0 : Point p)
  have acc (k : ℕ) (hk : k ≤ N) :
      ‖w k-y‖^2+η*h*∑ t ∈ Finset.range k, mass D.val (w t) ≤ ‖y‖^2 := by
    induction k with
    | zero => simp [w]
    | succ k ih =>
      have hd := distance_step D hs hγ (w k) (l := l) (c := h) hη (by positivity)
      have hm := hmiss k (by omega)
      rw [he] at hd
      rw [Finset.sum_range_succ]
      change ‖step D.val η (w k)-y‖^2+_+_ ≤ _ at hd
      have hw : w (k+1) = step D.val η (w k) := Function.iterate_succ_apply' _ _ _
      rw [hw]
      nlinarith only [hd, ih (by omega), mul_nonneg hη.le (sub_nonneg.mpr hm)]
  have hy : ‖y‖^2 = (l+h)^2/p.γ^2 := by
    dsimp only [y]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, div_pow]
  have hN := (le_add_of_nonneg_left (sq_nonneg _)).trans (acc N le_rfl)
  rw [hy] at hN
  have hp : 0 < η*h := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  apply hN.trans_eq
  dsimp only [η]; field_simp; ring

lemma exp_bound (l : ℝ) : term l ≤ Real.exp (-l) := by
  simpa [term] using Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-l) by positivity)

lemma term_log {a : ℝ} (ha : 0 < a) : term (Real.log (1/a)) ≤ a := by
  apply (exp_bound _).trans_eq
  rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

private lemma loss_le_twice_weight {s : ℝ} (h : Real.sigmoid (-s) < 1/2) :
    Real.log (1 + Real.exp (-s)) ≤ 2 * Real.sigmoid (-s) := by
  have hc : 1 ≤ 2 * Real.sigmoid s := by rw [Real.sigmoid_neg] at h; linarith
  rw [← Real.sigmoid_mul_rexp_neg s, ← mul_assoc]
  calc
    _ ≤ Real.exp (-s) := by
      simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-s) by positivity)
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le hc

lemma mass_lower (D : Data p) (w : Point p) {r : ℝ} (hr : r < loss D w) :
    min (1/2) ((p.n : ℝ)*r/2) ≤ (p.n : ℝ)*mass D w := by
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  by_contra h
  have small := lt_of_not_ge h
  have hm : (p.n : ℝ)*mass D w = ∑ i, Real.sigmoid (-⟪w, signed D i⟫) := by
    rw [mass]; field_simp
  rw [hm] at small
  have row (i : Fin p.n) : Real.sigmoid (-⟪w, signed D i⟫) < 1/2 :=
    (Finset.single_le_sum (f := fun i => Real.sigmoid (-⟪w, signed D i⟫))
      (fun _ _ => Real.sigmoid_nonneg _) (Finset.mem_univ i)).trans_lt
      (small.trans_le (min_le_left _ _))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => loss_le_twice_weight (row i)
  rw [← Finset.mul_sum] at hsum
  rw [loss, lt_div_iff₀ hn] at hr
  linarith only [hr, hsum, small.trans_le (min_le_right _ _)]

lemma entrance (D : Instance p) (hγ : 0 < p.γ) {h : ℝ} (h1 : 1 ≤ (p.n : ℝ)) (hh : (p.n : ℝ) ≤ h) :
    ∃ j ≤ ⌊256*(p.R/p.γ)^2*h⌋₊, h*loss D.val ((step D.val (h/p.R^2))^[j] 0) ≤ 1/8 := by
  have hp : 0 < h := by linarith
  have hn : 0 < (p.n : ℝ) := by linarith
  let l := Real.log (1/(1/(8*h)))
  have hl₀ : 0 ≤ l := Real.log_nonneg (by rw [one_div_one_div]; linarith)
  have hl : l ≤ 3*h := by
    dsimp only [l]
    rw [one_div_one_div, Real.log_mul (by norm_num) hp.ne', show (8:ℝ)=2^3 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [h1.trans hh,Real.log_le_sub_one_of_pos hp,Real.log_two_lt_d9]
  let N := ⌊256*(p.R/p.γ)^2*h⌋₊+1
  by_contra! far
  have miss (t : ℕ) (ht : t < N) : 1/(8*h) < loss D.val ((step D.val (h/p.R^2))^[t] 0) := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [far t (Nat.lt_succ_iff.mp ht)]
  have weight (t : ℕ) (ht : t < N) : 1/(16*h) ≤ mass D.val ((step D.val (h/p.R^2))^[t] 0) := by
    have hm := mass_lower D.val _ (miss t ht)
    have e : (p.n : ℝ)*(1/(8*h))/2 = (p.n : ℝ)*(1/(16*h)) := by ring
    rw [min_eq_right, e] at hm
    · exact (mul_le_mul_iff_right₀ hn).mp hm
    · rw [e, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have total := weight_bound D hγ hp hl₀ N fun t ht => (term_log (by positivity)).trans (miss t ht).le
  have low := Finset.sum_le_sum (s := Finset.range N) fun t ht => weight t (Finset.mem_range.mp ht)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  have ratio : (1+l/h)^2 ≤ 16 := by
    have hq : l/h ≤ 3 := (div_le_iff₀ hp).mpr hl
    nlinarith only [hq, div_nonneg hl₀ hp.le]
  have count := low.trans (total.trans (mul_le_mul_of_nonneg_left ratio (sq_nonneg _)))
  have : (N : ℝ) ≤ 256*(p.R/p.γ)^2*h := by
    rw [mul_one_div, div_le_iff₀ (by positivity)] at count
    linarith only [count]
  exact (not_lt_of_ge this) (by simpa [N] using Nat.lt_floor_add_one (256*(p.R/p.γ)^2*h))

lemma gradient_lower (D : Instance p) (w : Point p) :
    p.γ*mass D.val w ≤ ‖gradient D.val w‖ := by
  obtain ⟨u, hu, hs⟩ := max_separator D
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have h := real_inner_le_norm u (-gradient D.val w)
  rw [hu, one_mul, norm_neg] at h
  apply le_trans _ h
  simp only [gradient, neg_neg, real_inner_smul_right, inner_sum]
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (hs i)
    (Real.sigmoid_nonneg (-⟪w, signed D.val i⟫))
  rw [← Finset.sum_mul] at sum
  rw [mass, le_inv_mul_iff₀ hn]
  calc
    _ = (∑ i, Real.sigmoid (-⟪w, signed D.val i⟫))*p.γ := by field_simp
    _ ≤ _ := sum

lemma reciprocal_step {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ c)
    (h : y ≤ x-c*x^2) : 1/x+c ≤ 1/y := by
  have hyx : y ≤ x := by linarith [mul_nonneg hc (sq_nonneg x)]
  have hxy := mul_le_mul_of_nonneg_left hyx (mul_nonneg hc hx.le)
  field_simp
  nlinarith only [h, hxy]

lemma tail (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) {w : Point p} {h : ℝ} (hp : 0 < h)
    (hh : (p.n : ℝ) ≤ h) (hw : h*loss D.val w ≤ 1/8) :
    loss D.val ((step D.val (h/p.R^2))^[⌈8*(p.R/p.γ)^2/(h*p.ε)⌉₊] w) ≤ p.ε := by
  have hR := radius_pos D hγ
  let η := h/p.R^2
  let c := η*p.γ^2/8
  let f := fun t : ℕ => loss D.val ((step D.val η)^[t] w)
  have hη : 0 < η := by dsimp only [η]; positivity
  have he : η*p.R^2 = h := by dsimp only [η]; field_simp
  have hc : 0 < c := by dsimp only [c]; positivity
  have pos (t : ℕ) : 0 < f t := loss_pos _ _
  have drop (t : ℕ) (ht : h*f t ≤ 1/8) : f (t+1) ≤ f t-c*(f t)^2 := by
    let v := (step D.val η)^[t] w
    have hb : f (t+1) ≤ f t-η/2*‖gradient D.val v‖^2 := by
      simpa only [f, v, Function.iterate_succ_apply'] using
        step_bound D hη hR (w := v) (by rw [he]; exact ht)
    have hm : f t ≤ 2*mass D.val v :=
      loss_le_mass D.val v ((mul_le_mul_of_nonneg_right hh (pos t).le).trans ht)
    have hg : p.γ/2*f t ≤ ‖gradient D.val v‖ := by
      linarith only [gradient_lower D v, mul_le_mul_of_nonneg_left hm hγ.le]
    have hs := pow_le_pow_left₀ (mul_nonneg (by positivity) (pos t).le) hg 2
    dsimp only [c]
    nlinarith only [hb, mul_le_mul_of_nonneg_left hs hη.le]
  have run (t : ℕ) : h*f t ≤ 1/8 ∧ 1/f 0+t*c ≤ 1/f t := by
    induction t with
    | zero => exact ⟨hw, by simp⟩
    | succ t ih =>
      have hd := drop t ih.1
      have dec : f (t+1) ≤ f t := hd.trans (sub_le_self _ (by positivity))
      refine ⟨(mul_le_mul_of_nonneg_left dec hp.le).trans ih.1, ?_⟩
      have hr := reciprocal_step (pos t) (pos (t+1)) hc.le hd
      rw [Nat.cast_succ]; linarith only [hr, ih.2]
  let K := ⌈8*(p.R/p.γ)^2/(h*p.ε)⌉₊
  change f K ≤ p.ε
  rw [← one_div_le_one_div hε (pos K)]
  have hK : 1/p.ε ≤ (K : ℝ)*c := by
    calc
      _ = (8*(p.R/p.γ)^2/(h*p.ε))*c := by dsimp only [c, η]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hc.le
  linarith only [(run K).2, hK, one_div_pos.mpr (pos 0)]

lemma descent (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (h1 : 1 ≤ (p.n : ℝ)) {h : ℝ}
    (hh : (p.n : ℝ) ≤ h) (hH : 1/Real.sqrt p.ε ≤ h) :
    ∃ j ≤ ⌈2144*(p.R/p.γ)^2*h⌉₊, loss D.val ((step D.val (h/p.R^2))^[j] 0) ≤ p.ε := by
  have hp : 0 < h := by linarith
  obtain ⟨j, hj, good⟩ := entrance D hγ h1 hh
  have last := tail D hγ hε hp hh good
  rw [← Function.iterate_add_apply] at last
  refine ⟨_, ?_, last⟩
  have root := (div_le_iff₀ (Real.sqrt_pos.mpr hε)).mp hH
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) root 2
  rw [mul_pow, Real.sq_sqrt hε.le] at sq
  have second : 8*(p.R/p.γ)^2/(h*p.ε) ≤ 8*(p.R/p.γ)^2*h := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg (p.R/p.γ))]
  have first : (j : ℝ) ≤ 256*(p.R/p.γ)^2*h :=
    (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
  rw [← Nat.ceil_add_natCast (by positivity)]
  apply Nat.ceil_mono
  nlinarith only [first, second, mul_nonneg (sq_nonneg (p.R/p.γ)) hp.le]

lemma coarse (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (hu : p.ε < 1) :
    let l := Real.log (2/p.ε)
    ∃ j ≤ ⌈2*(p.R/p.γ)^2*l/p.ε⌉₊, loss D.val ((step D.val (2*l/p.R^2))^[j] 0) ≤ p.ε := by
  intro l
  have hR := radius_pos D hγ
  obtain ⟨u, hu₁, hs⟩ := max_separator D
  have hl : 0 < l := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  let η := 2*l/p.R^2
  have hη : 0 < η := by dsimp only [η]; positivity
  let y := ((l+l)/p.γ) • u
  let K := ⌈2*(p.R/p.γ)^2*l/p.ε⌉₊
  have hK : 2*(p.R/p.γ)^2*l/p.ε ≤ K := Nat.le_ceil _
  have small : term l ≤ p.ε/2 := by
    have h := term_log (show 0 < p.ε/2 by positivity)
    rwa [one_div_div] at h
  let w := fun t : ℕ => (step D.val η)^[t] (0 : Point p)
  by_contra! miss
  have acc (k : ℕ) (hk : k ≤ K+1) : ‖w k-y‖^2+(k : ℝ)*(η*p.ε) ≤ ‖y‖^2 := by
    induction k with
    | zero => simp [w]
    | succ k ih =>
      have hd : ‖step D.val η (w k)-y‖^2+2*η*(loss D.val (w k)-term l)+
          η*(2*l-η*p.R^2)*mass D.val (w k) ≤ ‖w k-y‖^2 :=
        distance_step D hs hγ (w k) (l := l) (c := l) hη (by positivity)
      have he : 2*l-η*p.R^2 = 0 := by dsimp only [η]; field_simp; ring
      rw [he, mul_zero, zero_mul, add_zero] at hd
      have hw : w (k+1) = step D.val η (w k) := Function.iterate_succ_apply' _ _ _
      have hm : p.ε < loss D.val (w k) := miss k (by omega)
      rw [hw, Nat.cast_succ]
      nlinarith only [hd, ih (by omega), mul_le_mul_of_nonneg_left
        (show p.ε/2 ≤ loss D.val (w k)-term l by linarith only [hm, small]) hη.le]
  have hy : ‖y‖^2 = 2*(p.R/p.γ)^2*l/p.ε*(η*p.ε) := by
    dsimp only [y, η]
    rw [norm_smul, hu₁, mul_one, Real.norm_eq_abs, sq_abs]; field_simp; ring
  have last := acc (K+1) le_rfl
  have hp : 0 < η*p.ε := by positivity
  rw [hy, Nat.cast_succ] at last
  nlinarith only [last, sq_nonneg ‖w (K+1)-y‖, mul_le_mul_of_nonneg_right hK hp.le, hp]

lemma compare (D : Data p) (w y : Point p) :
    loss D w-loss D y ≤ ⟪w-y, gradient D w⟫ := by
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    softplus_tangent ⟪w, signed D i⟫ ⟪y, signed D i⟫
  rw [Finset.sum_add_distrib] at hh
  simp only [gradient, inner_neg_right, real_inner_smul_right, inner_sum, inner_sub_left, loss]
  rw [← sub_div, div_le_iff₀ hn]
  field_simp [hn.ne']
  simp only [sub_mul, Finset.sum_sub_distrib] at hh
  simp only [mul_comm] at hh ⊢
  linarith

lemma near (D : Instance p) (hγ : 0 < p.γ) (hε : p.ε < Real.log 2)
    (hd : Real.log 2-p.ε ≤ 1/32) :
    ∃ j ≤ ⌈256*(p.R/p.γ)^2*(Real.log 2-p.ε)⌉₊,
      loss D.val ((step D.val (1/8/p.R^2))^[j] 0) ≤ p.ε := by
  have hR := radius_pos D hγ
  obtain ⟨u, hu, hs⟩ := max_separator D
  let d := Real.log 2-p.ε
  have dp : 0 < d := sub_pos.mpr hε
  let η := 1/8/p.R^2
  have hη : 0 < η := by dsimp only [η]; positivity
  have he : η*p.R^2 = 1/8 := by dsimp only [η]; field_simp
  let y := (8*d/p.γ) • u
  have hy : loss D.val y ≤ Real.log 2-2*d := by
    have hx (i : Fin p.n) : 8*d ≤ ⟪y, signed D.val i⟫ := by
      rw [real_inner_smul_left]
      calc
        _ = 8*d/p.γ*p.γ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hs i) (by positivity)
    have ht : term (8*d) ≤ Real.log 2-2*d := by
      have h := local_model 0 (-(8*d)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; change d ≤ 1/32 at hd; linarith)
      simp only [zero_sub, neg_neg, neg_zero, Real.sigmoid_zero] at h
      rw [show term 0 = Real.log 2 by norm_num [term]] at h
      change d ≤ 1/32 at hd
      nlinarith only [h, mul_le_mul_of_nonneg_right hd dp.le, dp.le]
    have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
    rw [loss, div_le_iff₀ hn]
    calc
      _ ≤ ∑ _i : Fin p.n, (Real.log 2-2*d) := Finset.sum_le_sum fun i _ =>
        (Real.log_le_log (by positivity) (add_le_add_right
          (Real.exp_le_exp.mpr (neg_le_neg (hx i))) 1)).trans ht
      _ = _ := by simp [mul_comm]; ring
  let w := fun t : ℕ => (step D.val η)^[t] (0 : Point p)
  have hw (t : ℕ) : w (t+1) = step D.val η (w t) := Function.iterate_succ_apply' _ _ _
  have down (t : ℕ) (ht : loss D.val (w t) ≤ Real.log 2) :
      loss D.val (w (t+1)) ≤ loss D.val (w t)-η/2*‖gradient D.val (w t)‖^2 := by
    rw [hw]
    exact step_bound D hη hR (by rw [he]; linarith [Real.log_two_lt_d9])
  have below (t : ℕ) : loss D.val (w t) ≤ Real.log 2 := by
    induction t with
    | zero => exact (loss_zero D.val).le
    | succ t ih => exact ((down t ih).trans (sub_le_self _ (by positivity))).trans ih
  let K := ⌈256*(p.R/p.γ)^2*d⌉₊
  have hK : 256*(p.R/p.γ)^2*d ≤ K := Nat.le_ceil _
  by_contra! miss
  have acc (k : ℕ) (hk : k ≤ K) : ‖w k-y‖^2+(k : ℝ)*(2*η*d) ≤ ‖y‖^2 := by
    induction k with
    | zero => simp [w]
    | succ k ih =>
      have hm : p.ε < loss D.val (w (k+1)) := miss (k+1) hk
      have hc := compare D.val (w k) y
      have hdn := down k (below k)
      have hstep : ‖w (k+1)-y‖^2+2*η*d ≤ ‖w k-y‖^2 := by
        rw [hw] at hm hdn ⊢
        unfold step at hm hdn ⊢
        rw [sub_right_comm, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hη, mul_pow]
        have gap : d ≤ loss D.val (w k-η • gradient D.val (w k))-loss D.val y := by
          dsimp only [d] at hy ⊢; linarith only [hm, hy]
        nlinarith only [mul_le_mul_of_nonneg_left gap hη.le, mul_le_mul_of_nonneg_left hc hη.le,
          mul_le_mul_of_nonneg_left hdn hη.le]
      rw [Nat.cast_succ]; linarith only [hstep, ih (by omega)]
  have hnorm : ‖y‖^2 = 256*(p.R/p.γ)^2*d*(2*η*d) := by
    dsimp only [y, η]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]; field_simp; ring
  have last := acc K le_rfl
  have zero : w K = y := sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith only [last, hnorm, mul_le_mul_of_nonneg_right hK (show 0 ≤ 2*η*d by positivity),
      norm_nonneg (w K-y)]))
  have hm : p.ε < loss D.val (w K) := miss K le_rfl
  rw [zero] at hm
  dsimp only [d] at hy; linarith only [hy, hm, hε]

end LongTails.Proofs.LogisticNeighborDistance

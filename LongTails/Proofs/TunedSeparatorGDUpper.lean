import LongTails.Setups.TunedSeparatorGD
import LongTails.Proofs.Execution

open OracleTemplate Filter Topology
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TunedSeparatorGDUpper

open LongTails.Setups.TunedSeparatorGD

variable {p : Params} {η : ℝ}

noncomputable def step (η : ℝ) (z : Data p) (w : Point p) : Point p := (gd p η).update w (answer z w)

lemma step_of_separates {z : Data p} {w : Point p} (h : Separates z w) : step η z w = w := by
  classical
  simp [step, gd, answer, h]

lemma step_of_not {z : Data p} {w : Point p} (h : ¬ Separates z w) :
    step η z w = w - η • gradient z w := by
  classical
  simp [step, gd, answer, h]

lemma sigmoid_neg_le_exp (x : ℝ) : Real.sigmoid (-x) ≤ Real.exp (-x) := by
  rw [Real.sigmoid_def, neg_neg, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos x) (by linarith [Real.exp_pos x])

private lemma sigmoid_tangent (a x : ℝ) :
    Real.sigmoid (-x)*x ≤ (a-1)*Real.sigmoid (-x)+Real.exp (-a) := by
  have odds : Real.sigmoid (-x)*Real.exp x ≤ 1 := by
    simpa only [neg_neg] using (Real.sigmoid_mul_rexp_neg (-x)).trans_le (Real.sigmoid_le_one _)
  have tangent := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-a)) (Real.sigmoid_nonneg (-x))
  rw [sub_eq_add_neg, Real.exp_add] at tangent
  nlinarith only [tangent,mul_le_mul_of_nonneg_right odds (Real.exp_pos (-a)).le]

noncomputable def weight (z : Data p) (w : Point p) (i : Fin p.n) : ℝ :=
  Real.sigmoid (-⟪w, z i⟫)

noncomputable def mass (z : Data p) (w : Point p) : ℝ :=
  (p.n : ℝ)⁻¹ * ∑ i, weight z w i

noncomputable def push (z : Data p) (w : Point p) : Point p :=
  (p.n : ℝ)⁻¹ • ∑ i, weight z w i • z i

lemma weight_nonneg (z : Data p) (w : Point p) (i : Fin p.n) : 0 ≤ weight z w i :=
  Real.sigmoid_nonneg _

lemma gradient_eq (z : Data p) (w : Point p) : gradient z w = -push z w := rfl

lemma n_pos : (0 : ℝ) < (p.n : ℝ) := by exact_mod_cast p.n.pos

lemma mass_le_one (z : Data p) (w : Point p) : mass z w ≤ 1 := by
  unfold mass
  have h : ∑ i, weight z w i ≤ ∑ _i : Fin p.n, (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ => Real.sigmoid_le_one _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have hn := (n_pos (p := p))
  rw [inv_mul_le_iff₀ hn]; simpa using h

lemma mass_nonneg (z : Data p) (w : Point p) : 0 ≤ mass z w :=
  mul_nonneg (inv_nonneg.2 n_pos.le) (Finset.sum_nonneg fun _ _ => Real.sigmoid_nonneg _)

lemma mass_ge {z : Data p} {w : Point p} (h : ¬ Separates z w) :
    1 / (2 * (p.n : ℝ)) ≤ mass z w := by
  unfold Separates at h
  simp only [not_forall, not_lt] at h
  obtain ⟨i, hi⟩ := h
  have hw : (1 : ℝ) / 2 ≤ weight z w i := by
    have := Real.sigmoid_le (show (0 : ℝ) ≤ -⟪w, z i⟫ by linarith)
    rw [Real.sigmoid_zero] at this
    unfold weight; linarith
  have hsum : weight z w i ≤ ∑ j, weight z w j :=
    Finset.single_le_sum (fun j _ => weight_nonneg z w j) (Finset.mem_univ i)
  rw [mass,one_div,mul_inv_rev]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hw.trans hsum) (inv_nonneg.mpr n_pos.le)

lemma inner_push (z : Data p) (w v : Point p) :
    ⟪v, push z w⟫ = (p.n : ℝ)⁻¹ * ∑ i, weight z w i * ⟪v, z i⟫ := by
  unfold push
  rw [real_inner_smul_right, inner_sum]
  simp_rw [real_inner_smul_right]

lemma norm_push_le {z : Data p} {R : ℝ} (hR : ∀ i, ‖z i‖ ≤ R) (w : Point p) :
    ‖push z w‖ ≤ R * mass z w := by
  unfold push mass
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 n_pos)]
  have h : ‖∑ i, weight z w i • z i‖ ≤ ∑ i, weight z w i * R := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg z w i)]
    exact mul_le_mul_of_nonneg_left (hR i) (weight_nonneg z w i)
  rw [← Finset.sum_mul] at h
  have hn := inv_pos.2 (n_pos (p := p))
  calc (p.n : ℝ)⁻¹ * ‖∑ i, weight z w i • z i‖ ≤ (p.n : ℝ)⁻¹ * ((∑ i, weight z w i) * R) :=
        mul_le_mul_of_nonneg_left h hn.le
    _ = R * ((p.n : ℝ)⁻¹ * ∑ i, weight z w i) := by ring

lemma inner_push_u {z : Data p} {u : Point p} {γ : ℝ} (hu : ∀ i, γ ≤ ⟪u, z i⟫) (w : Point p) :
    γ * mass z w ≤ ⟪u, push z w⟫ := by
  rw [inner_push]
  unfold mass
  rw [mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.2 n_pos.le)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hu i) (weight_nonneg z w i)

noncomputable def logTerm (p : Params) : ℝ := Real.log (2 * Real.exp 1 * p.n)

lemma logTerm_ge_one (p : Params) : 1 ≤ logTerm p := by
  have hn : (1 : ℝ) ≤ p.n := by exact_mod_cast p.n.pos
  unfold logTerm
  rw [show 2 * Real.exp 1 * (p.n : ℝ) = (2 * p.n) * Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  have : 0 ≤ Real.log (2 * p.n) := Real.log_nonneg (by linarith)
  linarith

noncomputable def tangent (p : Params) : ℝ := Real.log (2 * p.n)

lemma tangent_nonneg (p : Params) : 0 ≤ tangent p := by
  have hn : (1 : ℝ) ≤ p.n := by exact_mod_cast p.n.pos
  exact Real.log_nonneg (by linarith)

lemma tangent_le (p : Params) : tangent p ≤ logTerm p := by
  have hn := n_pos (p := p)
  apply Real.log_le_log (by positivity)
  nlinarith only [Real.add_one_le_exp (1 : ℝ), hn]

lemma inner_push_self_le {z : Data p} {w : Point p} (h : ¬ Separates z w) :
    ⟪w, push z w⟫ ≤ tangent p * mass z w := by
  have hn := n_pos (p := p)
  have tail : Real.exp (-tangent p) = 1/(2*p.n) := by
    rw [tangent, Real.exp_neg, Real.exp_log (by positivity), one_div]
  have score := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    sigmoid_tangent (tangent p) ⟪w,z i⟫
  change (∑ i,weight z w i*⟪w,z i⟫) ≤ ∑ i,((tangent p-1)*weight z w i+Real.exp (-tangent p)) at score
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,tail] at score
  have sumM : ∑ i,weight z w i = (p.n:ℝ)*mass z w := by rw [mass]; field_simp
  have small : (p.n:ℝ)*(1/(2*p.n)) ≤ (p.n:ℝ)*mass z w :=
    mul_le_mul_of_nonneg_left (mass_ge h) hn.le
  rw [inner_push,inv_mul_le_iff₀ hn]
  rw [sumM] at score
  linarith only [score,small]

lemma step_not_eq {z : Data p} {w : Point p} (h : ¬ Separates z w) :
    step η z w = w + η • push z w := by
  rw [step_of_not h, gradient_eq, smul_neg, sub_neg_eq_add]

noncomputable def anchor (p : Params) (η γ R : ℝ) : ℝ := (tangent p + η * R ^ 2) / γ

lemma distance_step {z : Data p} {u w : Point p} {γ R : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hu : ∀ i, γ ≤ ⟪u,z i⟫) (hR : ∀ i, ‖z i‖ ≤ R) (h : ¬ Separates z w) :
    ‖step η z w-anchor p η γ R • u‖^2+η^2*R^2/(2*p.n) ≤ ‖w-anchor p η γ R • u‖^2 := by
  let M := mass z w
  let A := anchor p η γ R
  have hA : 0 ≤ A := div_nonneg (add_nonneg (tangent_nonneg p) (by positivity)) hγ.le
  have hAγ : A*γ=tangent p+η*R^2 := by dsimp [A,anchor]; field_simp
  have hM : M^2 ≤ M := by
    nlinarith only [mul_nonneg (mass_nonneg z w) (sub_nonneg.mpr (mass_le_one z w))]
  have hnorm : ‖push z w‖^2 ≤ R^2*M := by
    calc
      _ ≤ (R*M)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_push_le hR w) 2
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hM (sq_nonneg _)
  have hinner := sub_le_sub (inner_push_self_le h) (mul_le_mul_of_nonneg_left (inner_push_u hu w) hA)
  have hmass : η^2*R^2*(1/(2*p.n)) ≤ η^2*R^2*M :=
    mul_le_mul_of_nonneg_left (mass_ge h) (by positivity)
  change ‖step η z w-A • u‖^2+η^2*R^2/(2*p.n) ≤ ‖w-A • u‖^2
  rw [step_not_eq h,show w+η • push z w-A • u=(w-A • u)+η • push z w by abel,
    norm_add_sq_real,real_inner_smul_right,inner_sub_left,real_inner_smul_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos hη]
  have key : tangent p*M-A*(γ*M) = -(η*R^2*M) := by rw [← mul_assoc,hAγ]; ring
  have h1 := mul_le_mul_of_nonneg_left (hinner.trans_eq key) hη.le
  have h2 := mul_le_mul_of_nonneg_left hnorm (sq_nonneg η)
  rw [mul_pow]
  dsimp only [M] at h1 h2 hmass
  have e1 : η^2*R^2*(1/(2*(p.n:ℝ))) = η^2*R^2/(2*p.n) := by ring
  linarith only [h1,h2,hmass,e1]

lemma separated_by {z : Data p} {u : Point p} {γ R : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hR0 : 0 < R) (hu : ∀ i, γ ≤ ⟪u, z i⟫) (hR : ∀ i, ‖z i‖ ≤ R) (hu1 : ‖u‖ = 1) :
    ∃ t : ℕ, (t : ℝ) * (η^2*R^2/(2*p.n)) ≤ anchor p η γ R ^ 2 ∧
      Separates z ((step η z)^[t] 0) := by
  have hn := (n_pos (p := p))
  set A := anchor p η γ R with hA
  have hc : 0 < η^2*R^2/(2*p.n) := by positivity
  by_contra! hno
  have budget (t : ℕ) : ‖(step η z)^[t] 0-A • u‖^2+t*(η^2*R^2/(2*p.n)) ≤ A^2 := by
    induction t with
    | zero => simp [norm_smul,hu1]
    | succ t ih =>
      have fail : ¬ Separates z ((step η z)^[t] 0) := fun hs =>
        absurd hs (hno t (by nlinarith only [ih, sq_nonneg ‖(step η z)^[t] 0-A • u‖]))
      have drop := distance_step hγ hη hu hR fail
      rw [Function.iterate_succ_apply']
      push_cast
      linarith only [drop,ih]
  obtain ⟨N, hN⟩ := exists_nat_gt (A^2/(η^2*R^2/(2*p.n)))
  rw [div_lt_iff₀ hc] at hN
  linarith only [budget N,hN,sq_nonneg ‖(step η z)^[N] 0-A • u‖]

lemma radius_bound (z : Data p) (i : Fin p.n) : ‖z i‖ ≤ radius z := by
  unfold radius
  exact le_ciSup (f := fun j => ‖z j‖) (Set.finite_range _).bddAbove i

private lemma margin_direction (z : Data p) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, margin z ≤ ⟪u, z i⟫ := by
  let score (v : Point p) := ⨅ i, ⟪v, z i⟫
  have hc : Continuous score := by
    simp only [score, ← Finset.inf'_univ_eq_ciInf]
    fun_prop
  have hs : (Metric.sphere (0 : Point p) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, p.d.pos⟩ 1, by simp⟩
  obtain ⟨u, hu, best⟩ := (isCompact_sphere _ _).exists_isMaxOn hs hc.continuousOn
  have unit : ‖u‖ = 1 := by simpa using hu
  let : Nonempty {v : Point p // ‖v‖ = 1} := ⟨⟨u, unit⟩⟩
  have hmax : margin z ≤ score u :=
    ciSup_le fun v => best (by simpa using v.property)
  exact ⟨u, unit, fun i => hmax.trans (ciInf_le (Set.finite_range _).bddBelow i)⟩

lemma exists_direction (z : Data p) {γ' : ℝ} (h : γ' < margin z) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, γ' ≤ ⟪u, z i⟫ := by
  obtain ⟨u, unit, hmax⟩ := margin_direction z
  exact ⟨u, unit, fun i => h.le.trans (hmax i)⟩

lemma first_separation (z : Data p) (hγ : 0 < margin z) (hη : 0 < η) (hR : 0 < radius z) :
    ∃ t : ℕ, (t : ℝ) * (η^2*radius z^2/(2*p.n)) ≤ anchor p η (margin z) (radius z) ^ 2 ∧
      Separates z ((step η z)^[t] 0) := by
  obtain ⟨u, unit, hmax⟩ := margin_direction z
  exact separated_by hγ hη hR hmax (radius_bound z) unit

lemma iterate_stable {z : Data p} {t : ℕ} (hs : Separates z ((step η z)^[t] 0)) :
    ∀ K, t ≤ K → (step η z)^[K] 0 = (step η z)^[t] 0 := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K _ ih => rw [Function.iterate_succ_apply', ih, step_of_separates hs]

lemma execute_eq (z : Data p) (O : Oracle (Point p) (Point p × Bool))
    (hO : ∀ history q seed, O.answer history q seed = answer z q.2) (K : ℕ)
    (seed : (gd p η).Seed) (ξ : (k : ℕ) → O.Seed k) :
    execute O (gd p η) (fun _ => K) seed ξ = (step η z)^[K] 0 := by
  rw [execute_eq_of_answer_eq O (answer z) (fun k q s => hO k (0, q) s), execute_iterate]
  rfl

lemma tuned_output (p : Params) (hp : 0 < p.γ) (hr : 0 < p.R) (z : Instance p)
    (O : Oracle (Point p) (Point p × Bool))
    (hO : ∀ history q seed, O.answer history q seed = answer z.val q.2)
    (seed : (gd p (8*logTerm p/p.R^2)).Seed) (ξ : (k : ℕ) → O.Seed k) :
    Separates z.val (execute O (gd p (8*logTerm p/p.R^2))
      (fun _ => ⌊3*p.n*(p.R/p.γ)^2⌋₊) seed ξ) := by
  let η := 8*logTerm p/p.R^2
  have hL : 0 < logTerm p := lt_of_lt_of_le zero_lt_one (logTerm_ge_one p)
  have hη : 0 < η := div_pos (by positivity) (sq_pos_of_pos hr)
  obtain ⟨t, ht, hs⟩ := first_separation z.val (by rwa [z.property.1]) hη (by rwa [z.property.2])
  rw [z.property.1, z.property.2] at ht
  have hn := n_pos (p := p)
  have hbudget : t ≤ ⌊3*p.n*(p.R/p.γ)^2⌋₊ := by
    apply Nat.le_floor
    have hA : anchor p η p.γ p.R ≤ 9*logTerm p/p.γ := by
      rw [anchor, show η*p.R^2 = 8*logTerm p by dsimp [η]; field_simp]
      exact div_le_div_of_nonneg_right (by linarith only [tangent_le p]) hp.le
    have hA0 : 0 ≤ anchor p η p.γ p.R :=
      div_nonneg (add_nonneg (tangent_nonneg p) (by positivity)) hp.le
    have hsq := pow_le_pow_left₀ hA0 hA 2
    have hstep : η^2*p.R^2/(2*p.n) = 32*logTerm p^2/(p.R^2*p.n) := by
      dsimp [η]; field_simp; ring
    rw [hstep] at ht
    have h1 : (t:ℝ)*(32*logTerm p^2/(p.R^2*p.n)) ≤ (9*logTerm p/p.γ)^2 := ht.trans hsq
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)] at h1
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hL2 : 0 < logTerm p^2 := by positivity
    nlinarith only [h1, hL2, mul_pos hL2 (mul_pos (sq_pos_of_pos hr) hn),
      mul_pos (sq_pos_of_pos hp) hL2]
  change Separates z.val (execute O (gd p η) _ seed ξ)
  rw [execute_eq z.val O hO, iterate_stable hs _ hbudget]
  exact hs

end LongTails.Proofs.TunedSeparatorGDUpper

import LongTails.Proofs.PowerMarginThreshold

open MeasureTheory OracleTemplate Finset Real
open scoped RealInnerProductSpace unitInterval
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Algorithms.HeavyTailedEnergyProbe (initialVector)
open LongTails.Proofs.HeavyTailedProbeGeometry (initialVector_norm)

namespace LongTails.Proofs.PowerMarginLinear

open DuelingTestingExecution PowerMarginLink PowerMarginExecution PowerMarginMasked
open PowerMarginTesting PowerMarginPrediction DuelingBinaryTesting PowerMarginFamily

variable {d : ℕ} {S : Type} {p : Params}

lemma half {x : Point d} (test : (Fin d → Bool) → Bool)
    (ht : ∀ θ, test θ → 1/2 ≤ ⟪x,initialVector θ⟫) :
    (∑ θ, if test θ then (1:ℝ) else 0) ≤ 2^d / 2 := by
  let e : Equiv.Perm (Fin d → Bool) :=
    ⟨fun θ i => !(θ i),fun θ i => !(θ i),by intro θ; ext; simp,by intro θ; ext; simp⟩
  have h (θ) : initialVector (e θ) = -initialVector θ := by
    unfold initialVector
    rw [← smul_neg]
    congr 1
    ext i
    simp [MatrixGeneralizedZO.signVec,MatrixGeneralizedZO.sgnR,e]
    cases θ i <;> norm_num
  let f := fun θ => if test θ then (1:ℝ) else 0
  have hl (θ) : f θ + f (e θ) ≤ 1 := by
    unfold f
    split_ifs with h₁ h₂
    · have hh := ht (e θ) h₂
      rw [h,inner_neg_right] at hh
      linarith [ht θ h₁]
    all_goals norm_num
  have hu := sum_le_sum (s := univ) (fun θ _ => hl θ)
  rw [sum_add_distrib,Equiv.sum_comp e f] at hu
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at hu
  change (∑ θ, f θ) ≤ _
  linarith

lemma chance_test (hd : 0 < d) (test : (Fin d → Bool) → Bool)
    {x : Point d} (hx : ‖x‖ ≤ 1) (ht : ∀ θ, test θ → 1/2 ≤ ⟪x,initialVector θ⟫) :
    exp ((d:ℝ)/256) * (∑ θ, if test θ then (1:ℝ) else 0) ≤ 2^d * (3/4:ℝ)^2 := by
  rcases le_total (d:ℝ) 24 with h|h
  · have he : exp ((d:ℝ)/256) ≤ 9/8 := by
      rw [← inv_inv (exp _),← Real.exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
      linarith only [add_one_le_exp (-((d:ℝ)/256)),h]
    refine (mul_le_mul he (half test ht) (sum_nonneg (by intros; split <;> norm_num)) (by norm_num)).trans_eq ?_
    ring
  have hb := mul_le_mul_of_nonneg_left (rare_direction hd hx test ht) (exp_pos ((d:ℝ)/256)).le
  refine hb.trans ?_
  rw [mul_left_comm, mul_left_comm (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : exp ((d:ℝ)/256 + -d/8) ≤ 9/32 := by
    rw [← inv_inv (exp _),← Real.exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    linarith only [h,add_one_le_exp (-((d:ℝ)/256 + -d/8))]
  linarith

lemma precision (hd : 0 < d) {N : ℕ} (step : S → Bool → S)
    (P : (Fin d → Bool) → S → ℝ) (test : (Fin d → Bool) → S → Bool)
    {L u : ℝ} (hL : 0 < L) (hu : 0 ≤ u)
    (ht : ∀ a, exp (L/256) * (∑ θ, if test θ a then (1:ℝ) else 0) ≤ 2^d * u^2)
    (X : S → Point d) (hx : ∀ s, ‖X s‖ ≤ 1)
    (guess : S → Point d → ℝ) (hg : ∀ s m, guess s m ∈ Set.Icc (1/4 : ℝ) (3/4))
    {δ η : ℝ} (hη : η = 64/√L) (hN : N * δ^2 ≤ L/8192)
    (he : ∀ θ s m, δ < |P θ s - guess s m| → ∃ t, 1 ≤ t ∧
      |P θ s - guess s m| ≤ δ*t ∧ t*η ≤ |⟪initialVector θ - m, X s⟫|)
    (s : S) :
    (∑ θ, acceptance step (P θ) (test θ) N s) ≤ 2^d * u := by
  have hpos : 0 < η := by rw [hη]; positivity
  let next := fun a m (b : Bool) => m + (if b then η else -η) • X a
  let V := fun θ (m : Point d) => 8/η^2 * ‖initialVector θ - m‖^2
  let M := machine next guess hg (fun _ => δ^2) (fun _ => sq_nonneg _)
  have hsingle (θ : Fin d → Bool) :
      (acceptance step (P θ) (test θ) N s)^2 ≤ exp (L/256) * forecast M step (test θ) N s 0 := by
    have h := simulation_on next guess hg (fun _ => δ^2) (fun _ => sq_nonneg _)
      step (P θ) (test θ) (V θ) δ (fun _ _ _ => True) (fun _ m _ _ => by unfold V; positivity)
      (fun _ _ _ _ _ => trivial) (fun _ a m _ h' => by
        obtain ⟨t,ht,hp,hm⟩ := he θ a m h'
        obtain ⟨b,hb⟩ : ∃ b : Bool, ‖initialVector θ - next a m b‖^2 + t*η^2 ≤ ‖initialVector θ - m‖^2 := by
          have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx a) 2) (sq_nonneg η)
          rcases le_abs.mp hm with h₁|h₁
          · refine ⟨true,?_⟩
            simp only [next,ite_true,← sub_sub,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
              mul_pow,sq_abs,real_inner_smul_right]
            nlinarith only [hs,mul_le_mul_of_nonneg_left h₁ hpos.le,
              mul_le_mul_of_nonneg_right ht (sq_nonneg η)]
          · refine ⟨false,?_⟩
            simp only [next,Bool.false_eq_true,ite_false,← sub_sub,norm_sub_sq_real,norm_smul,
              Real.norm_eq_abs,mul_pow,sq_abs,neg_sq,real_inner_smul_right]
            nlinarith only [hs,mul_le_mul_of_nonneg_left h₁ hpos.le,
              mul_le_mul_of_nonneg_right ht (sq_nonneg η)]
        refine ⟨b,pay ht hp ?_,fun _ => trivial⟩
        have h₁ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8/η^2)
        rw [mul_add, show 8/η^2*(t*η^2) = 8*t by field_simp] at h₁
        unfold V
        linarith only [h₁]) N s 0 trivial
    refine h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (forecast_nonneg _ _ _ _ _ _))
    have hh : 8/η^2 = L/512 := by
      rw [hη,div_pow,sq_sqrt (by positivity)]
      field_simp
      ring
    simp only [V,hh,sub_zero,initialVector_norm hd,sum_const,card_univ,Fintype.card_bool,
      nsmul_eq_mul,Nat.cast_ofNat]
    linarith only [hN,hL]
  have hu := sum_le_sum (s := univ) (fun θ _ => hsingle θ)
  rw [← mul_sum] at hu
  let B := 2^d * u^2
  have hh := forecast_total M step test (by unfold B; positivity : 0 ≤ B/exp (L/256))
    (fun a => (le_div_iff₀ (exp_pos _)).mpr
      (by rw [mul_comm]; exact ht a)) N s 0
  have hv := hu.trans (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
  rw [mul_div_cancel₀ _ (exp_pos _).ne'] at hv
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d → Bool => (1:ℝ))
    (fun θ => acceptance step (P θ) (test θ) N s)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at hcs
  apply le_of_sq_le_sq _ (by positivity)
  exact (hcs.trans (mul_le_mul_of_nonneg_left hv (by positivity))).trans_eq (by unfold B; ring)

lemma estimate_calls {ε κ β b : ℝ} (hd : 0 < d)
    (he : 0 < ε) (hk : 0 < κ) (hb : β ∈ Set.Ioo (0:ℝ) 2) (hb' : b = min β 1)
    {N : ℕ} (hN : N ≤ ⌊(d:ℝ) / (κ * ε^β * (1/√d)^b)^2 / 2^66⌋₊) :
    N * (κ * (32*ε)^β * (2*(64/√d))^b)^2 ≤ (d:ℝ)/8192 := by
  have h₁ := (Nat.le_floor_iff (by positivity)).mp hN
  rw [div_div,le_div_iff₀ (by positivity)] at h₁
  have h₂ : (32:ℝ)^β ≤ 32^2 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) hb.2.le).trans_eq (rpow_two _)
  have h₃ : (128:ℝ)^b ≤ 128 := (rpow_le_rpow_of_exponent_le (by norm_num)
    (hb'.le.trans (min_le_right _ _))).trans_eq (rpow_one _)
  rw [mul_rpow (by norm_num) he.le,show 2*(64/√d) = 128*(1/√d) by ring,
    mul_rpow (by norm_num) (by positivity)]
  refine le_trans (b := N * (κ * (32^2*ε^β) * (128*(1/√d)^b))^2) (by gcongr) ?_
  linarith only [h₁, Nat.cast_nonneg (α := ℝ) d]

lemma test_bound (H : Range p (8*p.ε)) (step : S → Bool → S)
    (Z : S → Ball p.d × Ball p.d) (o : S → Ball p.d)
    (test : (Fin p.d → Bool) → Ball p.d → Bool)
    (ht : ∀ θ x, test θ x → 1/2 ≤ ⟪x.val,initialVector θ⟫) (s : S) {N : ℕ}
    (hN : N ≤ ⌊(p.d:ℝ) / (p.κ * p.ε^p.β * (1/√p.d)^min p.β 1)^2 / 2^66⌋₊) :
    let F := fun θ (x : Point p.d) => -(16*p.ε) * ⟪initialVector θ,x⟫
    (∑ θ, acceptance step (fun a => (chance H.transfer (F θ) (Z a) : ℝ))
      (fun a => test θ (o a)) N s) ≤ 2^p.d * (3/4:ℝ) := by
  intro F
  have he := H.valid.2.2.2.2.2.2
  have hk := H.valid.2.2.1
  have hb := H.valid.2.1
  have hd := NeZero.pos p.d
  let η := 64/√p.d
  let r := 32*p.ε
  let X := fun a => (1/2:ℝ) • ((Z a).2.val - (Z a).1.val)
  let c := fun θ a => (chance H.transfer (F θ) (Z a) : ℝ)
  have hη : 0 < η := by unfold η; positivity
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 6*(8*p.ε) := by unfold r; linarith
  have hx (a) : ‖X a‖ ≤ 1 := by
    unfold X
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [(norm_sub_le _ _).trans (add_le_add (mem_closedBall_zero_iff.mp (Z a).2.property)
      (mem_closedBall_zero_iff.mp (Z a).1.property))]
  have hunit (θ) (a) : |⟪initialVector θ,X a⟫| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans (by rw [initialVector_norm hd,one_mul]; exact hx a)
  have hc (θ a) : c θ a = (1+power p (r*⟪initialVector θ,X a⟫))/2 := by
    simp only [c,F,chance,r,X,real_inner_smul_right,inner_sub_right]
    congr 3
    ring
  have hprob (θ a) : c θ a ∈ Set.Icc (1/4:ℝ) (3/4) := by
    have hh : |r*⟪initialVector θ,X a⟫| ≤ 6*(8*p.ε) := by
      rw [abs_mul,abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (hunit θ a)).trans hr'
    have hh' := (mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) hh hb.1.le) hk.le).trans H.signal
    have hn : 0 ≤ p.κ * |r*⟪initialVector θ,X a⟫|^p.β := by positivity
    rw [hc,power,ite_eq_left (hh.trans H.window)]
    split <;> constructor <;> linarith only [hh',hn]
  choose g hg _hg herr using fun a (m : Point p.d) =>
    select_probability (fun θ => c θ a) (fun θ => hprob θ a)
      (fun θ _ => |⟪initialVector θ - m,X a⟫|) hη (p.κ*r^p.β*(2*η)^min p.β 1)
      (fun θ θ' t ht' h₁ h₂ => by
        have ha := h₁ true
        have hb' := h₂ true
        rw [inner_sub_left] at ha hb'
        have h := normalize_gap H.valid hr (hr'.trans H.window) (hunit θ a) (hunit θ' a)
          (h := 2*η*t) (abs_le.mpr (by constructor <;> linarith only
            [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb').1,(abs_le.mp hb').2]))
        have hh := stretch (by positivity : 0 ≤ 2*η) ht'
          (mul_pos hk (rpow_pos_of_pos hr p.β)) (min_le_right p.β 1)
        rw [hc,hc,abs_le]
        constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,hh])
  refine precision hd step c (fun θ a => test θ (o a))
    (Nat.cast_pos.mpr hd) (by norm_num) (fun a =>
      chance_test hd _ (mem_closedBall_zero_iff.mp (o a).property) (fun θ => ht θ (o a))) X hx g hg rfl
    (estimate_calls hd he hk hb rfl hN) ?_ s
  intro θ a m h
  obtain ⟨_, t, h₁,h₂,h₃⟩ := herr a m θ h
  exact ⟨t,h₁,h₂,h₃⟩

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma linear_failure (H : Range p (8*p.ε))
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d)) {N : ℕ}
    (hN : N ≤ ⌊(p.d:ℝ) / (p.κ * p.ε^p.β * (1/√p.d)^min p.β 1)^2 / 2^66⌋₊) :
    ∃ (f : Point p.d → ℝ) (O : Oracle (Ball p.d × Ball p.d) Bool),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun s : A.Seed × ((i : ℕ) → O.Seed i) => execute O A (fun _ => N) s.1 s.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  let Θ := Fin p.d → Bool
  have hv := initialVector_norm (NeZero.pos p.d)
  let z := fun θ : Θ => (⟨initialVector θ,mem_closedBall_zero_iff.mpr (hv θ).le⟩ : Ball p.d)
  let F := fun θ : Θ => fun x : Point p.d => -(16*p.ε) * ⟪initialVector θ,x⟫
  let test := fun θ : Θ => fun x : Ball p.d => decide (1/2 ≤ ⟪x.val,initialVector θ⟫)
  have he := H.valid.2.2.2.2.2.2
  have hm (θ) : Measurable (test θ) := by
    apply measurable_to_bool
    simp only [Set.preimage,Set.mem_singleton_iff,test,decide_eq_true_eq]
    exact measurableSet_le measurable_const (show Measurable
      (fun x : Ball p.d => ⟪x.val,initialVector θ⟫) from Continuous.measurable (by fun_prop))
  have hg (θ) (x) (hh : test θ x = false) : 8*p.ε ≤ F θ x.val - F θ (z θ).val := by
    simp only [test,decide_eq_false_iff_not,not_le] at hh
    simp only [F,z,real_inner_self_eq_norm_sq,hv]
    rw [real_inner_comm] at hh
    nlinarith only [mul_le_mul_of_nonneg_right hh.le he.le]
  have hw : 0 < ∑ _ : Θ, (1:ℝ) := by
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨θ,hθ⟩ := weighted_failure (r := 8) (b := 3/4) (c := 7/8) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => 1) (fun _ => zero_le_one) hw H.valid H.transfer
    F z test hm hg A N (fun s => by
      simpa only [Θ,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fun,
        Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using
        test_bound H A.update (fun t => (A.query t).2) A.output test
          (fun _ _ h => of_decide_eq_true h) (A.initial s) hN)
  refine ⟨F θ,oracle (chance H.transfer (F θ)),admissible H.transfer ?_ ?_,hθ⟩
  · refine ⟨convex_closedBall _ _, fun x _ y _ b c _ _ _ => ?_⟩
    simp only [F,smul_eq_mul,inner_add_right,real_inner_smul_right]
    exact le_of_eq (by ring)
  · refine lipschitzOnWith_iff_norm_sub_le.mpr (fun x _ y _ => ?_)
    change ‖-(16*p.ε) * ⟪initialVector θ,x⟫ - -(16*p.ε) * ⟪initialVector θ,y⟫‖ ≤ _
    rw [← mul_sub,← inner_sub_right,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by positivity :
      0 < 16*p.ε)]
    have hx := abs_real_inner_le_norm (initialVector θ) (x-y)
    rw [hv,one_mul] at hx
    exact mul_le_mul (by linarith only [H.lipschitz,he]) hx (abs_nonneg _) (by positivity)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma no_calls (hp : parameterRange p) (hf : ∃ ψ, Transfer p ψ) (he : p.ε < p.G)
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d)) :
    ∃ (f : Point p.d → ℝ) (O : Oracle (Ball p.d × Ball p.d) Bool),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun s : A.Seed × ((i : ℕ) → O.Seed i) => execute O A (fun _ => 0) s.1 s.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  by_contra! h
  let P := (A.law : Measure A.Seed).prod (uniforms : Measure (ℕ → I))
  let out := fun s : A.Seed × (ℕ → I) => (A.output (A.initial s.1)).val
  let F := fun v x : Point p.d => (p.G:ℝ) * ⟪v,x⟫
  have hneg (v : Point p.d) (hv : ‖v‖ = 1) : (∫ s, F v (out s) ∂P) < 0 := by
    have ha := canonical hp hf
    have had : spec.admissible p (F v) (oracle (chance ha (F v))) := by
      refine admissible ha ⟨convex_closedBall _ _, fun x _ y _ b c _ _ _ => ?_⟩ ?_
      · simp only [F,smul_eq_mul,inner_add_right,real_inner_smul_right]
        exact le_of_eq (by ring)
      · refine lipschitzOnWith_iff_norm_sub_le.mpr (fun x _ y _ => ?_)
        change ‖(p.G:ℝ) * ⟪v,x⟫ - (p.G:ℝ) * ⟪v,y⟫‖ ≤ _
        rw [← mul_sub,← inner_sub_right,Real.norm_eq_abs,abs_mul,abs_of_nonneg p.G.coe_nonneg]
        exact mul_le_mul_of_nonneg_left (by simpa [hv] using abs_real_inner_le_norm v (x-y))
          p.G.coe_nonneg
    obtain ⟨_, u, hu, hi, hb⟩ := h (F v) _ had
    have hz : (fun s : A.Seed × (ℕ → I) =>
        (execute (oracle (chance ha (F v))) A (fun _ => 0) s.1 s.2).val) = out := by
      funext s
      unfold execute executeWithTrace
      rw [Finset.sum_const_zero]
      rfl
    change Integrable (fun s : A.Seed × (ℕ → I) =>
      F v (execute (oracle (chance ha (F v))) A (fun _ => 0) s.1 s.2).val - F v u.val) P at hi
    change (∫ s : A.Seed × (ℕ → I), F v (execute (oracle (chance ha (F v))) A
      (fun _ => 0) s.1 s.2).val - F v u.val ∂P) ≤ p.ε at hb
    simp only [show ∀ s, (execute (oracle (chance ha (F v))) A (fun _ => 0)
      s.1 s.2).val = out s from congrFun hz] at hi hb
    have hi' : Integrable (fun s => F v (out s)) P := by
      refine (hi.add (integrable_const (F v u.val))).congr (Filter.Eventually.of_forall fun s => ?_)
      exact sub_add_cancel _ _
    rw [integral_sub hi' (integrable_const _),integral_const,probReal_univ,one_smul] at hb
    have hmin : F v u.val ≤ F v (-v) :=
      hu (mem_closedBall_zero_iff.mpr (by rw [norm_neg,hv]))
    rw [show F v (-v) = -(p.G:ℝ) by simp [F,hv]] at hmin
    linarith
  let v := initialVector (fun _ : Fin p.d => true)
  have hv : ‖v‖ = 1 := initialVector_norm (NeZero.pos p.d) _
  have hu := hneg (-v) (by rwa [norm_neg])
  simp only [F,inner_neg_left,mul_neg,integral_neg] at hu
  have ht := hneg v hv
  unfold F at ht
  linarith

end LongTails.Proofs.PowerMarginLinear

namespace LongTails.Proofs.PowerMarginLower

open PowerMarginExecution PowerMarginMasked PowerMarginBudget PowerMarginLinear PowerMarginThreshold

lemma general {p : Params} (hp : parameterRange p) (hf : ∃ ψ, Transfer p ψ)
    {a b T : ℝ} (ha : a = min (p.G / 5 : ℝ) (min p.ρ ((1/(2*p.κ))^(1/p.β))/6))
    (hb : b = min p.β 1) (he : 8*p.ε ≤ a)
    (hT : T = (p.d:ℝ)^(1+b) / (p.κ * p.ε^p.β)^2)
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d)) {N : ℕ}
    (hN₀ : N ≤ ⌊T / 2^119 * min ((a/p.ε)^(4*b-2*p.β)) ((p.d:ℝ)^(1-p.β/(2*b)))⌋₊) :
    ∃ (f : Point p.d → ℝ) (O : Oracle (Ball p.d × Ball p.d) Bool),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun s : A.Seed × ((i : ℕ) → O.Seed i) => execute O A (fun _ => N) s.1 s.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  have hd : (0:ℝ) < p.d := Nat.cast_pos.mpr (NeZero.pos _)
  have hε := hp.2.2.2.2.2.2
  have hk := hp.2.2.1
  have hb' : 0 < b := by rw [hb]; exact lt_min hp.2.1.1 one_pos
  have ha' : 0 < a := by linarith
  have hu : T = baseline p p.d := by rw [baseline_eq p hd,hT,hb]
  have hn : 0 ≤ T := by rw [hT]; positivity
  let L : ℝ := 1024
  have hL : 1024 ≤ L := le_rfl
  have hL₁ : 1 ≤ L := by linarith
  obtain ⟨_,_,_,hg,hg'⟩ := exponent hp hb
  have hN : N ≤ ⌊T / 2^99 *
      max 1 (min ((a/p.ε)^(4*b-2*p.β)) ((p.d/L^(1+b))^(1-p.β/(2*b))))⌋₊ := by
    let γ := 1-p.β/(2*b)
    let v := (a/p.ε)^(4*b-2*p.β)
    have hL₂ : L^(1+b) ≤ 2^20 := by
      refine (rpow_le_rpow_of_exponent_le hL₁
        (show 1+b ≤ (↑(2:ℕ):ℝ) by push_cast; linarith [hb.le.trans (min_le_right p.β 1)])).trans ?_
      rw [rpow_natCast]
      norm_num [L]
    have hl : 1 ≤ L^(1+b) := one_le_rpow hL₁ (by positivity)
    have hl' : 0 < L^(1+b) := by linarith
    have ht : (p.d:ℝ)^γ ≤ (2:ℝ)^20 * (p.d/L^(1+b))^γ := by
      rw [show (p.d:ℝ)^γ = (L^(1+b)*(p.d/L^(1+b)))^γ by rw [mul_div_cancel₀ _ hl'.ne'],
        mul_rpow hl'.le (by positivity)]
      exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le hl hg').trans
        ((rpow_one _).le.trans hL₂)) (by positivity)
    have hh : min v ((p.d:ℝ)^γ) ≤ 2^20 * max 1 (min v ((p.d/L^(1+b))^γ)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 2^20))
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2^20)]
      exact min_le_min (le_mul_of_one_le_left (by unfold v; positivity) (by norm_num)) ht
    refine hN₀.trans (Nat.floor_mono ?_)
    refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ T / 2^119)) ?_
    dsimp only [γ,v]
    exact le_of_eq (by ring)
  rcases le_or_gt (max 1 (min ((a/p.ε)^(4*b-2*p.β)) ((p.d/L^(1+b))^(1-p.β/(2*b))))) (2^20) with h|h
  · apply linear_failure (PowerMarginBudget.range hp hf (he.trans ha.le) le_rfl) A
    refine hN.trans (Nat.floor_mono ?_)
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ T / 2^99)).trans ?_
    rw [hu,baseline] at hn ⊢
    linarith only [hn]
  · obtain ⟨h₁,h₂,_⟩ := threshold_case hd (by linarith only [hL] : 1 ≤ L) hb' hg hg' h
    have hd' : 3 ≤ p.d := by exact_mod_cast h₂
    have hm : (p.d:ℝ) ≤ 3*(↑(p.d/2):ℝ) := by exact_mod_cast (show p.d ≤ 3*(p.d/2) by omega)
    rw [hu] at hN
    obtain ⟨c,hc,hc',hn',ht'⟩ := optimize hp he hb hd
      (by exact_mod_cast (show p.d/2 ≤ p.d by omega)) hm hL₁ (by linarith)
    exact defeat (PowerMarginBudget.range hp hf (hc'.trans ha.le) hc) (n := p.d/2)
      (by omega) (by omega) A hb hL hn' (hN.trans (Nat.floor_mono ht'))

end LongTails.Proofs.PowerMarginLower

import LongTails.Proofs.RandomLogisticSigns

open LongTails.Setups.SeparableLogisticLossGDExpectation MeasureTheory OracleTemplate
open scoped ENNReal
open LongTails.Proofs.MeanLogistic
open LongTails.Proofs.SeparableLogisticRareDynamics (softplus softplus_nonneg softplus_anti neg_le_softplus)
open scoped RealInnerProductSpace
open Real

namespace LongTails.Proofs.RandomLower

noncomputable section

variable {p : Params}

def lam (p : Params) := log (2/p.ε)

lemma lam_facts (hp : spec.valid p) : 1 < lam p ∧ (p.ε ≤ 1/2048 → 8 ≤ lam p) := by
  obtain ⟨⟨_, _, ep, el, _, _⟩, _⟩ := hp
  refine ⟨?_, fun h => ?_⟩
  · rw [lam, Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ ep]
    nlinarith [Real.exp_one_lt_d9, Real.log_two_lt_d9]
  · rw [lam, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ ep]
    have e8 : exp 8 ≤ 2^12 := by
      rw [← Real.exp_log (show (0:ℝ) < 2^12 by norm_num), Real.exp_le_exp, Real.log_pow]
      push_cast
      linarith [Real.log_two_gt_d9]
    nlinarith

def rareCount (p : Params) : ℕ := min ((p.n:ℕ)/5) ⌈16*(p.n:ℝ)*p.ε/lam p⌉₊

lemma rare_bounds (hp : spec.valid p) : 1 ≤ rareCount p ∧ rareCount p ≤ (p.n:ℕ)/5 := by
  have n5 : 5 ≤ (p.n:ℕ) := hp.1.1
  have ep := hp.1.2.2.1
  have lp := (lam_facts hp).1
  refine ⟨le_min (by omega) (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'),
    min_le_left _ _⟩

def groups (hp : spec.valid p) : Groups p :=
  let n := (p.n:ℕ)
  let r := rareCount p
  let k := (n-r)/3
  have ⟨r1, r5⟩ := rare_bounds hp
  have n5 : 5 ≤ n := hp.1.1
  ⟨k, r, n-r-2*k, by omega, by omega, by omega, by omega⟩

def shape (hp : spec.valid p) : Shape p where
  G := groups hp
  mass := by
    have ⟨r1, r5⟩ := rare_bounds hp
    have n5 : 5 ≤ (p.n:ℕ) := hp.1.1
    have np : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
    change 1/8 ≤ (((p.n:ℕ)-rareCount p)/3 : ℕ)/(p.n:ℝ)
    rw [le_div_iff₀ np]
    have : (p.n:ℕ) ≤ 8*(((p.n:ℕ)-rareCount p)/3) := by omega
    have : ((p.n:ℕ):ℝ) ≤ 8*((((p.n:ℕ)-rareCount p)/3 : ℕ):ℝ) := by exact_mod_cast this
    linarith
  order := by
    have ⟨r1, r5⟩ := rare_bounds hp
    have np : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
    apply div_le_div_of_nonneg_right _ np.le
    exact_mod_cast (show ((p.n:ℕ)-rareCount p)/3 ≤
      (p.n:ℕ)-rareCount p-2*(((p.n:ℕ)-rareCount p)/3) by omega)

lemma alpha_eq (hp : spec.valid p) : (groups hp).α = (rareCount p:ℝ)/p.n := rfl

lemma rare_facts (hp : spec.valid p) :
    p.ε ≤ 16*(groups hp).α*lam p ∧ (p.ε ≤ 1/2048 → 16*p.ε ≤ (groups hp).α*lam p) ∧
      (groups hp).α * rate p ≤ 17 := by
  have n5 : 5 ≤ (p.n:ℕ) := hp.1.1
  have ep := hp.1.2.2.1
  have el := hp.1.2.2.2.1
  have ⟨l1, l8⟩ := lam_facts hp
  have np : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have lp : 0 < lam p := by linarith
  set x := 16*(p.n:ℝ)*p.ε/lam p with hx
  have xp : 0 < x := by positivity
  rw [alpha_eq]
  have hr : (rareCount p:ℝ) < x+1 :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans_lt (Nat.ceil_lt_add_one xp.le)
  refine ⟨?_, ?_, ?_⟩
  rotate_right
  · have mn : rate p ≤ (p.n:ℝ) := min_le_left _ _
    have ml : rate p*p.ε ≤ lam p := (le_div_iff₀ ep).mp (min_le_right _ _)
    have hxm : x*rate p ≤ 16*p.n := by
      rw [hx, div_mul_eq_mul_div, div_le_iff₀ lp]; nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ np]
    have rp : 0 ≤ rate p := le_min np.le (by positivity)
    nlinarith
  all_goals
    rcases min_choice ((p.n:ℕ)/5) ⌈x⌉₊ with h|h
    · have h₁ : 1/9 ≤ (rareCount p:ℝ)/p.n := by
        rw [le_div_iff₀ np]
        have e : (p.n:ℕ) ≤ 9*rareCount p := by unfold rareCount; rw [h]; omega
        have : ((p.n:ℕ):ℝ) ≤ 9*(rareCount p:ℝ) := by exact_mod_cast e
        linarith
      have e1 : p.ε < 1 := by linarith [Real.log_two_lt_d9]
      first
        | nlinarith
        | intro h'
          nlinarith
    · have e : x ≤ (rareCount p:ℝ) := by unfold rareCount; rw [h]; exact Nat.le_ceil _
      have h₁ : 16*p.ε ≤ (rareCount p:ℝ)/p.n*lam p := by
        rw [hx, div_le_iff₀ lp] at e
        rw [div_mul_eq_mul_div, le_div_iff₀ np]
        linarith
      first
        | nlinarith
        | intro _
          exact h₁

lemma tiny_time (hp : spec.valid p) {T : ℕ} (ht : T < depth p) :
    (T:ℝ)*(groups hp).α*(p.γ/p.R)^2 ≤ 1/2^60 := by
  have h := short hp ht
  have ap : 0 < (groups hp).α := by
    rw [alpha_eq]; have := (rare_bounds hp).1; have := p.n.pos; positivity
  have c := (rare_facts hp).2.2
  have dp : 0 < log 2 - p.ε := sub_pos.mpr hp.1.2.2.2.1
  have d1 : log 2 - p.ε < 1 := by linarith [Real.log_two_lt_d9, hp.1.2.2.1]
  have rp : 0 ≤ rate p := le_min (by positivity)
    (div_nonneg (zero_le_one.trans (lam_facts hp).1.le) hp.1.2.2.1.le)
  calc (T:ℝ)*(groups hp).α*(p.γ/p.R)^2 = (groups hp).α*((T:ℝ)*(p.γ/p.R)^2) := by ring
    _ ≤ (groups hp).α*((log 2-p.ε)*rate p/2^100) := mul_le_mul_of_nonneg_left h.le ap.le
    _ = (log 2-p.ε)*((groups hp).α*rate p)/2^100 := by ring
    _ ≤ 1*17/2^100 := by gcongr
    _ ≤ 1/2^60 := by norm_num

abbrev Pick (p : Params) := Fin (if p.ε < 1/2048 then 2 else 3)

def rowsOf (hp : spec.valid p) (σ : Sign) (ρ : ℝ) (i : Pick p) : Rows p :=
  if i.val = 0 then (four (shape hp) hp.2 σ ρ false).rows
  else if i.val = 1 then (four (shape hp) hp.2 σ ρ true).rows
  else (shape hp).balanced (signFrame hp.2 σ)

lemma rows_valid (hp : spec.valid p) (σ : Sign) (ρ : ℝ) (i : Pick p) :
    margin (rowsOf hp σ ρ i) = p.γ ∧ (⨆ j, ‖rowsOf hp σ ρ i j‖) = p.R := by
  have ⟨gp, ra, _⟩ := data_bounds hp
  by_cases h0 : i.val = 0
  · simp only [rowsOf, h0, ↓reduceIte]; exact (four (shape hp) hp.2 σ ρ false).valid gp ra
  by_cases h1 : i.val = 1
  · simp only [rowsOf, h1, ↓reduceIte]; exact (four (shape hp) hp.2 σ ρ true).valid gp ra
  simp only [rowsOf, h0, h1, ↓reduceIte]; exact (shape hp).balanced_valid _ hp

def sample (hp : spec.valid p) (σ : Sign) (ρ : ℝ) (i : Pick p) : Instance p :=
  ⟨rowsOf hp σ ρ i, rows_valid hp σ ρ i⟩

lemma common_hit (hp : spec.valid p) {m f : ℝ} (hm : 1/8 ≤ m) (fine : p.ε < 1/2048)
    (h : m * softplus f ≤ p.ε) : lam p / 2 ≤ f := by
  by_contra! lt
  have ep := hp.1.2.2.1
  set y := exp (-(lam p/2)) with hy
  have yp : 0 < y := exp_pos _
  have y2 : y^2 = p.ε/2 := by
    rw [hy, ← Real.exp_nat_mul, show ((2:ℕ):ℝ) * -(lam p/2) = -lam p by push_cast; ring, lam,
      ← Real.log_inv, inv_div, Real.exp_log (by positivity)]
  have y1 : y ≤ 1 := by nlinarith
  have lg : y/2 ≤ log (1+y) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have e := Real.exp_bound_div_one_sub_of_interval (x := y/2) (by positivity) (by linarith)
    refine e.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have sp : log (1+y) ≤ softplus f := softplus_anti lt.le
  have : y/16 ≤ p.ε := by nlinarith
  nlinarith

lemma huge (hp : spec.valid p) {T : ℕ} (ht : T < depth p) (s : Seed p) (σ : Sign)
    (good : Good (signFrame hp.2 σ) s.2) (ρ : ℝ)
    (hit : ∀ i, s ∉ failure (rowsOf hp σ ρ i) T) : 2^40 * lam p < s.1.val * p.R^2 := by
  by_contra! small
  have ⟨gp, ra, rp, _⟩ := data_bounds hp
  have ep := hp.1.2.2.1
  have el := hp.1.2.2.2.1
  have ⟨l1, l8⟩ := lam_facts hp
  have hη : 0 < s.1.val := s.1.property
  set B := s.1.val*p.R^2 with hB
  have bp : 0 < B := by positivity
  by_cases fine : p.ε < 1/2048
  · let D := four (shape hp) hp.2 σ ρ false
    have h0 := hit ⟨0, by split <;> norm_num⟩
    have e : rowsOf hp σ ρ ⟨0, by split <;> norm_num⟩ = D.rows := by simp [rowsOf, D]
    rw [e] at h0
    obtain ⟨j, hj, hl⟩ := (hit_iff D.rows s.1.val T s.2).mp h0
    set v := (step D.rows s.1.val)^[j] s.2
    have ⟨a, c, r⟩ := D.needed hl
    have fa := common_hit hp D.mass fine a
    have fc := common_hit hp D.mass fine c
    have ⟨_, r16, _⟩ := rare_facts hp
    have ap : 0 < D.G.α := D.freq.2.2.2
    have hr : -⟪v, D.rare⟫ ≤ lam p/16 := by
      have := r16 fine.le
      change 16*p.ε ≤ D.G.α * lam p at this
      nlinarith
    obtain ⟨sa, sc, sr, -⟩ := D.scores B v bp
    have pr := (D.progress rp bp hB s.2 j).1
    have ⟨x0, z0⟩ := axes D good gp bp
    have tm : (j:ℝ)*D.G.α*(p.γ/p.R)^2 ≤ 1/2^60 :=
      tiny_time hp (lt_of_le_of_lt hj ht)
    have q1 := mul_le_mul_of_nonneg_left pr bp.le
    have q2 := mul_le_mul small tm (by positivity) (by positivity)
    nlinarith
  · have i2 : 2 < (if p.ε < 1/2048 then 2 else 3) := by rw [ite_eq_right_iff.mpr (fun h => absurd h fine)]; norm_num
    have h2 := hit ⟨2, i2⟩
    have e : rowsOf hp σ ρ ⟨2, i2⟩ = (shape hp).balanced (signFrame hp.2 σ) := by simp [rowsOf]
    rw [e] at h2
    simp only [MeanLogistic.failure, miss, Set.mem_ofPred_eq, not_lt] at h2
    have pb := (shape hp).pair_bound (signFrame hp.2 σ) s.2 s.1.val hη gp T
    have x0 := good.hx
    have hs := short hp ht
    have lam9 : lam p ≤ 9 := by
      have : lam p ≤ log (2^12) := by
        unfold lam
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ ep]; push Not at fine; nlinarith
      rw [Real.log_pow] at this
      push_cast at this
      linarith [Real.log_two_lt_d9]
    have rl : rate p ≤ 2048 * lam p := by
      push Not at fine
      have := min_le_right (p.n:ℝ) (lam p/p.ε)
      unfold rate
      refine this.trans ?_
      rw [div_le_iff₀ ep]; nlinarith
    have dp : 0 < log 2 - p.ε := by linarith
    have rp' : 0 ≤ rate p := le_min (by positivity) (div_nonneg (zero_le_one.trans l1.le) ep.le)
    have key : 2*(log 2 - p.ε) ≤ T*(p.γ/p.R)^2 * B := by
      have e : (T:ℝ)*(p.γ/p.R)^2*B = T*s.1.val*p.γ^2 := by rw [hB]; field_simp
      have := mul_nonpos_of_nonneg_of_nonpos gp.le x0
      rw [e]; nlinarith
    have q1 := mul_lt_mul_of_pos_right hs bp
    have q2 := mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ (log 2 - p.ε)*rate p/2^100)
    have q3 : rate p * lam p ≤ 2048*81 := by nlinarith
    nlinarith

lemma near_hit (hp : spec.valid p) (D : Family p) (hD : D.G = groups hp) {B : ℝ}
    (big : 2^40*lam p < B) {v : Point p} (hit : loss D.rows v ≤ p.ε) : D.Near B v := by
  have ⟨a, c, r⟩ := D.needed hit
  have ep := hp.1.2.2.1
  have el : p.ε < 1 := by linarith [hp.1.2.2.2.1, Real.log_two_lt_d9]
  have l1 := (lam_facts hp).1
  have r16 := (rare_facts hp).1
  rw [← hD] at r16
  have ap : 0 < D.G.α := D.freq.2.2.2
  have m8 := D.mass
  have common (f : ℝ) (h : D.G.m * softplus f ≤ p.ε) : -B/2^29 ≤ f := by
    have := neg_le_softplus f
    have := softplus_nonneg f
    nlinarith
  refine ⟨common _ a, common _ c, ?_⟩
  nlinarith

lemma loss_cont : Continuous (fun z : Rows p × Point p => loss z.1 z.2) := by
  unfold loss; fun_prop (disch := intros; positivity)

lemma grad_cont : Continuous (fun z : Rows p × Point p => gradient z.1 z.2) := by
  unfold gradient; fun_prop

lemma stop_meas :
    Measurable (fun z : (Rows p × Seed p) × Point p => stopped z.1.1 z.1.2.1.val z.2) := by
  have m : Measurable (fun z : (Rows p × Seed p) × Point p => (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have l := (loss_cont (p := p)).measurable.comp m
  have g := (grad_cont (p := p)).measurable.comp m
  unfold stopped step
  exact Measurable.ite (measurableSet_le l measurable_const) measurable_snd
    (measurable_snd.sub ((measurable_subtype_coe.comp
      (measurable_fst.comp (measurable_snd.comp measurable_fst))).smul g))

lemma joint_risk (K : ℕ) : Measurable (fun z : Rows p × Seed p => risk z.1 K z.2) := by
  have s (k : ℕ) : Measurable (fun z : Rows p × Seed p => (stopped z.1 z.2.1.val)^[k] z.2.2) := by
    induction k with
    | zero => exact measurable_snd.comp measurable_snd
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact stop_meas.comp (f := fun z : Rows p × Seed p =>
        (z, (stopped z.1 z.2.1.val)^[k] z.2.2)) (measurable_id.prodMk ih)
  unfold risk
  exact (loss_cont (p := p)).measurable.comp (f := fun z : Rows p × Seed p =>
    (z.1, (stopped z.1 z.2.1.val)^[K] z.2.2)) (measurable_fst.prodMk (s K))

lemma rows_cont (hp : spec.valid p) (σ : Sign) (i : Pick p) :
    Continuous (fun ρ => rowsOf hp σ ρ i) := by
  by_cases h0 : i.val = 0
  · simp only [rowsOf, h0, ↓reduceIte]; exact four_cont (shape hp) hp.2 σ false
  by_cases h1 : i.val = 1
  · simp only [rowsOf, h1, ↓reduceIte]; exact four_cont (shape hp) hp.2 σ true
  simp only [rowsOf, h0, h1, ↓reduceIte]; exact continuous_const

def Fails (hp : spec.valid p) (T : ℕ) (σ : Sign) (i : Pick p) : Set (Seed p × ℝ) :=
  {z | z.1 ∈ failure (rowsOf hp σ z.2 i) T}

lemma fails_meas (hp : spec.valid p) (T : ℕ) (σ : Sign) (i : Pick p) :
    MeasurableSet (Fails hp T σ i) :=
  measurableSet_lt measurable_const ((joint_risk T).comp
    (((rows_cont hp σ i).measurable.comp measurable_snd).prodMk measurable_fst))

lemma all_hit (hp : spec.valid p) {T : ℕ} (ht : T < depth p) (s : Seed p) (σ : Sign)
    (good : Good (signFrame hp.2 σ) s.2) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (1:ℝ) 2)
    (hit : ∀ i, s ∉ failure (rowsOf hp σ ρ i) T) : ρ ∈ window (shape hp) hp.2 s σ := by
  have ⟨gp, ra, rp, _⟩ := data_bounds hp
  have l1 := (lam_facts hp).1
  have big := huge hp ht s σ good ρ hit
  set B := s.1.val*p.R^2 with hB
  have bp : 0 < B := by linarith
  have hc : ∀ c : Bool, s ∉ failure (four (shape hp) hp.2 σ ρ c).rows T := by
    intro c
    cases c
    · simpa [rowsOf] using hit ⟨0, by split <;> norm_num⟩
    · simpa [rowsOf] using hit ⟨1, by split <;> norm_num⟩
  refine in_window (shape hp) hp.2 rp s σ hρ (positive (shape hp) hp.2 gp ra s σ good ρ
    (by linarith) (tiny_time hp ht) fun c => ?_)
  obtain ⟨t, ht', hl⟩ := (hit_iff _ s.1.val T s.2).mp (hc c)
  refine ⟨t, Nat.pos_of_ne_zero fun e => ?_, ht', near_hit hp _ rfl big hl⟩
  subst e
  have ⟨x0, z0⟩ := axes (four (shape hp) hp.2 σ ρ c) good gp bp
  have y0 : 0 ≤ (four (shape hp) hp.2 σ ρ c).Y B s.2 :=
    div_nonneg (mul_nonneg rp.le good.hy) (by
      have := (four (shape hp) hp.2 σ ρ c).freq.1
      have := (slope_range ρ).1
      change 0 ≤ B*(groups hp).m*slope ρ
      positivity)
  have u0 : (four (shape hp) hp.2 σ ρ c).U B s.2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.sqrt_nonneg _) rp.le) good.hu) bp.le
  have := (four (shape hp) hp.2 σ ρ c).initial bp x0 z0 y0 u0
  simp only [Function.iterate_zero, id] at hl
  linarith [hp.1.2.2.2.1]

lemma hard {δ : ℝ} (hp : spec.valid p) (hδ : 0 < δ ∧ δ < 1/1024) {T : ℕ} (ht : T < depth p)
    (μ : ProbabilityMeasure (Seed p)) :
    ∃ I : Instance p, ENNReal.ofReal δ ≤ (μ : Measure _) (failure I.val T) := by
  have ⟨_, _, rp, _⟩ := data_bounds hp
  obtain ⟨σ, i, ρ, h⟩ := average (μ : Measure (Seed p)) (Fails hp T) (fails_meas hp T)
    (by rw [Fintype.card_fin]; split <;> norm_num) (window (shape hp) hp.2)
    (window_meas (shape hp) hp.2) (window_small (shape hp) hp.2)
    (fun s σ => Good (signFrame hp.2 σ) s.2) (fun s => three_good hp.2 s.2)
    (fun s σ good ρ hρ hw => by
      by_contra! h
      exact hw (all_hit hp ht s σ good hρ h))
  exact ⟨sample hp σ ρ i, (ENNReal.ofReal_le_ofReal (by linarith [hδ.2])).trans h⟩

lemma probability_lower (hp : spec.valid p) {δ : ℝ} (hδ : 0 < δ ∧ δ < 1/1024)
    (μ : ProbabilityMeasure (Seed p)) (b : Fin 1 → ℕ)
    (hb : b 0 < depth p) :
    ∃ (I : Instance p) (O : Oracle (Point p) (Point p × Bool)),
      spec.admissible p I O ∧
      let A := gd p μ
      let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
      ¬ ((A.law : Measure _).prod (O.law : Measure _)) {ω | p.ε < loss I.val (out ω)} <
        ENNReal.ofReal δ := by
  obtain ⟨I, hi⟩ := hard hp hδ hb μ
  let O : Oracle (Point p) (Point p × Bool) := { answer := fun _ q _ => answer I.val q.2 }
  have ho : spec.admissible p I O := fun _ _ _ => rfl
  exact ⟨I, O, ho, fun h => hi.not_gt ((failure_run δ I μ O ho b).mp h)⟩

end

end LongTails.Proofs.RandomLower

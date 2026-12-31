import LongTails.Setups.TunedSeparatorGDHighProbability
import LongTails.Proofs.RandomLogisticSigns
import LongTails.Proofs.Execution

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace
open Real

namespace LongTails.Proofs.MeanLogistic.Family

open LongTails.Setups.SeparableLogisticLossGDExpectation

noncomputable section

lemma sigmoid_quarter : 1/4 ≤ sigmoid (-1) := by
  rw [sigmoid_def, neg_neg]
  have := exp_one_lt_d9
  rw [le_inv_comm₀ (by norm_num) (by positivity)]
  linarith

variable {p : Params} (D : Family p) {η B : ℝ}

lemma positive {v : Point p}
    (h : ∀ i, 0 < ⟪v, D.rows i⟫) : 0 < ⟪v,D.A⟫ ∧ 0 < ⟪v,D.C⟫ ∧ 0 < ⟪v,D.rare⟫ := by
  refine ⟨?_,?_,?_⟩
  · simpa [rows, Groups.rows] using h (D.G.idx (.inl ⟨0,D.G.kp⟩))
  · simpa [rows, Groups.rows] using h (D.G.idx (.inr (.inl ⟨0,D.G.kp⟩)))
  · simpa [rows, Groups.rows] using h (D.G.idx (.inr (.inr (.inl ⟨0,D.G.rp⟩))))

lemma near_of {v : Point p}
    (bp : 0 < B) (h : ∀ i, 0 < ⟪v, D.rows i⟫) : D.Near B v := by
  have ⟨a,c,r⟩ := D.positive h
  exact ⟨by linarith, by linarith, by linarith⟩

lemma climb (rp : 0 < p.R) (bp : 0 < B) (eq : B = η*p.R^2)
    {w : Point p} (hw : 2*B*D.X B w ≤ 1) :
    D.X B w + (p.γ/p.R)^2*(D.G.m/2 - D.G.α) ≤ D.X B (step D.rows η w) := by
  have ⟨hm,_,hb,hr⟩ := D.freq
  have sc := D.scores B w bp
  have pq : 1/4 ≤ D.P w + D.Q w := by
    have hp := sigmoid_nonneg (-⟪w,D.A⟫)
    have hq := sigmoid_nonneg (-⟪w,D.C⟫)
    unfold P Q
    rcases le_total ⟪w,D.A⟫ 1 with h|h
    · linarith [sigmoid_quarter.trans (sigmoid_monotone (neg_le_neg h))]
    · have h' : ⟪w,D.C⟫ ≤ 1 := by rw [sc.1] at h; rw [sc.2.1]; linarith
      linarith [sigmoid_quarter.trans (sigmoid_monotone (neg_le_neg h'))]
  rw [D.moveX rp bp eq]
  have h1 := mul_le_mul_of_nonneg_left (show D.W w ≤ 1 from sigmoid_le_one _) hr.le
  have h2 := mul_nonneg hb.le (show 0 ≤ D.V w from sigmoid_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left pq hm.le
  have key : D.G.m/2 - D.G.α ≤ 2*D.G.m*(D.P w + D.Q w) - D.G.α*D.W w + 2*D.G.β*D.V w := by
    linarith
  linarith [mul_le_mul_of_nonneg_left key (sq_nonneg (p.γ/p.R))]

lemma slow_rare (rp : 0 < p.R) (bp : 0 < B) (eq : B = η*p.R^2)
    {w : Point p}
    (hx : D.X B w ≤ 0) (hz : D.Z B w ≤ D.X B w) (hα : 8*D.G.α ≤ D.G.m) (t : ℕ)
    (time : 8*B*(t*D.G.α*(p.γ/p.R)^2) ≤ 1) :
    ⟪(step D.rows η)^[t] w, D.rare⟫ ≤ 0 := by
  by_contra! pos
  have ⟨hm,_,hb,hr⟩ := D.freq
  have gg := sq_nonneg (p.γ/p.R)
  have ag := mul_nonneg hr.le gg
  rw [(D.scores B _ bp).2.2.1] at pos
  have xz : D.X B ((step D.rows η)^[t] w) < D.Z B ((step D.rows η)^[t] w) := by
    nlinarith
  have pr := D.progress rp bp eq w t
  have below (j : ℕ) (hj : j ≤ t) : 2*B*D.X B ((step D.rows η)^[j] w) ≤ 1 := by
    have h := (D.progress rp bp eq ((step D.rows η)^[j] w) (t-j)).2.1
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj] at h
    have tj : ((t-j:ℕ):ℝ) ≤ t := by exact_mod_cast Nat.sub_le t j
    have e := mul_le_mul_of_nonneg_right tj ag
    have hX : D.X B ((step D.rows η)^[j] w) ≤ 4*(t*D.G.α*(p.γ/p.R)^2) := by
      linarith [pr.1, pr.2.1]
    linarith [mul_le_mul_of_nonneg_left hX bp.le]
  have grow (j : ℕ) (hj : j ≤ t) :
      D.X B w + j*((p.γ/p.R)^2*(D.G.m/2 - D.G.α)) ≤ D.X B ((step D.rows η)^[j] w) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have h := D.climb rp bp eq (below j (by omega))
      push_cast
      linarith [ih (by omega)]
  have h := grow t le_rfl
  have tz : 0 ≤ (t:ℝ)*((p.γ/p.R)^2*(D.G.m/2 - 4*D.G.α)) :=
    mul_nonneg (Nat.cast_nonneg t) (mul_nonneg gg (by linarith))
  linarith [pr.1]

end

end LongTails.Proofs.MeanLogistic.Family

open LongTails.Setups.TunedSeparatorGDHighProbability
open LongTails.Proofs.MeanLogistic

namespace LongTails.Proofs.TunedSeparatorRandom

noncomputable section

def base (p : Params) : LongTails.Setups.SeparableLogisticLossGDExpectation.Params :=
  ⟨p.n, p.d, p.R, p.γ, 0⟩

variable {p : Params}

def groups (hn : 25 ≤ (p.n:ℕ)) : Groups (base p) :=
  ⟨((p.n:ℕ)-1)/3, 1, (p.n:ℕ)-1-2*(((p.n:ℕ)-1)/3), by omega, one_pos, by omega,
    show _ = (p.n:ℕ) by omega⟩

lemma groups_bounds (hn : 25 ≤ (p.n:ℕ)) :
    1/8 ≤ (groups hn).m ∧ (groups hn).m ≤ (groups hn).β ∧ (groups hn).α = 1/p.n ∧
      8*(groups hn).α ≤ (groups hn).m := by
  have np : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have k8 : (p.n:ℕ) ≤ 8*(((p.n:ℕ)-1)/3) := by omega
  have kl : ((p.n:ℕ)-1)/3 ≤ (p.n:ℕ)-1-2*(((p.n:ℕ)-1)/3) := by omega
  have k1 : 8 ≤ ((p.n:ℕ)-1)/3 := by omega
  simp only [Groups.m, Groups.α, Groups.β, groups, base]
  refine ⟨?_, div_le_div_of_nonneg_right (by exact_mod_cast kl) np.le, by norm_num, ?_⟩
  · rw [le_div_iff₀ np]
    have : ((p.n:ℕ):ℝ) ≤ 8*((((p.n:ℕ)-1)/3 : ℕ):ℝ) := by exact_mod_cast k8
    linarith
  · have e : 8*(((1:ℕ):ℝ)/p.n) = 8/p.n := by push_cast; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by exact_mod_cast k1) np.le

def shape (hn : 25 ≤ (p.n:ℕ)) : Shape (base p) :=
  ⟨groups hn, (groups_bounds hn).1, (groups_bounds hn).2.1⟩

def halt (x : Data p) (η : ℝ) (w : Point p) : Point p := by
  classical
  exact if Separates x w then w else w - η • gradient x w

open Classical in
lemma halt_eq (x : Data p) (η : ℝ) (w : Point p) :
    halt x η w = if Separates x w then w else w - η • gradient x w := rfl

def failure (x : Data p) (K : ℕ) : Set (Seed p) :=
  {s | ¬ Separates x ((halt x s.1.val)^[K] s.2)}

lemma separates_measurable (x : Data p) : MeasurableSet {w : Point p | Separates x w} := by
  have e : {w : Point p | Separates x w} = ⋂ i, {w | 0 < ⟪w, x i⟫} := by
    ext; simp [Separates]
  rw [e]
  exact MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (continuous_id.inner continuous_const).measurable

lemma failure_measurable (x : Data p) (K : ℕ) : MeasurableSet (failure x K) := by
  classical
  have g : Continuous (gradient x) := by unfold gradient; fun_prop
  have s (k : ℕ) : Measurable (fun z : Seed p => (halt x z.1.val)^[k] z.2) := by
    induction k with
    | zero => exact measurable_snd
    | succ k ih =>
      simp only [Function.iterate_succ_apply', halt_eq]
      exact Measurable.ite (ih (separates_measurable x)) ih
        (ih.sub ((measurable_subtype_coe.comp measurable_fst).smul (g.measurable.comp ih)))
  exact (s K (separates_measurable x)).compl

def advance (x : Data p) (η : ℝ) (w : Point p) : Point p := w - η • gradient x w

lemma halt_of (x : Data p) (η : ℝ) (w : Point p) (K : ℕ)
    (h : ∀ t ≤ K, ¬ Separates x ((advance x η)^[t] w)) :
    ¬ Separates x ((halt x η)^[K] w) := by
  have eq (j : ℕ) (hj : j ≤ K) : (halt x η)^[j] w = (advance x η)^[j] w := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), halt_eq,
        ite_eq_right (h j (by omega))]
      rfl
  rw [eq K le_rfl]
  exact h K le_rfl

lemma run (x : Instance p) (P : ProbabilityMeasure (Seed p))
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p x O)
    (b : Fin 1 → ℕ) :
    ∀ (s : Seed p) (ξ : (k : ℕ) → O.Seed k),
      execute O (gd p P) b s ξ = (halt x.val s.1.val)^[b 0] s.2 := by
  classical
  let F := fun s : Seed p => (s.1, if (answer x.val s.2).2 then s.2 else
    s.2 - s.1.val • (answer x.val s.2).1)
  have it (s : Seed p) (k : ℕ) : F^[k] s = (s.1, (halt x.val s.1.val)^[k] s.2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp [F, answer, halt]
  intro s ξ
  have eb : b = fun _ => b 0 := by funext i; rw [Subsingleton.elim i 0]
  rw [eb]
  refine (execute_eq_of_answer_eq O (answer x.val) (fun h q ω => hO h (0,q) ω) (gd p P) (b 0) s ξ).trans ?_
  refine (execute_iterate (answer x.val) (gd p P) (b 0) s).trans ?_
  exact congrArg Prod.snd (it s (b 0))

lemma failure_run (I : Instance p) (P : ProbabilityMeasure (Seed p))
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p I O)
    (b : Fin 1 → ℕ) :
    let A := gd p P
    let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
    ((A.law : Measure _).prod (O.law : Measure _)) {ω | ¬ Separates I.val (out ω)} =
      (P : Measure (Seed p)) (failure I.val (b 0)) := by
  have es : {s : Seed p × ((k : ℕ) → O.Seed k) |
      ¬ Separates I.val (execute O (gd p P) b s.1 s.2)} =
      failure I.val (b 0) ×ˢ Set.univ := by ext; simp [run I P O hO b, failure]
  change ((P : Measure (Seed p)).prod (O.law : Measure ((k : ℕ) → O.Seed k)))
    {s | ¬ Separates I.val (execute O (gd p P) b s.1 s.2)} = _
  rw [es, Measure.prod_prod, measure_univ, mul_one]

def horizon (p : Params) := ⌈p.n * (p.R/p.γ)^2 / 2^60⌉₊

variable (hp : spec.valid p)

include hp in
lemma time {T : ℕ} (ht : T < horizon p) {t : ℕ} (hT : t ≤ T) :
    (t:ℝ)*(groups hp.2.1).α*(p.γ/p.R)^2 ≤ 1/2^60 := by
  have gp := hp.2.2.1
  have rp : 0 < p.R := by linarith [hp.2.2.2.1]
  have np : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have h := Nat.lt_ceil.mp (lt_of_le_of_lt hT ht)
  rw [(groups_bounds hp.2.1).2.2.1]
  have e : (t:ℝ)*(1/p.n)*(p.γ/p.R)^2 = t / (p.n*(p.R/p.γ)^2) := by
    field_simp
  rw [e, div_le_iff₀ (mul_pos np (pow_pos (div_pos rp gp) 2))]
  linarith

abbrev Trip (p : Params) := ((Fin p.n → Point p) × Seed p) × Point p

lemma sep_meas : MeasurableSet {z : (Fin p.n → Point p) × Point p | Separates (p := p) z.1 z.2} := by
  have e : {z : (Fin p.n → Point p) × Point p | Separates (p := p) z.1 z.2} =
      ⋂ i, {z : (Fin p.n → Point p) × Point p | 0 < ⟪z.2, z.1 i⟫} := by
    ext; simp [Separates]
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    (by fun_prop : Continuous fun z : (Fin p.n → Point p) × Point p => ⟪z.2, z.1 i⟫).measurable

lemma trip_sep : MeasurableSet {z : Trip p | Separates (p := p) z.1.1 z.2} := by
  have e : {z : Trip p | Separates (p := p) z.1.1 z.2} =
      ⋂ i, {z : Trip p | 0 < ⟪z.2, z.1.1 i⟫} := by
    ext; simp [Separates]
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    (by fun_prop : Continuous fun z : Trip p => ⟪z.2, z.1.1 i⟫).measurable

open Classical in
lemma halt_fun : (fun z : Trip p => halt (p := p) z.1.1 z.1.2.1.val z.2) =
    fun z => if Separates (p := p) z.1.1 z.2 then z.2 else
      z.2 - z.1.2.1.val • gradient (p := p) z.1.1 z.2 :=
  funext fun _ => halt_eq _ _ _

lemma grad_meas : Measurable (fun z : Trip p => gradient (p := p) z.1.1 z.2) := by
  have g : Continuous (fun z : (Fin p.n → Point p) × Point p => gradient (p := p) z.1 z.2) := by
    unfold gradient; fun_prop
  exact g.measurable.comp (f := fun z : Trip p => (z.1.1, z.2))
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

lemma eta_meas : Measurable (fun z : Trip p => z.1.2.1.val) :=
  measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))

open Classical in
lemma halt_meas : Measurable (fun z : Trip p => halt (p := p) z.1.1 z.1.2.1.val z.2) := by
  rw [halt_fun]
  exact Measurable.ite trip_sep measurable_snd (measurable_snd.sub (eta_meas.smul grad_meas))

lemma joint_fail (K : ℕ) :
    MeasurableSet {z : (Fin p.n → Point p) × Seed p | z.2 ∈ failure z.1 K} := by
  have s (k : ℕ) : Measurable
      (fun z : (Fin p.n → Point p) × Seed p => (halt z.1 z.2.1.val)^[k] z.2.2) := by
    induction k with
    | zero => exact measurable_snd.comp measurable_snd
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact halt_meas.comp (f := fun z : (Fin p.n → Point p) × Seed p =>
        (z, (halt z.1 z.2.1.val)^[k] z.2.2)) (measurable_id.prodMk ih)
  exact (MeasurableSet.preimage sep_meas (measurable_fst.prodMk (s K))).compl

lemma separated {x : Data p} {η : ℝ} {w : Point p} {K : ℕ} (h : ¬ ¬ Separates x ((halt x η)^[K] w)) :
    ∃ t ≤ K, Separates x ((advance x η)^[t] w) := by
  by_contra! h'
  exact h (halt_of x η w K h')

def sample (σ : RandomLower.Sign) (ρ : ℝ) (c : Bool) : Instance p :=
  ⟨(RandomLower.four (shape hp.2.1) hp.1 σ ρ c).rows,
    (RandomLower.four (shape hp.2.1) hp.1 σ ρ c).valid hp.2.2.1 hp.2.2.2.1⟩

def Fails (T : ℕ) (σ : RandomLower.Sign) (c : Bool) : Set (Seed p × ℝ) :=
  (fun z : Seed p × ℝ => (((RandomLower.four (shape hp.2.1) hp.1 σ z.2 c).rows : Data p), z.1)) ⁻¹'
    {z : (Fin p.n → Point p) × Seed p | z.2 ∈ failure z.1 T}

lemma fails_meas (T : ℕ) (σ : RandomLower.Sign) (c : Bool) : MeasurableSet (Fails hp T σ c) :=
  (joint_fail T).preimage
    (((RandomLower.four_cont (shape hp.2.1) hp.1 σ c).measurable.comp measurable_snd).prodMk
      measurable_fst)

lemma all_sep {T : ℕ} (ht : T < horizon p) (s : Seed p) (σ : RandomLower.Sign)
    (good : Good (RandomLower.signFrame (p := base p) hp.1 σ) s.2) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (1:ℝ) 2)
    (hit : ∀ c, s ∉ failure (RandomLower.four (shape hp.2.1) hp.1 σ ρ c).rows T) :
    ρ ∈ RandomLower.window (shape hp.2.1) hp.1 s σ := by
  have gp : 0 < p.γ := hp.2.2.1
  have ra : 8*p.γ ≤ p.R := hp.2.2.2.1
  have rp : 0 < p.R := by linarith
  have h8 := (groups_bounds hp.2.1).2.2.2
  set B := s.1.val*p.R^2 with hB
  have bp : 0 < B := mul_pos s.1.property (by positivity)
  have sep (c : Bool) := separated (hit c)
  have slow (c : Bool) {t : ℕ} (ht' : t ≤ T)
      (hs : Separates (RandomLower.four (shape hp.2.1) hp.1 σ ρ c).rows
        ((advance (RandomLower.four (shape hp.2.1) hp.1 σ ρ c).rows s.1.val)^[t] s.2)) :
      1 < 8*B*((t:ℝ)*(groups hp.2.1).α*(p.γ/p.R)^2) := by
    let D := RandomLower.four (shape hp.2.1) hp.1 σ ρ c
    have r : 0 < ⟪(step D.rows s.1.val)^[t] s.2, D.rare⟫ := (D.positive hs).2.2
    have ⟨hx, hz⟩ := RandomLower.axes D good gp bp
    by_contra! h
    exact (D.slow_rare rp bp hB hx hz h8 t h).not_gt r
  obtain ⟨t0, h0, s0⟩ := sep false
  have big : 2^40 ≤ B := by
    by_contra! h
    have := slow false h0 s0
    have := time hp ht h0
    have ap : 0 ≤ (groups hp.2.1).α := by rw [(groups_bounds hp.2.1).2.2.1]; positivity
    have : 0 ≤ (t0:ℝ)*(groups hp.2.1).α*(p.γ/p.R)^2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ap) (sq_nonneg _)
    nlinarith
  refine RandomLower.in_window (shape hp.2.1) hp.1 rp s σ hρ (RandomLower.positive (shape hp.2.1)
    hp.1 gp ra s σ good ρ big (time hp ht le_rfl) fun c => ?_)
  obtain ⟨t, ht', hs⟩ := sep c
  refine ⟨t, Nat.pos_of_ne_zero fun e => ?_, ht', (RandomLower.four (shape hp.2.1) hp.1 σ ρ c).near_of bp hs⟩
  subst e
  have := slow c ht' hs
  norm_num at this

include hp in
lemma hard {T : ℕ} (ht : T < horizon p) (μ : ProbabilityMeasure (Seed p)) :
    ∃ I : Instance p, ENNReal.ofReal p.δ ≤ (μ : Measure _) (failure I.val T) := by
  obtain ⟨σ, c, ρ, h⟩ := RandomLower.average (μ : Measure (Seed p)) (Fails hp T) (fails_meas hp T)
    (by simp) (RandomLower.window (shape hp.2.1) hp.1) (RandomLower.window_meas (shape hp.2.1) hp.1)
    (RandomLower.window_small (shape hp.2.1) hp.1)
    (fun s σ => Good (RandomLower.signFrame (p := base p) hp.1 σ) s.2)
    (fun s => RandomLower.three_good (p := base p) hp.1 s.2)
    (fun s σ good ρ hρ hw => by
      by_contra! h
      exact hw (all_sep hp ht s σ good hρ h))
  exact ⟨sample hp σ ρ c, (ENNReal.ofReal_le_ofReal (by linarith [hp.2.2.2.2.2])).trans h⟩

include hp in
lemma lower (μ : ProbabilityMeasure (Seed p)) (b : Fin 1 → ℕ) (hb : b 0 < horizon p) :
    ∃ (I : Instance p) (O : Oracle (Point p) (Point p × Bool)),
      spec.admissible p I O ∧
      let A := gd p μ
      let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
      ¬ ((A.law : Measure _).prod (O.law : Measure _)) {ω | ¬ Separates I.val (out ω)} <
        ENNReal.ofReal p.δ := by
  obtain ⟨I,hi⟩ := hard hp hb μ
  let O : Oracle (Point p) (Point p × Bool) := { answer := fun _ q _ => answer I.val q.2 }
  have ho : spec.admissible p I O := fun _ _ _ => rfl
  refine ⟨I,O,ho,?_⟩
  intro A out
  exact fun h => hi.not_gt ((failure_run I μ O ho b).symm.trans_lt h)

end

end LongTails.Proofs.TunedSeparatorRandom

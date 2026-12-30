import LongTails.Setups.TunedSeparatorGDHighProbability
import LongTails.Proofs.MeanLogisticList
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

lemma signs {w : Point p}
    (o : Oriented D.f w) (gp : 0 < p.γ) (bp : 0 < B) :
    D.X B w ≤ 0 ∧ D.Z B w ≤ D.X B w := by
  refine ⟨div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos gp.le o.hx) bp.le,
    div_le_div_of_nonneg_right ?_ bp.le⟩
  have h : 1 ≤ √3 := by norm_num
  linarith only [mul_le_mul_of_nonpos_right h (mul_nonpos_of_nonneg_of_nonpos gp.le
    (o.hz.trans o.hx)),mul_le_mul_of_nonneg_left o.hz gp.le]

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

def sample (i : Test (size (base p))) : Instance p :=
  let f := frame (p := base p) hp.1 i.1
  have gp : 0 < p.γ := hp.2.2.1
  have ra : 8*p.γ ≤ p.R := hp.2.2.2.1
  match i.2 with
  | .inl (_, j) => ⟨((shape hp.2.1).pair f false j).rows, ((shape hp.2.1).pair f false j).valid gp ra⟩
  | .inr j => ⟨((shape hp.2.1).pair f true j).rows, ((shape hp.2.1).pair f true j).valid gp ra⟩

lemma misses {T : ℕ} (ht : T < horizon p) (s : Seed p) :
    ∃ F : Fin (size (base p)) → Test (size (base p)), Function.Injective F ∧
      ∀ i, s ∈ failure (sample hp (F i)).val T := by
  classical
  have gp : 0 < p.γ := hp.2.2.1
  have ra : 8*p.γ ≤ p.R := hp.2.2.2.1
  have rp : 0 < p.R := by linarith
  let S := shape hp.2.1
  have h8 := (groups_bounds hp.2.1).2.2.2
  let w : LongTails.Setups.SeparableLogisticLossGDExpectation.Point (base p) := s.2
  obtain ⟨a,o⟩ := orient (p := base p) hp.1 w
  let f := frame (p := base p) hp.1 a
  let η := s.1.val
  let B := η*p.R^2
  have bp : 0 < B := mul_pos s.1.property (by positivity)
  have tm {t : ℕ} (h : t ≤ T) : (t:ℝ)*S.G.α*(p.γ/p.R)^2 ≤ 1/2^60 := time hp ht h
  have slow (D : Family (base p)) (hf : D.f = f) (hg : D.G = S.G) {t : ℕ} (ht' : t ≤ T)
      (small : 8*B*((t:ℝ)*S.G.α*(p.γ/p.R)^2) ≤ 1) : ⟪(step D.rows η)^[t] w, D.rare⟫ ≤ 0 := by
    have ⟨hx,hz⟩ := D.signs (w := w) (by rw [hf]; exact o) gp bp
    exact D.slow_rare rp bp rfl hx hz (by rw [hg]; exact h8) t (by rw [hg]; exact small)
  have fails (D : Family (base p)) (hf : D.f = f) (hg : D.G = S.G)
      (h : ∀ t, 0 < t → t ≤ T → ¬ D.Near B ((step D.rows η)^[t] w)) :
      s ∈ failure D.rows T := by
    show ¬ Separates D.rows ((halt D.rows s.1.val)^[T] s.2)
    refine halt_of _ _ _ _ fun t ht' hsep => ?_
    have r : 0 < ⟪(step D.rows η)^[t] w, D.rare⟫ := (D.positive hsep).2.2
    rcases Nat.eq_zero_or_pos t with rfl|pt
    · exact (slow D hf hg ht' (by simp)).not_gt r
    · exact h t pt ht' (D.near_of bp hsep)
  by_cases big : 2^40 ≤ B
  swap
  · refine ⟨fun i => (a, .inl (false, leftIndex i)), ?_, fun i => ?_⟩
    · intro i j e
      simpa [leftIndex, Fin.ext_iff] using e
    let D := S.pair f false (leftIndex i)
    show ¬ Separates D.rows ((halt D.rows s.1.val)^[T] s.2)
    refine halt_of _ _ _ _ fun t ht' hsep => ?_
    have r : 0 < ⟪(step D.rows η)^[t] w, D.rare⟫ := (D.positive hsep).2.2
    refine (slow D rfl rfl ht' ?_).not_gt r
    have := tm ht'
    have : 0 ≤ (t:ℝ)*S.G.α*(p.γ/p.R)^2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg t) D.freq.2.2.2.le) (sq_nonneg _)
    nlinarith
  have L (c : Bool) (j : Fin (2*size (base p))) {t : ℕ} (h : t ≤ T) :
      (S.pair f c j).Large B w t :=
    (S.pair f c j).oriented o gp rp big (tm h)
  have F (c : Bool) (j : Fin (2*size (base p)))
      (h : ∀ t, 0 < t → t ≤ T → ¬ (S.pair f c j).Near B ((step (S.pair f c j).rows η)^[t] w)) :
      s ∈ failure (S.pair f c j).rows T := fails _ rfl rfl h
  let Q := fun D : Family (base p) => s ∈ failure D.rows T
  let bad (i : Fin (size (base p))) := s ∈ failure (S.pair f false (leftIndex i)).rows T
  by_cases hy : S.y f B w < 1/8
  · let G := fun i => if bad i then Sum.inl (false,leftIndex i) else Sum.inr (leftIndex i)
    refine ⟨fun i => (a, G i), ?_, ?_⟩
    · intro i j hij
      have e : G i = G j := congrArg Prod.snd hij
      unfold G at e
      split_ifs at e <;> simp [leftIndex] at e <;> exact Fin.ext e
    · intro i
      change s ∈ failure (sample hp (a, G i)).val T
      by_cases hb : bad i
      · rw [show G i = Sum.inl (false,leftIndex i) from ite_eq_left hb]
        exact hb
      · rw [show G i = Sum.inr (leftIndex i) from ite_eq_right hb]
        exact (S.rescue f Q rfl L F o gp ra _ hy).resolve_left hb
  by_cases hz : -(1/2^26) ≤ √3 * p.γ * f.coord w 2 / B
  · obtain ⟨k,hk,h⟩ := paired (le_of_not_gt hy) (S.bounded f gp rp o bp hz)
    let G := fun i => if bad i then (false,leftIndex i) else (true,rightIndex k hk i)
    refine ⟨fun i => (a, .inl (G i)), ?_, ?_⟩
    · intro i j hij
      have e : G i = G j := Sum.inl.inj (congrArg Prod.snd hij)
      unfold G at e
      split_ifs at e <;> simp [leftIndex,rightIndex] at e <;> exact Fin.ext e
    · intro i
      change s ∈ failure (sample hp (a, .inl (G i))).val T
      by_cases hb : bad i
      · rw [show G i = (false,leftIndex i) from ite_eq_left hb]
        exact hb
      · rw [show G i = (true,rightIndex k hk i) from ite_eq_right hb]
        exact (h i).elim (fun l => absurd (S.far f Q rfl L F _ l) hb) (S.far f Q rfl L F _)
  refine ⟨fun i => (a, .inl (false, leftIndex i)), ?_, fun i =>
    F false _ fun t _ h hit => hz ((S.pair f false (leftIndex i)).barrier (L false _ h) (η:=η) rfl hit).1⟩
  intro i j e
  simpa [leftIndex, Fin.ext_iff] using e

include hp in
lemma hard {T : ℕ} (ht : T < horizon p) (μ : ProbabilityMeasure (Seed p)) :
    ∃ I : Instance p, ENNReal.ofReal p.δ ≤ (μ : Measure _) (failure I.val T) := by
  classical
  by_contra! good
  have hδ : 0 < p.δ ∧ p.δ < 1/1024 := hp.2.2.2.2
  have rp : 0 < p.R := by linarith [hp.2.2.1, hp.2.2.2.1]
  let N := size (base p)
  let E (a : Test N) := failure (sample hp a).val T
  let φ (a : Test N) := (E a).indicator (fun _ => (1:ℝ))
  have he (a) : MeasurableSet (E a) := failure_measurable _ _
  have hi (a) : Integrable (φ a) (μ : Measure _) := (integrable_const _).indicator (he a)
  have low (s : Seed p) : (N:ℝ) ≤ ∑ a, φ a s := by
    obtain ⟨F,inj,h⟩ := misses hp ht s
    rw [show (N:ℝ) = ∑ _i : Fin N, (1:ℝ) by simp]
    apply Finset.sum_le_sum_of_injOn F
    · exact inj.injOn
    · exact Finset.subset_univ _
    · intro i _
      exact le_of_eq (Set.indicator_of_mem (show s ∈ E (F i) from h i) (fun _ => (1:ℝ))).symm
    · intro i _ _
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have upper (a) : (∫ s, φ a s ∂(μ : Measure _)) ≤ p.δ := by
    have eq : φ a = (E a).indicator (1 : Seed p → ℝ) := rfl
    rw [eq, integral_indicator_one (he a), measureReal_def]
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (good (sample hp a)).le).trans
    rw [ENNReal.toReal_ofReal hδ.1.le]
  have avg := integral_mono (integrable_const _) (integrable_finsetSum _ fun a _ => hi a) low
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun a _ => hi a] at avg
  have bad := avg.trans (Finset.sum_le_sum fun a _ => upper a)
  rw [Finset.sum_const, Finset.card_univ, count, nsmul_eq_mul, Nat.cast_mul] at bad
  have np : (0:ℝ) < N := by
    exact_mod_cast Nat.ceil_pos.mpr (mul_pos (by norm_num) (div_pos rp hp.2.2.1))
  norm_num at bad
  linarith only [bad,np,mul_lt_mul_of_pos_left hδ.2 np]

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

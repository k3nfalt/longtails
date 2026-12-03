import LongTails.Proofs.PreferenceScouting
import LongTails.Proofs.DuelingReferenceSampling

open MeasureTheory ProbabilityTheory Set OracleTemplate
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Setups.FlatPreferenceConvex
open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Algorithms.DuelingReferenceDescent (Direction retract)
open LongTails.Proofs.PreferenceSampling LongTails.Proofs.PreferenceScouting

namespace LongTails.Proofs.PreferenceScreening

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
section

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

noncomputable def testPoint (u : Direction d) : Ball d := retract ((1/2:ℝ) • (u:Point d))

omit [NeZero d] in
lemma testPoint_measurable : Measurable (testPoint (d := d)) := by
  apply DuelingReferenceSampling.measurable_retract.comp
  exact (measurable_const (a := (1/2:ℝ))).smul (measurable_subtype_coe (p := fun x : Point d => x ∈ Metric.sphere 0 1))

noncomputable def trial (g : Pair d → Ω → Bool) {n : ℕ} (threshold : ℝ)
    (z : Direction d × (Fin n → Ω)) : Ball d × Bool :=
  let x := testPoint z.1
  (x, decide (threshold ≤ meanBit g (x,center d) z.2))

omit [NeZero d] in
lemma trial_measurable {g : Pair d → Ω → Bool} (hg : Measurable (Function.uncurry g)) (n : ℕ) (t : ℝ) :
    Measurable (trial (n := n) g t) := by
  have hx : Measurable (fun z : Direction d × (Fin n → Ω) => testPoint z.1) := testPoint_measurable.comp measurable_fst
  have hm : Measurable (fun z : Direction d × (Fin n → Ω) => meanBit g (testPoint z.1,center d) z.2) :=
    (measurable_meanBit hg n).comp ((hx.prodMk (measurable_const (a := center d))).prodMk measurable_snd)
  apply hx.prodMk
  apply measurable_to_bool
  simpa only [Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq] using measurableSet_le (measurable_const (a := t)) hm

noncomputable def trialModel {g : Pair d → Ω → Bool} (hg : Measurable (Function.uncurry g)) (n : ℕ) (t : ℝ) :
    Model ν g (scout n t) where
  Draw := Direction d × (Fin n → Ω)
  law := ⟨(ZerothOrder.sphereLaw (Point d) : Measure (Direction d)).prod (Measure.pi fun _ : Fin n => ν),inferInstance⟩
  val := fun _ => trial g t
  measurable := (trial_measurable hg n t).comp measurable_snd
  rep := combineRepresents (drawRepresents (ZerothOrder.sphereLaw (Point d)) (fun (_ : Unit) u => testPoint u))
    (scoreRepresents g n) (fun _ x => (x,center d)) (fun _ x s => (x,decide (t ≤ s)))

noncomputable def blockModel {g : Pair d → Ω → Bool} (hg : Measurable (Function.uncurry g))
    (M n : ℕ) (t : ℝ) : Model ν g (scoutingBlock M n t) :=
  ((trialModel hg n t).copies M).adapt id measurable_id (fun _ => firstFlag)
    ((firstFlag_measurable M).comp measurable_snd)

omit [NeZero d] in
lemma measurable_store {n : ℕ} : Measurable (@store d n) :=
  measurable_const.prodMk (Measurable.of_eval (fun j => measurable_fst.comp (measurable_pi_apply (Fin.ofNat (n+1) j))))

lemma flagCount_measurable {α : Type} [MeasurableSpace α] (n : ℕ) : Measurable (@flagCount α n) := by
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_eq_fun (measurable_snd.comp (measurable_pi_apply i)) measurable_const)
    measurable_const measurable_const

noncomputable def levelModel {g : Pair d → Ω → Bool} (hg : Measurable (Function.uncurry g))
    (M n k : ℕ) (h t : ℝ) : Model ν g (scanLevel M n k h t) :=
  ((blockModel hg M n t).copies (k+1)).adapt (fun _ => ()) measurable_const _ (by
    apply Measurable.ite
    · exact measurableSet_le measurable_const (measurable_const.mul ((flagCount_measurable _).comp measurable_snd))
    · exact measurable_const.prodMk ((measurable_store.comp measurable_snd).prodMk measurable_const)
    · exact measurable_fst)

noncomputable def fraction {Z : Type*} {n : ℕ} (A : Set Z) (z : Fin n → Z) : ℝ :=
  (∑ i, A.indicator (fun _ => (1:ℝ)) (z i))/n

variable {Z : Type} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]

lemma two_counts {n : ℕ} (hn : 0 < n) {A B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin n => P).real
      {z | 1/16 < |fraction A z - P.real A| ∨ 1/16 < |fraction B z - P.real B|} ≤
      4 * Real.exp (-(n:ℝ)/128) := by
  have ha := empirical_event (ν := P) hn hA (by norm_num : 0 ≤ (1/16:ℝ))
  have hb := empirical_event (ν := P) hn hB (by norm_num : 0 ≤ (1/16:ℝ))
  have h := (measureReal_union_le (μ := Measure.pi fun _ : Fin n => P)
    {z | 1/16 < |fraction A z - P.real A|} {z | 1/16 < |fraction B z - P.real B|}).trans (add_le_add ha hb)
  refine h.trans ?_
  simp only [show -2*(n:ℝ)*(1/16)^2 = -(n:ℝ)/128 by ring]
  linarith

omit [IsProbabilityMeasure P] in
lemma certified_count {n : ℕ} {A B : Set Z} (z : Fin n → Z)
    (hBA : B ⊆ A) (hbad : P.real B ≤ 1/32)
    (ha : |fraction A z - P.real A| ≤ 1/16) (hb : |fraction B z - P.real B| ≤ 1/16) :
    (7/8 ≤ P.real A → 1/2 ≤ fraction A z) ∧
    (1/2 ≤ fraction A z → 1/4 ≤ fraction (A \ B) z) := by
  classical
  have he (t : Z) : (A \ B).indicator (fun _ => (1:ℝ)) t =
      A.indicator (fun _ => (1:ℝ)) t - B.indicator (fun _ => (1:ℝ)) t := by
    by_cases ht : t ∈ B
    · simp [ht,hBA ht]
    · by_cases ha : t ∈ A <;> simp [ha,ht]
  have hed : fraction (A \ B) z = fraction A z - fraction B z := by
    simp only [fraction,he,Finset.sum_sub_distrib,sub_div]
  constructor
  · intro h; linarith only [h,(abs_le.mp ha).1]
  · intro h; linarith only [hed,(abs_le.mp hb).2,h,hbad]

def useful (p : Params) (f : Ball p.d → ℝ) (h : ℝ) (x : Ball p.d) : Prop :=
  0 ≤ f x-f (center p.d) ∧ p.c*h^(p.k+1) ≤ p.C*(f x-f (center p.d))^(p.k+1)

lemma useful_measurable {p : Params} {f : Ball p.d → ℝ} (hf : Measurable f) (h : ℝ) :
    MeasurableSet {x | useful p f h x} :=
  (measurableSet_le measurable_const (hf.sub_const _)).inter
    (measurableSet_le measurable_const (measurable_const.mul ((hf.sub_const _).pow_const _)))

lemma single_test {p : Params} {ψ : ℝ → ℝ} (hψ : Transfer p ψ) {g : Pair p.d → Ω → Bool}
    (hg : Measurable (Function.uncurry g)) {f : Ball p.d → ℝ}
    (hmean : ∀ x : Pair p.d, (∫ ω, LongTails.Setups.StronglyConvexDueling.score (g x ω) ∂ν) = ψ (f x.1-f x.2))
    (hwin : ∀ x, f x-f (center p.d) ∈ Icc (-p.r) p.r)
    {h : ℝ} (hh : 0 < h) (hc : 0 < p.c) (hr : 0 ≤ p.r) {n : ℕ} (hn : 0 < n) (x : Ball p.d) :
    let t := 2*p.c*h^(p.k+1)
    let z := fun ds : Fin n → Ω => meanBit g (x,center p.d) ds
    let e := 2*Real.exp (-(n:ℝ)*(p.c*h^(p.k+1)/4)^2/2)
    (Measure.pi fun _ : Fin n => ν).real
      {ds | (t ≤ z ds ∧ ¬useful p f h x) ∨ (3*h ≤ f x-f (center p.d) ∧ z ds < t)} ≤ e := by
  intro t z e
  have ha := meanBit_tail (ν := ν) g (x,center p.d) (hg.of_uncurry_left (x := (x,center p.d))) hn
    (show 0 ≤ p.c*h^(p.k+1)/4 by positivity)
  rw [hmean] at ha
  refine (measureReal_mono ?_).trans ha
  intro ds hs
  change p.c*h^(p.k+1)/4 < |z ds-ψ (f x-f (center p.d))|
  by_contra! he
  have hb := score_classify hψ hc hr hh (hwin x) he
  rcases hs with ⟨hflag,hbad⟩ | ⟨hbig,hmiss⟩
  · exact hbad (hb.2 hflag)
  · exact (not_lt_of_ge (hb.1 hbig)) hmiss

lemma trial_stats {p : Params} {ψ : ℝ → ℝ} (hψ : Transfer p ψ) {g : Pair p.d → Ω → Bool}
    (hg : Measurable (Function.uncurry g)) {f : Ball p.d → ℝ} (hf : Measurable f)
    (hmean : ∀ x : Pair p.d, (∫ ω, LongTails.Setups.StronglyConvexDueling.score (g x ω) ∂ν) = ψ (f x.1-f x.2))
    (hwin : ∀ x, f x-f (center p.d) ∈ Icc (-p.r) p.r)
    {h : ℝ} (hh : 0 < h) (hc : 0 < p.c) (hr : 0 ≤ p.r) {n : ℕ} (hn : 0 < n) :
    let t := 2*p.c*h^(p.k+1)
    let M := trialModel (ν := ν) hg n t
    let e := 2*Real.exp (-(n:ℝ)*(p.c*h^(p.k+1)/4)^2/2)
    let Q := (ZerothOrder.sphereLaw (Point p.d) : Measure (Direction p.d))
    (M.law : Measure M.Draw).real {z | (M.val () z).2 = true ∧ ¬useful p f h (M.val () z).1} ≤ e ∧
    Q.real {u | 3*h ≤ f (testPoint u)-f (center p.d)} ≤
      (M.law : Measure M.Draw).real {z | (M.val () z).2 = true} + e := by
  intro t M e Q
  let E₁ : Set M.Draw := {z | (M.val () z).2 = true ∧ ¬useful p f h (M.val () z).1}
  let S : Set (Direction p.d) := {u | 3*h ≤ f (testPoint u)-f (center p.d)}
  let F : Set M.Draw := {z | (M.val () z).2 = true}
  let E₂ : Set M.Draw := Prod.fst ⁻¹' S \ F
  have hS : MeasurableSet S := measurableSet_le measurable_const ((hf.comp testPoint_measurable).sub_const _)
  have hrow := M.measurable.of_uncurry_left (x := ())
  have hF : MeasurableSet F := measurableSet_eq_fun (measurable_snd.comp hrow) measurable_const
  have h₁ : MeasurableSet E₁ := hF.inter (((useful_measurable hf h).preimage (measurable_fst.comp hrow)).compl)
  have h₂ : MeasurableSet E₂ := (hS.preimage measurable_fst).diff hF
  have bound : (M.law : Measure M.Draw).real (E₁ ∪ E₂) ≤ e := by
    refine HeavyTailedSospDetection.product_event_upper Q (Measure.pi fun _ : Fin n => ν) (h₁.union h₂) ?_
    intro u
    have hsingle := single_test hψ hg hmean hwin hh hc hr hn (testPoint u)
    refine (measureReal_mono ?_).trans hsingle
    intro ds hz
    change ((decide (t ≤ meanBit g (testPoint u,center p.d) ds) = true ∧ ¬useful p f h (testPoint u)) ∨
      (3*h ≤ f (testPoint u)-f (center p.d) ∧ decide (t ≤ meanBit g (testPoint u,center p.d) ds) ≠ true)) at hz
    change (t ≤ meanBit g (testPoint u,center p.d) ds ∧ ¬useful p f h (testPoint u)) ∨ _
    simp only [ne_eq,decide_eq_true_eq,not_le] at hz
    exact hz
  constructor
  · exact (measureReal_mono (subset_union_left : E₁ ⊆ E₁ ∪ E₂)).trans bound
  · have hprob : (M.law : Measure M.Draw).real (Prod.fst ⁻¹' S) = Q.real S :=
      measurePreserving_fst.measureReal_preimage hS.nullMeasurableSet
    rw [← hprob]
    have hs : Prod.fst ⁻¹' S ⊆ F ∪ E₂ := by
      intro z hz
      by_cases he : z ∈ F
      · exact Or.inl he
      · exact Or.inr ⟨hz,he⟩
    exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
      (add_le_add (le_refl ((M.law : Measure M.Draw).real F)) ((measureReal_mono (subset_union_right : E₂ ⊆ E₁ ∪ E₂)).trans bound)))


lemma block_stats {p : Params} {ψ : ℝ → ℝ} (hψ : Transfer p ψ) {g : Pair p.d → Ω → Bool}
    (hg : Measurable (Function.uncurry g)) {f : Ball p.d → ℝ} (hf : Measurable f)
    (hmean : ∀ x : Pair p.d, (∫ ω, LongTails.Setups.StronglyConvexDueling.score (g x ω) ∂ν) = ψ (f x.1-f x.2))
    (hwin : ∀ x, f x-f (center p.d) ∈ Icc (-p.r) p.r)
    {h : ℝ} (hh : 0 < h) (hc : 0 < p.c) (hr : 0 ≤ p.r) {n M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (hn' : 32*Real.log (2048*(M:ℝ))/(p.c*h^(p.k+1))^2 ≤ n) :
    let t := 2*p.c*h^(p.k+1)
    let Z := blockModel (ν := ν) hg M n t
    let Q := (ZerothOrder.sphereLaw (Point p.d) : Measure (Direction p.d))
    (Z.law : Measure Z.Draw).real {z | (Z.val () z).2 = true ∧ ¬useful p f h (Z.val () z).1} ≤ 1/32 ∧
    (8/(M:ℝ) ≤ Q.real {u | 3*h ≤ f (testPoint u)-f (center p.d)} →
      7/8 ≤ (Z.law : Measure Z.Draw).real {z | (Z.val () z).2 = true}) := by
  intro t Z Q
  let T := trialModel (ν := ν) hg n t
  let scale := p.c*h^(p.k+1)
  let e := 2*Real.exp (-(n:ℝ)*(scale/4)^2/2)
  have hscale : 0 < scale := mul_pos hc (pow_pos hh _)
  have hMr : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have he : e ≤ 1/(1024*(M:ℝ)) := by
    have hb := (div_le_iff₀ (sq_pos_of_pos hscale)).mp hn'
    have hex : -(n:ℝ)*(scale/4)^2/2 ≤ -Real.log (2048*M) := by linarith only [hb]
    have hex' := Real.exp_le_exp.mpr hex
    rw [Real.exp_neg,Real.exp_log (by positivity)] at hex'
    change 2*_ ≤ _
    convert mul_le_mul_of_nonneg_left hex' (by norm_num : (0:ℝ) ≤ 2) using 1
    ring
  have htrial := trial_stats hψ hg hf hmean hwin hh hc hr hn
  let A : Set T.Draw := {z | (T.val () z).2 = true}
  let bad : Set T.Draw := {z | (T.val () z).2 = true ∧ ¬useful p f h (T.val () z).1}
  have hx := T.measurable.of_uncurry_left (x := ())
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_snd.comp hx) measurable_const
  have hbad : MeasurableSet bad := hA.inter (((useful_measurable hf h).preimage (measurable_fst.comp hx)).compl)
  have hb := flagged_block (n := M) (T.law : Measure T.Draw) (T.val ()) (useful p f h) hbad hA
  have heM : (M:ℝ)*e ≤ 1/1024 := by
    have h' := (le_div_iff₀ (by positivity : 0 < 1024*(M:ℝ))).mp he
    linarith only [h']
  constructor
  · have hb' := hb.1.trans (mul_le_mul_of_nonneg_left htrial.1 hMr.le)
    exact hb'.trans (heM.trans (by norm_num))
  · intro hmass
    have ht : 8 ≤ (M:ℝ)*((T.law : Measure T.Draw).real A + e) := by
      rw [mul_comm]
      exact (div_le_iff₀ hMr).mp (hmass.trans htrial.2)
    have hneg : -(M:ℝ)*(T.law : Measure T.Draw).real A ≤ -4 := by linarith only [heM,ht]
    have hexp : Real.exp (-4) ≤ 1/8 := by
      rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have hh := Real.add_one_le_exp 2
      rw [show (4:ℝ) = 2+2 by norm_num,Real.exp_add]
      nlinarith only [hh,sq_nonneg (Real.exp 2-3)]
    have hfail := hb.2.trans ((Real.exp_le_exp.mpr hneg).trans hexp)
    let hit := {z : Z.Draw | (Z.val () z).2 = true}
    have hhit : MeasurableSet hit := measurableSet_eq_fun (measurable_snd.comp (Z.measurable.of_uncurry_left (x := ()))) measurable_const
    have hcomp : hitᶜ = {z | (Z.val () z).2 = false} := by ext z; simp [hit]
    have hp := measureReal_add_measureReal_compl (μ := (Z.law : Measure Z.Draw)) hhit
    rw [hcomp,probReal_univ] at hp
    change (Z.law : Measure Z.Draw).real {z | (Z.val () z).2 = false} ≤ 1/8 at hfail
    change 7/8 ≤ (Z.law : Measure Z.Draw).real hit
    linarith

noncomputable def rich (p : Params) (f : Ball p.d → ℝ) (h : ℝ) (R : References p.d) : Prop :=
  p.c*h^p.k ≤ 4*p.C*PreferenceLinkSecants.widthMoment p.k (f (center p.d))
    (fun i : Fin (R.1+1) => f (R.2 i.val))

lemma rich_measurable {p : Params} {f : Ball p.d → ℝ} (hf : Measurable f) :
    MeasurableSet {z : ℝ × References p.d | rich p f z.1 z.2} := by
  let W := fun R : References p.d => PreferenceLinkSecants.widthMoment p.k (f (center p.d))
    (fun i : Fin (R.1+1) => f (R.2 i.val))
  have hm : Measurable W := by
    apply measurable_from_prod_countable_right
    intro j
    change Measurable (fun r : ℕ → Ball p.d => (∑ i : Fin (j+1), |f (center p.d)-f (r i.val)|^p.k) / (Fintype.card (Fin (j+1)) : ℝ))
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro i _
    have hfi : Measurable (fun r : ℕ → Ball p.d => f (r i.val)) := hf.comp (measurable_pi_apply i.val)
    exact (continuous_abs.measurable.comp ((measurable_const (a := f (center p.d))).sub hfi)).pow_const _
  exact measurableSet_le (measurable_const.mul (measurable_fst.pow_const _)) (measurable_const.mul (hm.comp measurable_snd))

lemma screen_success {p : Params} {f : Ball p.d → ℝ} (hf : Measurable f) {h : ℝ} (hh : 0 < h)
    (hc : 0 < p.c) (hC : p.c ≤ p.C) {n : ℕ} (row : Z → Ball p.d × Bool) (hx : Measurable row)
    (hfalse : P.real {z | (row z).2 = true ∧ ¬useful p f h (row z).1} ≤ 1/32)
    (heavy : Prop) (hheavy : heavy → 7/8 ≤ P.real {z | (row z).2 = true}) :
    (Measure.pi fun _ : Fin (n+1) => P).real {ds |
      let a := fun i => row (ds i)
      (n+1 ≤ 2*flagCount a ∧ ¬rich p f h (store a)) ∨ (heavy ∧ 2*flagCount a < n+1)}
      ≤ 4*Real.exp (-((n+1:ℕ):ℝ)/128) := by
  classical
  let A := {z | (row z).2 = true}
  let B := {z | (row z).2 = true ∧ ¬useful p f h (row z).1}
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_snd.comp hx) measurable_const
  have hB : MeasurableSet B := hA.inter (((useful_measurable hf h).preimage (measurable_fst.comp hx)).compl)
  have htail := two_counts (P := P) (Nat.succ_pos n) hA hB
  refine (measureReal_mono ?_).trans htail
  intro ds hbad
  change 1/16 < |fraction A ds - P.real A| ∨ 1/16 < |fraction B ds - P.real B|
  by_contra! hno
  have hh' := certified_count ds (show B ⊆ A from fun z hz => hz.1) hfalse hno.1 hno.2
  let a := fun i => row (ds i)
  have hden : (0:ℝ) < (n+1:ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hflag : fraction A ds = (flagCount a : ℝ)/(n+1:ℕ) := by
    unfold fraction flagCount
    congr 1
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : (row (ds i)).2 = true <;> simp [A,a,Set.indicator,h]
  have heq : (n+1 ≤ 2*flagCount a) ↔ 1/2 ≤ fraction A ds := by
    rw [hflag,le_div_iff₀ hden]
    constructor
    · intro h; have hr : ((n+1:ℕ):ℝ) ≤ 2*(flagCount a : ℝ) := by exact_mod_cast h
      linarith
    · intro h; have hr : ((n+1:ℕ):ℝ) ≤ 2*(flagCount a : ℝ) := by linarith
      exact_mod_cast hr
  rcases hbad with ⟨hflag',hnot⟩ | ⟨hheavy',hskip⟩
  · apply hnot
    let I := Finset.univ.filter (fun i : Fin (n+1) => ds i ∈ A \ B)
    have hfrac := hh'.2 (heq.mp hflag')
    have hnum : (I.card:ℝ) = ∑ i, (A \ B).indicator (fun _ => (1:ℝ)) (ds i) := by
      simp only [I,Finset.card_filter,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : ds i ∈ A \ B <;> simp [h,Set.indicator]
    have hr := PreferenceLinkSecants.reference_width (k := p.k)
      (a := f (center p.d)) (fun i : Fin (n+1) => f (a i).1) hc hC hh I (by
        rw [Fintype.card_fin,hnum]
        change 1/4 ≤ _ / _ at hfrac
        linarith only [(le_div_iff₀ hden).mp hfrac]) (by
        intro i hi
        have hi' : ds i ∈ A \ B := (Finset.mem_filter.mp hi).2
        by_contra he
        exact hi'.2 ⟨hi'.1,he⟩)
    have hidx (i : Fin (n+1)) : Fin.ofNat (n+1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    change p.c*h^p.k ≤ 4*p.C*PreferenceLinkSecants.widthMoment p.k (f (center p.d))
      (fun i : Fin (n+1) => f (a (Fin.ofNat (n+1) i.val)).1)
    simp_rw [hidx]
    exact hr
  · exact (not_lt_of_ge (heq.mpr (hh'.1 (hheavy hheavy')))) hskip

end

end LongTails.Proofs.PreferenceScreening

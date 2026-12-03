import LongTails.Proofs.PreferenceScreening
import LongTails.Proofs.PreferenceSearchCosts
import LongTails.Proofs.PreferenceLocalObjective

open MeasureTheory Set Metric OracleTemplate
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Setups.FlatPreferenceConvex
open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Algorithms.DuelingReferenceDescent (Direction)
open LongTails.Proofs.PreferenceSampling LongTails.Proofs.PreferenceScreening

namespace LongTails.Proofs.PreferenceSurvey

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
section

variable {p : Params} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {g : Pair p.d → Ω → Bool} {f : Ball p.d → ℝ}

noncomputable def heavy (p : Params) (f : Ball p.d → ℝ) (ε : ℝ) (j : ℕ) : Prop :=
  8/(scoutCount (p.k+1) j:ℝ) ≤ (ZerothOrder.sphereLaw (Point p.d) : Measure (Direction p.d)).real
    {u | 3*levelHeight p.d ε j ≤ f (testPoint u)-f (center p.d)}

noncomputable def scanned (p : Params) (f : Ball p.d → ℝ) (ε : ℝ) (j : ℕ) : Set (RangeState p.d) :=
  {s | (s = initialRange p.d ∨
      ∃ l < j, s.1 = levelHeight p.d ε l ∧ s.2.2 = true ∧ rich p f s.1 s.2.1) ∧
    ∀ i < j, heavy p f ε i → levelHeight p.d ε i ≤ s.1}

lemma scanned_measurable (hf : Measurable f) (ε : ℝ) (j : ℕ) : MeasurableSet (scanned p f ε j) := by
  apply MeasurableSet.inter
  · apply MeasurableSet.union
    · exact measurableSet_eq_fun measurable_id measurable_const
    · change MeasurableSet {s : RangeState p.d | ∃ l < j, s.1 = levelHeight p.d ε l ∧ s.2.2 = true ∧ rich p f s.1 s.2.1}
      rw [ofPred_exists]
      apply MeasurableSet.iUnion
      intro l
      by_cases hl : l < j
      · simp only [hl,true_and]
        exact (measurableSet_eq_fun measurable_fst measurable_const).inter
          ((measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const).inter
            ((rich_measurable hf).preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
      · simp [hl]
  · change MeasurableSet {s : RangeState p.d | ∀ i < j, heavy p f ε i → levelHeight p.d ε i ≤ s.1}
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    by_cases H : i < j ∧ heavy p f ε i
    · simp only [H.1,H.2,true_implies]
      exact measurableSet_le measurable_const measurable_fst
    · push Not at H
      by_cases hi : i < j
      · simp [hi,H hi]
      · simp [hi]

lemma height_pos {ε : ℝ} (hε : 0 < ε) (j : ℕ) : 0 < levelHeight p.d ε j := by
  have hd : 0 < (p.d:ℝ) := Nat.cast_pos.mpr (NeZero.pos p.d)
  unfold levelHeight firstHeight
  positivity

lemma height_mono {ε : ℝ} (hε : 0 < ε) : Monotone (levelHeight p.d ε) := by
  intro l i h
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
    (by simpa [levelHeight] using (height_pos (p := p) hε 0).le)

noncomputable def stageModel (hg : Measurable (Function.uncurry g)) (ε δ : ℝ) (j : ℕ) :
    Model ν g (scanStage p ε δ j) :=
  levelModel hg _ _ _ _ _

noncomputable def scanModel (hg : Measurable (Function.uncurry g)) (G ε δ : ℝ) :
    Model ν g (scan p G ε δ) :=
  (Model.iterate (stageModel hg ε δ) _).adapt _ measurable_const _ measurable_snd

set_option maxHeartbeats 2000000 in
lemma stage_failure {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hg : Measurable (Function.uncurry g)) (hf : Measurable f)
    (hmean : ∀ x : Pair p.d, (∫ ω, LongTails.Setups.StronglyConvexDueling.score (g x ω) ∂ν) = ψ (f x.1-f x.2))
    (hwin : ∀ x, f x-f (center p.d) ∈ Icc (-p.r) p.r) {ε δ : ℝ} (hε : 0 < ε)
    (hc : 0 < p.c) (hC : p.c ≤ p.C) (hr : 0 ≤ p.r) (j : ℕ) (s : RangeState p.d)
    (hs : s ∈ scanned p f ε j) :
    let L := stageModel (ν := ν) hg ε δ j
    (L.law : Measure L.Draw).real {z | L.val s z ∉ scanned p f ε (j+1)} ≤
      4*Real.exp (-((trials δ j+1:ℕ):ℝ)/128) := by
  intro L
  let q := p.k+1
  let M := scoutCount q j
  let h := levelHeight p.d ε j
  let n := ⌈32*Real.log (2048*(M:ℝ))/(p.c*h^q)^2⌉₊
  let K := trials δ j
  let t := 2*p.c*h^q
  let Z := blockModel (ν := ν) hg M n t
  have hh : 0 < h := height_pos hε j
  have hM : 0 < M := Nat.pow_pos (by decide : 0 < 2)
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num)
    (Real.log_pos (by linarith only [hMr]))) (sq_pos_of_pos (mul_pos hc (pow_pos hh _))))
  have hz := block_stats (ν := ν) hψ hg hf hmean hwin hh hc hr hn hM (Nat.le_ceil _)
  have hcounts := screen_success (P := (Z.law : Measure Z.Draw)) (n := K) hf hh hc hC
    (Z.val ()) (Z.measurable.of_uncurry_left (x := ())) hz.1 (heavy p f ε j) hz.2
  refine (measureReal_mono ?_).trans hcounts
  intro ds hfail
  let a := fun i : Fin (K+1) => Z.val () (ds i)
  change (K+1 ≤ 2*flagCount a ∧ ¬rich p f h (store a)) ∨ (heavy p f ε j ∧ 2*flagCount a < K+1)
  change (if K+1 ≤ 2*flagCount a then (h,store a,true) else s) ∉ scanned p f ε (j+1) at hfail
  rcases hs with ⟨hs₁,hs₂⟩
  by_cases hflag : K+1 ≤ 2*flagCount a
  · refine Or.inl ⟨hflag,fun hw => hfail ?_⟩
    rw [ite_eq_left hflag]
    refine ⟨Or.inr ⟨j,Nat.lt_succ_self _,rfl,rfl,hw⟩,fun i hi _ => ?_⟩
    exact height_mono hε (by omega : i ≤ j)
  · refine Or.inr ⟨?_,lt_of_not_ge hflag⟩
    by_contra hlight
    apply hfail
    rw [ite_eq_right hflag]
    refine ⟨hs₁.imp_right (fun ⟨l,hl,hrest⟩ => ⟨l,by omega,hrest⟩),fun i hi hheavy => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
    · exact hs₂ i hi' hheavy
    · exact False.elim (hlight hheavy)

lemma trials_failure {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (j : ℕ) :
    4*Real.exp (-((trials δ j+1:ℕ):ℝ)/128) ≤ δ/(16*((j:ℝ)+1)*(j+2)) := by
  let A := 128*((j:ℝ)+1)*(j+2)/δ
  have hA : 1 ≤ A := (le_div_iff₀ hδ).mpr (by nlinarith only [hδ',Nat.cast_nonneg (α := ℝ) j,sq_nonneg (j:ℝ)])
  have hL := Real.log_nonneg hA
  have hK : 512*Real.log A ≤ (trials δ j:ℝ) := Nat.le_ceil _
  have he : -((trials δ j+1:ℕ):ℝ)/128 ≤ -Real.log A := by push_cast; linarith
  have he' := Real.exp_le_exp.mpr he
  rw [Real.exp_neg,Real.exp_log (zero_lt_one.trans_le hA)] at he'
  refine (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ)≤4)).trans ?_
  dsimp [A]
  rw [inv_div,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity : 0 < 128*((j:ℝ)+1)*(j+2)) (by positivity : 0 < 16*((j:ℝ)+1)*(j+2))).mpr
  nlinarith only [mul_nonneg hδ.le (mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (show 0 ≤ (j:ℝ)+2 by positivity))]

lemma failure_sum {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (∑ i ∈ Finset.range n, δ/(16*((i:ℝ)+1)*(i+2))) ≤ δ/16 := by
  have h (k : ℕ) : (∑ i ∈ Finset.range k, δ/(16*((i:ℝ)+1)*(i+2))) =
      δ/16-δ/(16*((k:ℝ)+1)) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      push_cast
      field_simp
      ring
  rw [h]
  linarith only [show 0 ≤ δ/(16*((n:ℝ)+1)) by positivity]

lemma scan_safe {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hg : Measurable (Function.uncurry g)) (hf : Measurable f)
    (hmean : ∀ x : Pair p.d, (∫ ω, LongTails.Setups.StronglyConvexDueling.score (g x ω) ∂ν) = ψ (f x.1-f x.2))
    (hwin : ∀ x, f x-f (center p.d) ∈ Icc (-p.r) p.r) {G ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hc : 0 < p.c) (hC : p.c ≤ p.C) (hr : 0 ≤ p.r) :
    let L := scanModel (ν := ν) hg G ε δ
    let n := Nat.clog 2 ⌈G/firstHeight p.d ε⌉₊ + 1
    (L.law : Measure L.Draw).real {z | L.val () z ∉ scanned p f ε n} ≤ δ/16 := by
  intro L n
  have hinit : initialRange p.d ∈ scanned p f ε 0 := ⟨Or.inl rfl,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  exact (iterate_safe (fun i => stageModel (ν := ν) hg ε δ i) (scanned p f ε) (scanned_measurable hf ε)
    (fun i => δ/(16*((i:ℝ)+1)*(i+2))) (fun _ => by positivity) n (initialRange p.d) hinit
    (fun i _ s hs => (stage_failure hψ hg hf hmean hwin hε hc hC hr i s hs).trans (trials_failure hδ hδ' i))).trans
      (failure_sum hδ.le n)

open PreferenceLocalObjective PreferenceRangeMoments

lemma scanned_moment {G : NNReal} {F : Point p.d → ℝ} (hF : Objective p G F)
    {ε : ℝ} (hε : 0 < ε) {s : RangeState p.d}
    (hs : s ∈ scanned p (fun x => F x.val) ε (Nat.clog 2 ⌈(G:ℝ)/firstHeight p.d ε⌉₊ + 1)) :
    let h := max (firstHeight p.d ε) s.1
    (∫ u : Direction p.d, positive F u^(p.k+1) ∂(ZerothOrder.sphereLaw (Point p.d) : Measure _)) ≤
      2*(6*h)^(p.k+1) := by
  intro h
  let J := Nat.clog 2 ⌈(G:ℝ)/firstHeight p.d ε⌉₊
  let q := p.k+1
  let Q := (ZerothOrder.sphereLaw (Point p.d) : Measure (Direction p.d))
  have hbase : 0 < firstHeight p.d ε := by simpa [levelHeight] using height_pos (p := p) hε 0
  have hh := hbase.trans_le (le_max_left (firstHeight p.d ε) s.1)
  have hmax : (G:ℝ) ≤ levelHeight p.d ε J := by
    apply (div_le_iff₀ hbase).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈(G:ℝ)/firstHeight p.d ε⌉₊)
  obtain ⟨l,hl⟩ : ∃ l, h = levelHeight p.d ε l := by
    rcases hs.1 with he | ⟨l,_,he,_,_⟩
    · refine ⟨0,?_⟩
      simp [h,he,initialRange,levelHeight,max_eq_left hbase.le]
    · refine ⟨l,max_eq_right ?_ |>.trans he⟩
      rw [he]
      simpa [levelHeight] using height_mono (p := p) hε (Nat.zero_le l)
  have hpt (u : Direction p.d) : (testPoint u : Point p.d) = (1/2:ℝ) • (u:Point p.d) := by
    apply DuelingReferenceDrift.retract_eq
    rw [Ball,mem_closedBall_zero_iff,norm_smul,mem_sphere_zero_iff_norm.mp u.property]
    norm_num
  have hpos (u : Direction p.d) : positive F u ≤ G := by
    have hd := hF.lipschitz.dist_le_mul ((1/2:ℝ) • (u:Point p.d)) 0
    rw [Real.dist_eq,dist_zero_right,norm_smul,mem_sphere_zero_iff_norm.mp u.property] at hd
    norm_num at hd
    exact max_le ((le_abs_self _).trans (hd.trans (by linarith only [G.coe_nonneg]))) G.coe_nonneg
  have hcF := hF.lipschitz.continuous
  have hcont : Continuous (positive F) := by unfold positive; fun_prop
  have hfactor (a : ℕ) : 2^a*(6*h) = 3*levelHeight p.d ε (l+a+1) := by
    rw [hl]; unfold levelHeight
    rw [pow_succ,pow_add]; ring
  apply dyadic_moment hcont.measurable (fun _ => le_max_right _ _) (by positivity) q J
  · intro u
    refine (hpos u).trans (hmax.trans ?_)
    change 2^J*firstHeight p.d ε ≤ 2^J*(6*h)
    exact mul_le_mul_of_nonneg_left (by linarith only [hh,le_max_left (firstHeight p.d ε) s.1]) (by positivity)
  · intro a _
    let i := l+a+1
    have hhi : h < levelHeight p.d ε i := by
      rw [hl]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (by dsimp [i]; omega)) hbase
    have hab : 0 < 2^a*(6*h) := by positivity
    by_cases hi : i < J+1
    · have hlight : ¬heavy p (fun x => F x.val) ε i :=
        fun H => (not_lt_of_ge ((hs.2 i hi H).trans (le_max_right _ _))) hhi
      have hc := lt_of_not_ge hlight
      have hsub : {u : Direction p.d | 2^a*(6*h) < positive F u} ⊆
          {u | 3*levelHeight p.d ε i ≤ F (testPoint u)-F (center p.d)} := by
        intro u hu
        rw [Set.mem_ofPred_eq,hpt,center_value]
        have hu' : 2^a*(6*h) < F ((1/2:ℝ) • (u:Point p.d))-F 0 :=
          (lt_max_iff.mp hu).resolve_right (not_lt_of_ge hab.le)
        exact (hfactor a) ▸ hu'.le
      refine (measureReal_mono hsub).trans (hc.le.trans ?_)
      have hM : (scoutCount q i:ℝ) = (2:ℝ)^((q+1)*i+13) := by simp [scoutCount]
      change 8/(scoutCount q i:ℝ) ≤ _
      rw [hM,le_inv_comm₀ (by positivity) (by positivity),inv_div]
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
      rw [show (8:ℝ) = 2^3 by norm_num,← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      have hn := Nat.mul_le_mul_left (q+1) (show a+1 ≤ i by dsimp [i]; omega)
      rw [Nat.mul_comm (a+1)]
      omega
    · have hzero : {u : Direction p.d | 2^a*(6*h) < positive F u} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hb := hmax.trans (height_mono (p := p) hε (by omega : J ≤ i))
        have he := hfactor a
        change 2^a*(6*h) < positive F u at hu
        linarith only [hu,hpos u,hb,he, height_pos (p := p) hε i]
      rw [hzero,measureReal_empty]; positivity

lemma gap_from_moment {G : NNReal} {F : Point p.d → ℝ} (hF : Objective p G F)
    (hk : 0 < p.k) {h : ℝ} (hh : 0 < h)
    (hm : (∫ u : Direction p.d, positive F u^(p.k+1) ∂(ZerothOrder.sphereLaw (Point p.d) : Measure _)) ≤
      2*(6*h)^(p.k+1)) (x : Ball p.d) : F 0 - F x ≤ 48*Real.sqrt p.d*h := by
  let Q := (ZerothOrder.sphereLaw (Point p.d) : Measure (Direction p.d))
  have hc := hF.lipschitz.continuous
  have hp : Continuous (positive F) := by unfold positive; fun_prop
  have hi (j : ℕ) : Integrable (fun u => positive F u^j) Q :=
    integrableOn_univ.mp ((hp.pow j).continuousOn.integrableOn_compact isCompact_univ)
  have hm' : (∫ u, positive F u^(p.k+1) ∂Q) ≤ (12*h)^(p.k+1) := by
    refine hm.trans ?_
    rw [show 12*h = 2*(6*h) by ring,mul_pow (2:ℝ) (6*h)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [pow_succ]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p.k)]
  have h2 := moment_interpolate (s := 12*h) (fun u => le_max_right _ _ : ∀ u : Direction p.d, 0 ≤ positive F u)
    (by positivity) (by omega : 2 ≤ p.k+1) (hi 2) (hi _) hm'
  obtain ⟨v,hv⟩ := PreferenceRangeWalk.support_on hF.convex hF.lipschitz.lipschitzOnWith (by simp [Ball] : (0:Point p.d) ∈ Ball p.d)
  have hz := PreferenceRangeWalk.spherical_support_moment hc (g := v) (by simpa using hv)
  have hd : (0:ℝ) < p.d := Nat.cast_pos.mpr (NeZero.pos p.d)
  have hs := (div_le_iff₀ hd).mp (hz.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
  have hgap := PreferenceRangeWalk.support_norm x.property (by simpa using DuelingReferenceDrift.norm_ball x.property) hv
  simp only [mul_one] at hgap
  refine hgap.trans (le_of_sq_le_sq ?_ (by positivity : 0 ≤ 48*Real.sqrt p.d*h))
  nlinarith only [hs,show (Real.sqrt (p.d:ℝ))^2*h^2 = p.d*h^2 by rw [Real.sq_sqrt hd.le]]


end

end LongTails.Proofs.PreferenceSurvey

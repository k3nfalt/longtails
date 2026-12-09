import LongTails.Proofs.PreferenceGrowth

open MeasureTheory OracleTemplate Set
open LongTails.Setups.StronglyConvexDueling (Point Ball score)
open LongTails.Setups.FlatPreferenceConvex
open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Algorithms.DuelingReferenceDescent (Direction)
open LongTails.Proofs.PreferenceSampling LongTails.Proofs.PreferenceScreening LongTails.Proofs.PreferenceSurvey
open LongTails.Proofs.PreferenceGrowth LongTails.Proofs.PreferenceLocalObjective LongTails.Proofs.PreferenceRangeMoments

namespace LongTails.Proofs.PreferenceAdaptiveRange

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
section

variable {p : Params} {G : NNReal} {f : Point p.d → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {g : Pair p.d → Ω → Bool}

noncomputable def moment (p : Params) (f : Point p.d → ℝ) : ℝ :=
  ∫ u : Direction p.d, positive f u^(p.k+1) ∂(ZerothOrder.sphereLaw (Point p.d) : Measure _)

noncomputable def validRange (p : Params) (f : Point p.d → ℝ) (ε Δ : ℝ) (i : ℕ) : Set (RangeState p.d) :=
  {s | 0 < s.1 ∧ rich p (fun x => f x.val) s.1 s.2.1 ∧ moment p f ≤ 2*(6*s.1)^(p.k+1) ∧
    (s.2.2 = true → levelHeight p.d ε i ≤ s.1 ∧ 2^i*Δ ≤ 48*Real.sqrt p.d*s.1) ∧
    (s.2.2 = false → Δ ≤ 8*forecast p*s.1)}

lemma validRange_measurable (hf : Continuous f) (ε Δ : ℝ) (i : ℕ) : MeasurableSet (validRange p f ε Δ i) := by
  have hrich := (rich_measurable (p := p) (hf.measurable.comp measurable_subtype_coe)).preimage
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd) : Measurable (fun s : RangeState p.d => (s.1,s.2.1)))
  refine (measurableSet_lt measurable_const measurable_fst).inter (hrich.inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))
  · exact measurableSet_le measurable_const (measurable_const.mul ((measurable_const.mul measurable_fst).pow_const _))
  · simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const).compl.union
      ((measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const (measurable_const.mul measurable_fst)))
  · simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const).compl.union
      (measurableSet_le measurable_const (measurable_const.mul measurable_fst))

lemma scan_initial (hf : Objective p G f) {ε : ℝ} (hε : 0 < ε) (hk : 0 < p.k)
    (xstar : Ball p.d) (hfar : ε/8 < f 0-f xstar) {s : RangeState p.d}
    (hs : s ∈ scanned p (fun x => f x.val) ε (Nat.clog 2 ⌈(G:ℝ)/firstHeight p.d ε⌉₊ + 1)) :
    s ∈ validRange p f ε (f 0-f xstar) 0 := by
  have hm := scanned_moment hf hε hs
  have hb : 0 < firstHeight p.d ε := by simpa [levelHeight] using height_pos (p := p) hε 0
  have hgap := gap_from_moment hf hk (hb.trans_le (le_max_left _ _)) hm xstar
  rcases hs.1 with hi | ⟨l,_,hl,ha,hr⟩
  · have hd : (0:ℝ) < p.d := Nat.cast_pos.mpr (NeZero.pos p.d)
    have hsd := Real.sqrt_pos.mpr hd
    rw [hi] at hgap
    change _ ≤ 48*Real.sqrt p.d*max (firstHeight p.d ε) 0 at hgap
    rw [max_eq_left hb.le, firstHeight] at hgap
    have he : 48*Real.sqrt p.d*(ε/(8192*Real.sqrt p.d)) = 3*ε/512 := by field_simp; norm_num
    rw [he] at hgap
    linarith only [hgap,hfar,hε]
  · have hlow : firstHeight p.d ε ≤ s.1 := by rw [hl]; simpa [levelHeight] using height_mono (p := p) hε (Nat.zero_le l)
    simp only [max_eq_right hlow] at hm hgap
    exact ⟨hb.trans_le hlow,hr,hm,fun _ => ⟨by simpa [levelHeight] using hlow,by simpa using hgap⟩,
      fun h => False.elim (by rw [ha] at h; contradiction)⟩

set_option maxHeartbeats 2000000 in
lemma grow_safe_step {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hf : Objective p G f)
    (hg : Measurable (Function.uncurry g)) (hmean : ∀ x, (∫ z, score (g x z) ∂ν) = ψ (f x.1.val-f x.2.val))
    (hk : 0 < p.k) (hc : 0 < p.c) (hC : p.c ≤ p.C) (hr : 0 ≤ p.r)
    (xstar : Ball p.d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hfar : ε/8 < f 0-f xstar) (i : ℕ) (s : RangeState p.d) (hs : s ∈ validRange p f ε (f 0-f xstar) i) :
    let L := growStageModel (ν := ν) hg ε δ i
    (L.law : Measure L.Draw).real {z | L.val s z ∉ validRange p f ε (f 0-f xstar) (i+1)} ≤
      δ/(16*((i:ℝ)+1)*(i+2)) := by
  intro L
  let h := s.1
  let Δ := f 0-f xstar
  let u := levelHeight p.d ε i
  let q := p.k+1
  let K := trials δ i
  let a := (2:ℝ)^(q+20)*(1+p.C/p.c)*forecast p*p.d/(p.c*ε^2*u^(p.k-1))
  let n := ⌈a^2⌉₊
  let T := ⌈256/(p.c*(2*u)^q)^2⌉₊
  let Z := candidateModel (ν := ν) hg n T p.c q
  let row := fun (z : Fin (K+1) → Z.Draw) i => Z.val s (z i)
  rcases hs with ⟨hh,hw,hm,ha,hdone⟩
  by_cases active : s.2.2 = true
  · obtain ⟨hu,hsupport⟩ := ha active
    have hupos : 0 < u := height_pos hε i
    have hinit : firstHeight p.d ε ≤ h := by
      refine le_trans ?_ hu
      simpa [levelHeight] using height_mono (p := p) hε (Nat.zero_le i)
    have hC0 := hc.le.trans hC
    have hF := zero_lt_one.trans_le (PreferenceReferenceDrift.forecast_one hc hC)
    have hd : (0:ℝ) < p.d := Nat.cast_pos.mpr (NeZero.pos p.d)
    have hKpos : 0 < 1+p.C/p.c := by linarith only [div_nonneg hC0 hc.le]
    have hap : 0 < a := by dsimp only [a]; positivity
    have hn : 0 < n := Nat.ceil_pos.mpr (sq_pos_of_pos hap)
    have hT : 0 < T := Nat.ceil_pos.mpr (div_pos (by norm_num) (sq_pos_of_pos (mul_pos hc (pow_pos (by positivity) _))))
    have hwin (x : Ball p.d) : f x.val-f (center p.d).val ∈ Icc (-p.r) p.r :=
      abs_le.mp ((ball_range hf x (center p.d)).trans hf.window)
    have htests := test_errors (ν := ν) hψ hg (hf.lipschitz.continuous.measurable.comp measurable_subtype_coe)
      hmean hwin hc hr hupos hu hT (Nat.le_ceil _) s rfl (N := n)
    have hheavy (H : 8*forecast p*h < Δ) : 7/8 ≤ (Z.law : Measure Z.Draw).real {z | (Z.val s z).2 = true} := by
      apply htests.2
      have hw' : p.c*h^p.k ≤ 4*p.C*width p f s.2.1 := by simpa only [rich,center_value,width] using hw
      simpa only [Function.comp_apply,center_value] using direction_success hψ hf hg hmean s.2.1 hc hC hk hε hupos hu hinit
        xstar hfar H hw' hm hn (Nat.le_ceil _)
    have hcount := screen_success (P := (Z.law : Measure Z.Draw)) (n := K)
      (hf.lipschitz.continuous.measurable.comp measurable_subtype_coe) (by positivity : 0 < 2*h)
      hc hC (Z.val s) (Z.measurable.of_uncurry_left (x := s)) htests.1 (8*forecast p*h < Δ) hheavy
    refine (measureReal_mono ?_).trans (hcount.trans (trials_failure hδ hδ' i))
    intro z hbad
    change (if s.2.2 && decide (K+1 ≤ 2*flagCount (row z)) then (2*h,store (row z),true)
      else (h,s.2.1,false)) ∉ validRange p f ε Δ (i+1) at hbad
    by_cases flag : K+1 ≤ 2*flagCount (row z)
    · refine Or.inl ⟨flag,fun hrich => hbad ?_⟩
      simp only [active,flag,decide_true,Bool.and_self,ite_true]
      refine ⟨by positivity,hrich,?_,fun _ => ⟨?_,?_⟩,by simp⟩
      · apply hm.trans
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
        apply pow_le_pow_left₀ (by positivity)
        change 6*h ≤ 6*(2*h)
        linarith
      · change levelHeight p.d ε (i+1) ≤ 2*h
        unfold levelHeight at hu ⊢
        rw [pow_succ]; linarith only [hu]
      · change 2^(i+1)*Δ ≤ 48*Real.sqrt p.d*(2*h)
        rw [pow_succ]
        change 2^i*Δ ≤ 48*Real.sqrt p.d*h at hsupport
        linarith only [hsupport]
    · refine Or.inr ⟨?_,lt_of_not_ge flag⟩
      by_contra! H
      apply hbad
      simp only [active,flag,decide_false,Bool.and_false]
      exact ⟨hh,hw,hm,by simp,fun _ => H⟩
  · have H : s.2.2 = false := Bool.eq_false_iff.mpr active
    have he : {z : L.Draw | L.val s z ∉ validRange p f ε (f 0-f xstar) (i+1)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hbad
      apply hbad
      change (if s.2.2 && decide (K+1 ≤ 2*flagCount (row z)) then (2*h,store (row z),true)
        else (h,s.2.1,false)) ∈ validRange p f ε Δ (i+1)
      simp only [H,Bool.false_and]
      exact ⟨hh,hw,hm,by simp,fun _ => hdone H⟩
    rw [he,measureReal_empty]
    positivity

lemma growth_terminal {ε Δ : ℝ} (hpos : 0 < Δ) (hc : 0 < p.c) (hC : p.c ≤ p.C) {s : RangeState p.d}
    (hs : s ∈ validRange p f ε Δ (Nat.clog 2 ⌈128*Real.sqrt p.d⌉₊ + 1)) :
    0 < s.1 ∧ rich p (fun x => f x.val) s.1 s.2.1 ∧ moment p f ≤ 2*(6*s.1)^(p.k+1) ∧ Δ ≤ 8*forecast p*s.1 := by
  refine ⟨hs.1,hs.2.1,hs.2.2.1,?_⟩
  by_cases ha : s.2.2 = true
  · let J := Nat.clog 2 ⌈128*Real.sqrt p.d⌉₊
    have hceil : 128*Real.sqrt p.d ≤ (2:ℝ)^J := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈128*Real.sqrt p.d⌉₊)
    have h' := (hs.2.2.2.1 ha).2
    change (2:ℝ)^(J+1)*Δ ≤ _ at h'
    rw [pow_succ] at h'
    have hsd : 0 < Real.sqrt (p.d:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos p.d))
    have hb : Δ ≤ s.1 := by
      apply le_of_mul_le_mul_left _ hsd
      nlinarith only [h',mul_le_mul_of_nonneg_right hceil hpos.le,mul_pos hsd hs.1]
    exact hb.trans (by nlinarith only [mul_le_mul_of_nonneg_right (PreferenceReferenceDrift.forecast_one hc hC) hs.1.le,hs.1])
  · exact hs.2.2.2.2 (Bool.eq_false_iff.mpr ha)

end

end LongTails.Proofs.PreferenceAdaptiveRange

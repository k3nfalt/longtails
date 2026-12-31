import LongTails.Proofs.PowerMarginCutBound
import LongTails.Proofs.PowerMarginCalibration
import LongTails.Proofs.PowerMarginLaw
import LongTails.Proofs.PowerMarginStages
import LongTails.Proofs.PowerMarginChordBound
import LongTails.Proofs.PowerMarginGuarantee

section

open MeasureTheory LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Ball Point score)
open scoped unitInterval

namespace LongTails.Proofs.PowerMarginLocal

open PowerMarginTrials PowerMarginSchedule PowerMarginLaw PowerMarginProfile PowerMarginLink

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
lemma make {a : Params} {F : Point a.d → ℝ} {φ : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ball a.d) F) (hl : LipschitzOnWith 1 F (Ball a.d))
    (hc : ∀ x y : Ball a.d, |F x.val-F y.val| ≤ min a.ρ a.z₀)
    (hφ : Transfer a φ)
    {Ω : Type} [MeasurableSpace Ω] (g : Pair a.d → Ω → Bool) (ν : Measure Ω)
    [IsProbabilityMeasure ν] (hg : Measurable (Function.uncurry g))
    (hs : ∀ x, (∫ z, score (g x z) ∂ν) = φ (F x.1.val - F x.2.val)) :
    ∃ Ψ, Model (kernel g ν hg) F Ψ a.κ a.β a.K := by
  have hm : Measurable (fun q : Pair a.d => φ (F q.1.val-F q.2.val)) := by
    simp_rw [← hs]
    exact ((measurable_of_finite score).comp hg).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨U,hU,h⟩ := representative hf hl hm
  let Ψ := fun t => (U t - U (-t))/2
  have he (x y : Ball a.d) :
      Ψ (F x.val-F y.val) = (φ (F x.val-F y.val) - φ (F y.val-F x.val))/2 := by
    unfold Ψ
    rw [neg_sub,h,h]
  refine ⟨Ψ,hf,hl,by unfold Ψ; fun_prop,?_,?_,?_,?_⟩
  · intro x y
    rw [he,he]; ring
  · intro x y
    rw [he,abs_le]
    constructor <;> linarith [(abs_le.mp (hφ.bounded (F x.val-F y.val))).1,
      (abs_le.mp (hφ.bounded (F x.val-F y.val))).2,(abs_le.mp (hφ.bounded (F y.val-F x.val))).1,
      (abs_le.mp (hφ.bounded (F y.val-F x.val))).2]
  · intro x y hxy
    have h₀ := sub_pos.mpr hxy
    have h₁ := local_bound hφ ((hc x y).trans (min_le_right _ _))
    have h₂ := local_bound hφ ((hc y x).trans (min_le_right _ _))
    rw [abs_of_pos h₀] at h₁
    rw [abs_sub_comm (F y.val),abs_of_pos h₀] at h₂
    rw [he]
    refine ⟨?_,by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]⟩
    simpa only [neg_sub] using hφ.margin _ ⟨h₀,(le_abs_self _).trans ((hc x y).trans (min_le_left _ _))⟩
  · intro q hq
    let q' := fun i => ((q i).2,(q i).1)
    have hq' : Measurable q' := hq.snd.prodMk hq.fst
    have hi (r : I → Pair a.d) (hr : Measurable r) :
        Integrable (fun i => φ (F (r i).1.val - F (r i).2.val)) volume :=
      Integrable.of_bound (hm.comp hr).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun i => by rw [Real.norm_eq_abs]; exact hφ.bounded _)
    have h₁ := score_kernel g ν hg hq
    have h₂ := score_kernel g ν hg hq'
    simp only [hs] at h₁ h₂
    simp_rw [he]
    rw [integral_div,integral_sub (hi q hq) (hi q' hq')]
    unfold q' at *
    linarith only [h₁,h₂]

end LongTails.Proofs.PowerMarginLocal

end

section

open MeasureTheory LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Ball Point score)
open LongTails.Algorithms.PowerMarginPhases
open scoped unitInterval

namespace LongTails.Proofs.PowerMarginHomothety

open PowerMarginTrials PowerMarginLocal PowerMarginLaw PowerMarginRegional PowerMarginCalibration
open DuelingReferenceDrift

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
lemma local_model {a : Params} {f : Point a.d → ℝ} {φ : ℝ → ℝ} {s : ℝ}
    (h₀ : s ∈ Set.Ioc (0:ℝ) 1) (h₁ : 2*a.G*s ≤ min a.ρ a.z₀) (h₂ : a.ρ ≤ 1)
    (hf : ConvexOn ℝ (Ball a.d) f) (hl : LipschitzOnWith a.G f (Ball a.d))
    (hφ : Transfer a φ)
    {Ω : Type} [MeasurableSpace Ω] (g : Pair a.d → Ω → Bool) (ν : Measure Ω)
    [IsProbabilityMeasure ν] (hg : Measurable (Function.uncurry g))
    (hs : ∀ x, (∫ z, score (g x z) ∂ν) = φ (f x.1.val - f x.2.val)) (x : Ball a.d) :
    ∃ Ψ, Model (moved s x (kernel g ν hg)) (shifted s x f) Ψ a.κ a.β a.K := by
  let w := fun v : Point a.d => (1-s) • x.val+s • v
  have hw {v : Point a.d} (hv : v ∈ Ball a.d) : w v ∈ Ball a.d :=
    convex_ball x.property hv h₀.1.le h₀.2
  have hc : ConvexOn ℝ (Ball a.d) (shifted s x f) := by
    refine ⟨hf.1,?_⟩
    intro u hu v hv a b ha hb hab
    have he : w (a • u+b • v) = a • w u+b • w v := by
      unfold w
      rw [show b = 1-a from by linarith]
      module
    change f (w _) ≤ _
    rw [he]
    exact hf.2 (hw hu) (hw hv) ha hb hab
  have hv (u v : Point a.d) (hu : u ∈ Ball a.d) (hv : v ∈ Ball a.d) :
      dist (shifted s x f u) (shifted s x f v) ≤ (a.G:ℝ)*s*dist u v := by
    apply (hl.dist_le_mul _ (hw hu) _ (hw hv)).trans
    unfold w
    rw [dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg h₀.1.le,
      dist_eq_norm,mul_assoc]
  have hm : (a.G:ℝ)*s ≤ 1 := by linarith only [h₁,h₂,min_le_left a.ρ a.z₀]
  have hl' : LipschitzOnWith 1 (shifted s x f) (Ball a.d) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv'
    rw [NNReal.coe_one]
    exact (hv u v hu hv').trans (mul_le_mul_of_nonneg_right hm dist_nonneg)
  have hL (u v : Ball a.d) : |shifted s x f u.val-shifted s x f v.val| ≤ min a.ρ a.z₀ := by
    rw [← Real.dist_eq]
    apply (hv _ _ u.property v.property).trans
    rw [dist_eq_norm]
    have hd := (norm_sub_le u.val v.val).trans (show ‖u.val‖+‖v.val‖ ≤ 2 by
      linarith [norm_ball u.property,norm_ball v.property])
    linarith only [h₁,mul_le_mul_of_nonneg_left hd (mul_nonneg a.G.coe_nonneg h₀.1.le)]
  let g' := fun v => g (liftPair s x v)
  have hg' : Measurable (Function.uncurry g') :=
    hg.comp (((lift_measurable s x).comp measurable_fst).prodMk measurable_snd)
  refine PowerMarginLocal.make hc hl' hL hφ g' ν hg' ?_
  intro v
  unfold g'
  have h : s ∈ Set.Icc (0:ℝ) 1 := ⟨h₀.1.le,h₀.2⟩
  rw [hs,liftPair]
  simp only [line_eq x _ h,shifted]

end LongTails.Proofs.PowerMarginHomothety

end

section

open MeasureTheory OracleTemplate
open LongTails.Algorithms.PowerMarginSearch
open LongTails.Algorithms.PowerMarginParameters
open LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball score)
open scoped unitInterval

namespace LongTails.Proofs.PowerMarginOutput

open PowerMarginTrials PowerMarginLaw PowerMarginRun PowerMarginGuarantee PowerMarginSchedule
open PowerMarginContest PowerMarginAccuracy PowerMarginChordBound PowerMarginHomothety
open LongTails.Algorithms.PowerMarginPolicy

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
lemma from_transfer {a : Params} {ψ : ℝ → ℝ} (hψ : Transfer a ψ) {f : Point a.d → ℝ}
    {Ω : Type} [MeasurableSpace Ω] (g : Pair a.d → Ω → Bool) (ν : Measure Ω)
    [IsProbabilityMeasure ν] (hg : Measurable (Function.uncurry g))
    (hs : ∀ x, (∫ z, score (g x z) ∂ν) = ψ (f x.1.val - f x.2.val)) :
    Honest (kernel g ν hg) f a.κ a.β a.ρ := by
  intro x y h
  have he (x y : Ball a.d) := score_kernel g ν hg (q := fun _ => (x,y)) measurable_const
  simp only [hs, integral_const, probReal_univ, one_smul] at he
  have hh := hψ.margin _ h
  rw [neg_sub] at hh
  unfold bias
  linarith only [he x y, he y x, hh]

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
lemma successful (p : Params) (hp : parameterRange p) (f : Point p.d → ℝ) (O : Oracle (Pair p.d) Bool)
    (hO : spec.admissible p f O) (n : ℕ) (hn : (if (p.G:ℝ) ≤ p.ε then 0 else
      min (LongTails.Algorithms.PowerMarginCuts.cutCost p)
        (if 1 < p.β then min (rankCost p) (chordCost p) else rankCost p)) ≤ n) :
    spec.successful p f (fun s : (optimize p).Seed × ((i : ℕ) → O.Seed i) =>
      execute O (optimize p) (fun _ => n) s.1 s.2)
      ⟨((optimize p).law : Measure _).prod (O.law : Measure _),inferInstance⟩ := by
  obtain ⟨hf,hl,ψ,hψ,Ω,_,ν,P,g,hi,hg,hs,rfl⟩ := hO
  have hP : (P : Measure (ℕ → Ω)) = Measure.infinitePi (fun _ : ℕ => (ν:Measure Ω)) := by
    simpa only [show (fun (ω : ℕ → Ω) k => ω k) = id from rfl,Measure.map_id] using hi.stream_law.map_eq
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0:Point p.d) 1).exists_isMinOn
    (show (Ball p.d).Nonempty from ⟨0,by simp [Ball]⟩) hl.continuousOn
  let w : Ball p.d := ⟨z,hz⟩
  let F := fun y : Ball p.d => f y.val - f w.val
  have hF : Measurable F := hl.continuousOn.domRestrict.measurable.sub measurable_const
  have hc (x : Ball p.d) : |F x| ≤ 2*p.G := by
    have h := bounded_gap hl (w := w) hm _ x.property
    exact (abs_of_nonneg h.1).le.trans h.2
  let O : Oracle (Pair p.d) Bool := { Seed := fun _ => Ω,law := P,answer := fun _ (_,x) ω => g x ω }
  let u := choose p
  have pair : u.depth ≤ n ∧ bill (kernel g (ν:Measure Ω) hg) 0 F u ≤ p.ε := by
    have h₁ := guarantee hp f hf hl (from_transfer hψ g (ν:Measure Ω) hg hs) (w := w) hm
    unfold u choose
    by_cases h : (p.G:ℝ) ≤ p.ε
    · rw [ite_eq_right (fun hh => (not_lt.mpr h) hh.1),broad,
        ite_eq_right (fun hh => (not_lt.mpr h) hh.1)]
      exact ⟨by rw [plan,ite_eq_left h,Trial.depth]; exact Nat.zero_le _,h₁⟩
    have hε := lt_of_not_ge h
    rw [ite_eq_right h] at hn
    by_cases hcut : LongTails.Algorithms.PowerMarginCuts.cutCost p ≤
        (if 1 < p.β then min (rankCost p) (chordCost p) else rankCost p)
    · rw [ite_eq_left ⟨hε,hcut⟩]
      rw [min_eq_left hcut] at hn
      let a := p.ε / 16
      let s := min 1 (p.ρ/(2*p.G))
      have ha : 0 < a := div_pos hp.2.2.2.2.2.2 (by norm_num)
      have hG : 16*a ≤ p.G := by unfold a; linarith
      have hg₀ : (0:ℝ) < p.G := by linarith
      have hs₀ : s ∈ Set.Ioc (0:ℝ) 1 :=
        ⟨lt_min zero_lt_one (div_pos hp.2.2.2.2.1.1 (by positivity)),min_le_left _ _⟩
      have hw : 2*p.G*s ≤ p.ρ := by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have hc := PowerMarginCutRate.guarantee ha hG hp.2.2.1 hp.2.1.1 hs₀ hw hf hl
        (from_transfer hψ g (ν:Measure Ω) hg hs) w hm
      exact ⟨(PowerMarginCutRate.depth p.d a p.G s
        (LongTails.Algorithms.PowerMarginCuts.tune p.d a p.G s p.κ p.β) rfl).trans hn,
        hc.trans_eq (by unfold a; ring)⟩
    rw [ite_eq_right (fun hh => hcut hh.2),broad]
    rw [min_eq_right (le_of_not_ge hcut)] at hn
    have hr : (plan p).depth ≤ rankCost p := by
      rw [plan,ite_eq_right h]
      let a := p.ε / 16
      let L := levels p.d p.G a
      let A := 128*√p.d*L
      exact budget_bound p a A L (resolution p.G a L A)
    by_cases hb : 1 < p.β
    · rw [ite_eq_left hb] at hn
      by_cases hc : chordCost p ≤ rankCost p
      · rw [ite_eq_left ⟨hε,hb,hc⟩]
        rw [min_eq_right hc] at hn
        have h₂ := fraction_bounds hp
        have hu := local_model h₂.1 h₂.2 hp.2.2.2.2.1.2 hf hl hψ g (ν:Measure Ω) hg hs
        have ht := chord_bound hp hb hε hf hl hu w hm
        exact ⟨ht.1.trans hn,ht.2⟩
      · rw [ite_eq_right (fun hh => hc hh.2.2)]
        rw [min_eq_left (le_of_not_ge hc)] at hn
        exact ⟨hr.trans hn,h₁⟩
    · rw [ite_eq_right (fun hh => hb hh.2.1)]
      rw [ite_eq_right hb] at hn
      exact ⟨hr.trans hn,h₁⟩
  let out := fun s : (ℕ → I) × (ℕ → Ω) => play g u s.1 s.2
  have hout : Measurable out := measurable_play g hg u
  have heq : (fun s : (ℕ → I) × (ℕ → Ω) => execute O (optimize p) (fun _ => n) s.1 s.2) = out :=
    funext fun s => execute_eq g P (retract 0,retract 0) (retract 0) u s.1 s.2 n pair.1
  change spec.successful p f (fun s : (ℕ → I) × (ℕ → Ω) =>
    execute O (optimize p) (fun _ => n) s.1 s.2) _
  rw [heq]
  refine ⟨hout,w,hm,?_,?_⟩
  · change Integrable (fun s => F (out s)) ((Measure.infinitePi (fun _ : ℕ => (volume : Measure I))).prod (P : Measure (ℕ → Ω)))
    exact Integrable.of_bound (hF.comp hout).aestronglyMeasurable (2*p.G)
      (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hc _)
  · change (∫ s, F (out s) ∂((Measure.infinitePi (fun _ : ℕ => (volume : Measure I))).prod
      (P : Measure (ℕ → Ω)))) ≤ p.ε
    rw [hP]
    exact (play_integral g (ν : Measure Ω) hg u F hF hc).le.trans pair.2

end LongTails.Proofs.PowerMarginOutput

end

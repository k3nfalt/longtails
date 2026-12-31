import LongTails.Proofs.PowerMarginTunedPhase
import LongTails.Algorithms.PowerMarginPolicy
import LongTails.Proofs.PowerMarginGuarantee

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace
open LongTails.Algorithms.PowerMarginPolicy

namespace LongTails.Proofs.PowerMarginChordBound

open LongTails.Algorithms.PowerMarginTuning LongTails.Setups.PowerMarginConvex
open PowerMarginCalibration PowerMarginWindow PowerMarginLocalPhase PowerMarginLadder PowerMarginRegional
open PowerMarginStages PowerMarginAdvance PowerMarginRetry PowerMarginAttempt PowerMarginScreen

variable {d L m : ℕ} {a κ β H s D A E Δ r δ : ℝ}
open PowerMarginCalendar PowerMarginRange PowerMarginTrials PowerMarginLocal PowerMarginAccuracy

variable {p : Params}

lemma calibrated (hp : parameterRange p) (hβ : 1 < p.β) :
    Response p.κ p.β p.K (response p) := by
  obtain ⟨_,hb,hκ,hK,_⟩ := hp
  have ht : 0 < p.β-1 := by linarith
  have h : response p ≤ min (min (1/64) (p.κ/16))
      (min (p.κ/(8*p.K)) ((p.κ/(16*p.K))^(1/(p.β-1))/8)) := le_rfl
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_min_iff.mp h).1
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp (le_min_iff.mp h).2
  have ha : 0 < response p := by unfold response; positivity
  refine ⟨h₁,ha,hβ,hb.2.le,by linarith,?_,hK,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h₃
  · have hu := rpow_le_rpow (by positivity : 0 ≤ 8*response p)
      (show 8*response p ≤ (p.κ/(16*p.K))^(1/(p.β-1)) by linarith only [h₄]) ht.le
    rw [← Real.rpow_mul (by positivity),one_div,inv_mul_cancel₀ ht.ne',rpow_one] at hu
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hu

lemma fraction_bounds (hp : parameterRange p) :
    fraction p ∈ Set.Ioc (0:ℝ) 1 ∧ 2*p.G*fraction p ≤ min p.ρ p.z₀ := by
  have hG : 0 < (p.G:ℝ) := by exact_mod_cast hp.1
  have hr := hp.2.2.2.2.1.1
  have hz := hp.2.2.2.2.2.1.1
  exact ⟨⟨by unfold fraction; positivity,min_le_left _ _⟩,
    by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)⟩

lemma chord_bound (hp : parameterRange p) (hβ : 1 < p.β) (hε : p.ε < p.G)
    {f : Point p.d → ℝ} {P : Kernel (Pair p.d)}
    (hf : ConvexOn ℝ (Ball p.d) f) (hl : LipschitzOnWith p.G f (Ball p.d))
    (U : ∀ v : Ball p.d, ∃ φ, Model (moved (fraction p) v P) (shifted (fraction p) v f) φ p.κ p.β p.K)
    (w : Ball p.d) (hw : IsMinOn f (Ball p.d) w.val) :
    (chordPlan p).depth ≤ chordCost p ∧
    bill P 0 (fun v : Ball p.d => f v.val-f w.val) (chordPlan p) ≤ p.ε := by
  let a := response p
  let s := fraction p
  let D := s*p.ε/8
  let L := width p.d a s D
  let E := exp L
  have C := calibrated hp hβ
  obtain ⟨hs,h₁⟩ := fraction_bounds hp
  have hG : 0 < (p.G:ℝ) := by exact_mod_cast hp.1
  have he := hp.2.2.2.2.2.2
  have hs₀ : 0 < s := hs.1
  have ht : 2*p.G*s ≤ 1 := h₁.trans ((min_le_left _ _).trans hp.2.2.2.2.1.2)
  have hD : D ∈ Set.Ioc (0:ℝ) (1/8) := by
    unfold D
    exact ⟨by positivity,by nlinarith only [ht,mul_lt_mul_of_pos_left hε hs₀,hG,hs₀]⟩
  have hd : (1:ℝ) ≤ p.d := by exact_mod_cast (NeZero.one_le : 1 ≤ p.d)
  have ha : a ∈ Set.Ioc (0:ℝ) 1 := ⟨C.pos,C.small.trans (by norm_num)⟩
  have S := setup (L := L) (E := E) hd ha hs hD rfl rfl rfl
  have W (t : ℕ) (ht : t < stages D) := valid_stage S C (stage_param S ht).1 (stage_param S ht).2 U
  constructor
  · exact total_depth _ (fun t ht => (W t ht).depth)
  have hg (v : Ball p.d) := (bounded_gap hl (w := w) hw _ v.property).2
  have h₀ : s*(f (retract (0:Point p.d)).val-f w.val) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (hg _) hs₀.le).trans (by linarith)
  have hE : 0 < E := exp_pos _
  refine final_bill hs hf (by positivity : 0 ≤ 1/E^128) h₀ (fun t ht => ⟨rfl,W t ht⟩)
    (by positivity : 0 < (2:ℝ)*p.G) he hg ?_ ?_
  · rw [div_le_iff₀ (by positivity)]
    have h := (div_le_iff₀ (by have := hD.1; positivity)).mp (times S).1
    unfold D s at h
    linarith only [h]
  · apply (mul_le_mul_of_nonneg_left (final_error S) (by positivity : 0 ≤ (2:ℝ)*p.G)).trans
    unfold D
    linarith only [he,mul_le_mul_of_nonneg_right ht he.le]

end LongTails.Proofs.PowerMarginChordBound

namespace LongTails.Proofs.PowerMarginChordBound

open LongTails.Algorithms.PowerMarginTuning LongTails.Setups.PowerMarginConvex
open LongTails.Algorithms.PowerMarginParameters PowerMarginRange

lemma ceil_le_twice {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x :=
  (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le.trans (by linarith)

lemma rounded {d L : ℕ} {s c D : ℝ} (hd : (1:ℝ) ≤ d) (hL : (1:ℝ) ≤ L)
    (hs : s ∈ Set.Ioc (0:ℝ) 1) (hc : c ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) (1/8)) :
    stages D*(steps s c*(11*(8192*L)^2*(count d L c D * block d L c D))) ≤
      ⌈2^35*log (1/D)*(L:ℝ)^18*d*(d+1/(c^86*D^4))/(s*c^118*D^4)⌉₊ := by
  have h₁ := hs.1
  have h₂ := hc.1
  have h₃ := hD.1
  have h₄ : D ≤ 1 := by linarith [hD.2]
  have h₅ : 1 ≤ 1/(2*D) := (le_div_iff₀ (by positivity)).mpr (by linarith [hD.2])
  have hl := Real.log_two_gt_d9
  have hu : 0 < log 2 := by linarith
  have hy : (stages D:ℝ) ≤ 2*log (1/D) := by
    have hx := Nat.ceil_lt_add_one (div_nonneg (log_nonneg h₅) hu.le)
    unfold stages
    apply hx.le.trans
    rw [← le_sub_iff_add_le,div_le_iff₀ hu,show 1/(2*D) = (1/D)/2 by ring,
      log_div (by positivity) (by norm_num)]
    have hz := log_nonneg ((le_div_iff₀ h₃).mpr (by linarith) : 1 ≤ 1/D)
    nlinarith
  have hn : (steps s c:ℝ) ≤ 2*(2/(s*c^24)) := by
    apply ceil_le_twice
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (mul_le_of_le_one_right h₁.le (pow_le_one₀ h₂.le hc.2)).trans (by linarith [hs.2])
  have hr : (count d L c D:ℝ) ≤ 2*((L:ℝ)^14*d/(c^94*D^4)) := by
    apply ceil_le_twice
    rw [le_div_iff₀ (by positivity),one_mul]
    exact ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ h₃.le h₄)).trans
      (pow_le_one₀ h₂.le hc.2)).trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) hd)
  have hb : (block d L c D:ℝ) ≤ 2*((L:ℝ)^2*(d+1/(c^86*D^4))) :=
    ceil_le_twice (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL)
      (hd.trans (le_add_of_nonneg_right (by positivity))))
  have hg := (Nat.cast_nonneg (α := ℝ) _).trans hy
  rw [← Nat.cast_le (α := ℝ)]
  apply le_trans _ (Nat.le_ceil _)
  push_cast
  refine le_trans (b := 2*log (1/D)*(2*(2/(s*c^24))*(11*(8192*(L:ℝ))^2*
      (2*((L:ℝ)^14*d/(c^94*D^4))*(2*((L:ℝ)^2*(d+1/(c^86*D^4)))))))) (by gcongr) ?_
  have hz : 0 ≤ log (1/D) := by linarith
  field_simp
  linarith only [hz]

lemma compact_cost {p : Params} (hp : parameterRange p) (hβ : 1 < p.β) (hε : p.ε < p.G) :
    let s := fraction p
    let c := response p
    let D := s*p.ε/8
    let L := width p.d c s D
    chordCost p ≤ ⌈2^35*log (1/D)*(L:ℝ)^18*p.d*(p.d+1/(c^86*D^4))/(s*c^118*D^4)⌉₊ := by
  intro s c D L
  obtain ⟨hs,h₁⟩ := fraction_bounds hp
  have C := calibrated hp hβ
  have he := hp.2.2.2.2.2.2
  have hs₀ : 0 < s := hs.1
  have ht : 2*p.G*s ≤ 1 := h₁.trans ((min_le_left _ _).trans hp.2.2.2.2.1.2)
  have hD : D ∈ Set.Ioc (0:ℝ) (1/8) := by
    unfold D
    exact ⟨by positivity,by linarith only [ht,mul_lt_mul_of_pos_left hε hs₀]⟩
  have hd : (1:ℝ) ≤ p.d := by exact_mod_cast (NeZero.one_le : 1 ≤ p.d)
  have hc : c ∈ Set.Ioc (0:ℝ) 1 := ⟨C.pos,C.small.trans (by norm_num)⟩
  have S := setup (L := L) hd hc hs hD rfl rfl rfl
  exact rounded hd (by linarith [S.side] : (1:ℝ) ≤ L) hs hc hD

end LongTails.Proofs.PowerMarginChordBound

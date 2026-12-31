import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Proofs.PowerMarginCounts

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginPrecision

open LongTails.Algorithms.PowerMarginTuning LongTails.Setups.PowerMarginConvex
open PowerMarginCalibration PowerMarginWindow PowerMarginLocalPhase PowerMarginLadder PowerMarginRegional
open PowerMarginStages PowerMarginAdvance PowerMarginRetry PowerMarginAttempt PowerMarginScreen

variable {d L m : ℕ} {a κ β H s D A E Δ r δ : ℝ}
open PowerMarginRange
variable (S : Scale d L a s D A E)
open PowerMarginCounts
variable {R B : ℕ} (Z : Sizes d L R B a D A E)

lemma lower {x y : ℝ} {i j : ℕ} (_hE : 0 < E) (hx : 1 ≤ E^i*x) (hy : 1 ≤ E^j*y) :
    1 ≤ E^(i+j)*(x*y) := by
  rw [pow_add,mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le hx hy

lemma raise {x : ℝ} {i : ℕ} (hx : 1 ≤ E^i*x) (n : ℕ) : 1 ≤ E^(i*n)*x^n := by
  rw [pow_mul,← mul_pow]
  exact one_le_pow₀ hx

include S in
lemma precision {u : ℝ} (hΔ : D ≤ Δ) (hr : a^15*(1/A)*Δ ≤ r)
    (hu : a^15*Δ ≤ u) :
    1/(mesh L:ℝ) ≤ a^3*r ∧
    8*A*(1/(mesh L:ℝ)) ≤ a^4*(1/(A*L^3))*r^2/256 ∧
    1/(mesh L:ℝ) ≤ a^6*u ∧
    8*A*(1/(mesh L:ℝ)) ≤ a^15*(1/(A*L^3))*u^2/4 ∧
    2 < (2:ℝ)^(8192*L)*(a*r) := by
  have hl := S.side
  have h₁ := S.logL
  have he : 1 ≤ E := by linarith
  have hE : 0 < E := by linarith
  have hA : 0 < A := by linarith [S.large]
  have hL : (0:ℝ) < L := by linarith
  have ha : 1 ≤ E^1*a := by simpa using S.loga
  have ht : 1 ≤ E^1*Δ := by rw [pow_one]; exact S.logD.trans (by gcongr)
  have hs : 1 ≤ E^3*(1/A) := by rw [← mul_div_assoc,mul_one,le_div_iff₀ hA,one_mul]; exact S.logA
  have hv : 1 ≤ E^6*(1/(A*L^3)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul,show E^6 = E^3*E^3 by ring]
    exact mul_le_mul S.logA (pow_le_pow_left₀ (by positivity) S.logL 3) (by positivity) (by positivity)
  have hw : 1 ≤ E^19*r := (lower hE (lower hE (raise ha 15) hs) ht).trans
    (mul_le_mul_of_nonneg_left hr (by positivity))
  have hy : 1 ≤ E^16*u := (lower hE (raise ha 15) ht).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have hd (x : ℝ) (i : ℕ) (hi : i ≤ 100) (hx : 1 ≤ E^i*x) : 1/(mesh L:ℝ) ≤ x := by
    apply (tiny S).trans
    rw [div_le_iff₀ (by positivity),mul_comm]
    have hx₀ : 0 ≤ x := nonneg_of_mul_nonneg_right (by linarith only [hx] : 0 ≤ E^i*x)
      (by positivity)
    exact hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ he hi) hx₀)
  have hb (x : ℝ) (i : ℕ) (hi : i+4 ≤ 100) (hx : 1 ≤ E^i*x) (c : ℝ) (hc : 0 < c)
      (hc' : c ≤ 256) : 8*A*(1/(mesh L:ℝ)) ≤ x/c := by
    have hq : 1 ≤ E^4*(1/(8*A*c)) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul,show E^4 = E^3*E by ring]
      rw [show 8*A*c = A*(8*c) by ring]
      exact mul_le_mul S.logA (by linarith) (by positivity) (by positivity)
    have hh := hd _ _ hi (lower hE hx hq)
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*A)).trans
    field_simp
    exact le_rfl
  refine ⟨hd _ _ (by decide : 1*3+19 ≤ 100) (lower hE (raise ha 3) hw),
    hb _ _ (by decide : 1*4+6+19*2+4 ≤ 100) (lower (i := 10) (j := 38) hE (lower (i := 4) (j := 6) hE (raise ha 4) hv) (raise hw 2))
      _ (by norm_num) le_rfl,
    hd _ _ (by decide : 1*6+16 ≤ 100) (lower hE (raise ha 6) hy),
    hb _ _ (by decide : 1*15+6+16*2+4 ≤ 100) (lower (i := 21) (j := 32) hE (lower (i := 15) (j := 6) hE (raise ha 15) hv) (raise hy 2))
      _ (by norm_num) (by norm_num),?_⟩
  have hc : 1 ≤ E^20*(a*r) := lower hE ha hw
  have hq : E^21 ≤ (2:ℝ)^(8192*L) := by
    rw [S.expn,← exp_nat_mul,← log_le_log_iff (by positivity) (by positivity),log_exp,log_pow]
    push_cast
    have hh := Real.log_two_gt_d9
    nlinarith
  have har : 0 < a*r := pos_of_mul_pos_right (by linarith only [hc] : 0 < E^20*(a*r)) (by positivity)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hq har.le)
  rw [show E^21 = E*E^20 by ring,mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left hc hE.le,hl,h₁]

end LongTails.Proofs.PowerMarginPrecision

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginTailBudget

open LongTails.Algorithms.PowerMarginTuning LongTails.Setups.PowerMarginConvex
open PowerMarginCalibration PowerMarginWindow PowerMarginLocalPhase PowerMarginLadder PowerMarginRegional
open PowerMarginStages PowerMarginAdvance PowerMarginRetry PowerMarginAttempt PowerMarginScreen

variable {d L m : ℕ} {a κ β H s D A E Δ r δ : ℝ}
open PowerMarginRange
variable (S : Scale d L a s D A E)
open PowerMarginCounts
variable {R B : ℕ} (Z : Sizes d L R B a D A E)

include S in
lemma risk (hR : (R:ℝ) ≤ E^115) (e : ℝ) (he : e = 2*exp (-512*L))
    (j : ℕ) (hj : j = 8192*L) :
    0 ≤ e ∧ e ≤ 1/4 ∧ 2*R*e ≤ 1 ∧
    j*((1/2:ℝ)^j+2*(2*R*e)+j*e+(9/10:ℝ)^j+2*j*e)+3*e ≤ 1/E^128 := by
  have hl := S.side
  have h₁ := S.logL
  have he₁ : 1 ≤ E := by linarith
  have he₀ : 0 < E := by linarith
  have ht : 65536 ≤ E^115 := by linarith [le_self_pow₀ he₁ (by decide : 115 ≠ 0)]
  have hx : e = 2/E^512 := by
    rw [he,S.expn,← exp_nat_mul,neg_mul,exp_neg,div_eq_mul_inv]
    norm_num
  have h₀ : 0 ≤ e := by rw [hx]; positivity
  have hq : e*E^512 = 2 := (eq_div_iff (by positivity)).mp hx
  have hJ : (j:ℝ) ≤ E^2 := by
    rw [hj,sq]
    push_cast
    gcongr
    linarith
  have hJ' := hJ.trans (pow_le_pow_right₀ he₁ (by decide : 2 ≤ 115))
  have hv : (9/10:ℝ)^j ≤ e := by
    have hh : (9/10:ℝ) ≤ exp (-1/10) := by linarith [add_one_le_exp (-1/10)]
    apply (pow_le_pow_left₀ (by norm_num) hh j).trans
    rw [← exp_nat_mul,hj,he]
    push_cast
    refine le_trans (exp_le_exp.mpr ?_) (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2))
    linarith
  have hu : (1/2:ℝ)^j ≤ e := (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/2:ℝ) ≤ 9/10) _).trans hv
  have hb : E^115*e ≤ 1/8 := by
    have hh : 16*E^115 ≤ E^512 := by
      rw [show E^512 = E^397*E^115 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith [le_self_pow₀ he₁ (by decide : 397 ≠ 0)]) (by positivity)
    linarith only [hq,mul_le_mul_of_nonneg_right hh h₀]
  have hf := mul_le_mul_of_nonneg_right hR h₀
  have hi := mul_le_mul_of_nonneg_right hJ' h₀
  have hg : e ≤ E^115*e := le_mul_of_one_le_left h₀ (by linarith)
  refine ⟨h₀,by linarith only [hg,hb],by linarith only [hf,hb],?_⟩
  have hc : (1/2:ℝ)^j+2*(2*R*e)+j*e+(9/10:ℝ)^j+2*j*e ≤ 10*E^115*e := by
    linarith only [hi,hf,hg,hv,hu,h₀]
  have hd : (j:ℝ)*((1/2:ℝ)^j+2*(2*R*e)+j*e+(9/10:ℝ)^j+2*j*e)+3*e ≤
      16*E^117*e := by
    have hh := mul_le_mul hJ hc (by positivity) (by positivity)
    have hk : e ≤ E^117*e := le_mul_of_one_le_left h₀ (one_le_pow₀ he₁)
    linarith only [hh,hk,h₀]
  apply hd.trans
  rw [le_div_iff₀ (by positivity)]
  have hk : 32*E^245 ≤ E^512 := by
    rw [show E^512 = E^267*E^245 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [le_self_pow₀ he₁ (by decide : 267 ≠ 0)]) (by positivity)
  linarith only [hq,mul_le_mul_of_nonneg_right hk h₀]

end LongTails.Proofs.PowerMarginTailBudget

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginTunedPhase

open LongTails.Algorithms.PowerMarginTuning LongTails.Setups.PowerMarginConvex
open PowerMarginCalibration PowerMarginWindow PowerMarginLocalPhase PowerMarginLadder PowerMarginRegional
open PowerMarginStages PowerMarginAdvance PowerMarginRetry PowerMarginAttempt PowerMarginScreen

variable {d L m : ℕ} {a κ β H s D A E Δ r δ : ℝ}
open PowerMarginRange
variable (S : Scale d L a s D A E)
open PowerMarginCounts
variable {R B : ℕ} (Z : Sizes d L R B a D A E)
open PowerMarginTailBudget PowerMarginPrecision PowerMarginCapacities
variable (C : Response κ β H a) (hΔ : D ≤ Δ) (hΔ' : Δ ≤ 1)

include S Z C hΔ hΔ' in
lemma tuned (K : ℕ) :
    Phase (Design.mk L K (1/A) (1/(A*L^3)) a κ β Δ (R*B) B (R*B) R
      (8192*L) (8192*L) (8192*L)) A (1/(mesh L)) (2*exp (-512*L)) (8192*L) := by
  have ha := S.aPos
  have hau := S.aSmall
  have hA : 1 ≤ A := by linarith [S.side,S.large]
  have hA₀ : 0 < A := by linarith
  have hL : (0:ℝ) < L := by linarith [S.side]
  have hD := S.dPos
  have hd : 0 < Δ := by linarith
  have hu : 1/A ≤ 1 := (div_le_iff₀ hA₀).mpr (by linarith)
  obtain ⟨he,h₁,h₂,_⟩ := risk S Z.tiny _ rfl _ rfl
  let r₀ := a^15*(1/A)*Δ
  have hmin : 0 < r₀ := by unfold r₀; positivity
  have h₃ : a^23*(1/A)*D ≤ a*r₀ := by
    unfold r₀
    rw [show a*(a^15*(1/A)*Δ) = a^16*(1/A)*Δ by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le hau
      (by decide : 16 ≤ 23)) (by positivity)) hΔ hD.le (by positivity)
  have large (t : ℝ) (ht : 0 ≤ t) : t ≤ 2*t/a := by
    rw [le_div_iff₀ ha]
    nlinarith
  have h₄ (r : ℝ) (hr : r₀ ≤ r) : a^23*(1/A)*D ≤ 2*r/a :=
    (h₃.trans (mul_le_of_le_one_left hmin.le hau)).trans (hr.trans (large _ (hmin.le.trans hr)))
  have h₅ : a^23*(1/A)*D ≤ a^23*Δ :=
    mul_le_mul (mul_le_of_le_one_right (by positivity) hu) hΔ hD.le (by positivity)
  have prec := precision S hΔ (le_refl r₀) (le_refl (a^15*Δ))
  refine ⟨⟨hd,he,fun r hr => all_sample S Z C (h₄ _ hr),?_⟩,
    prec.2.2.2.2.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hmin.le hau) (by positivity)),
    all_sample S Z C (h₅.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ha.le hau (by decide : 12 ≤ 23)) hd.le)),
    all_sample S Z C h₅⟩
  intro n f x z h r U hr _ hcase
  change r₀ ≤ r at hr
  change x.val = 0 ∨ a^15*Δ ≤ r at hcase
  have hpos := hmin.trans_le hr
  have hq := precision S hΔ hr (le_refl (a^15*Δ))
  refine ⟨U.gap,?_,?_,all_sample S Z C (h₄ r hr),
    all_sample S Z C (h₃.trans (mul_le_mul_of_nonneg_left hr ha.le)),
    he,h₁,⟨h₂,Z.many⟩,hq.2.2.2.2.le⟩
  · intro low
    exact ⟨⟨low.1,U.gap,low.2.le,hd,hΔ',hq.1,hq.2.1⟩,
      Nat.mul_pos (by have := Z.many; omega) Z.pos,boost_size S Z hΔ hr⟩
  · intro high
    have hw (hx : x.val = 0) : a^3*Δ ≤ min r Δ := le_min
      (le_of_not_gt (fun h => high ⟨hx,h⟩))
      (mul_le_of_le_one_left hd.le (pow_le_one₀ ha.le hau))
    have hw' : a^15*Δ ≤ min r Δ := by
      rcases hcase with hx|hh
      · exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le hau
          (by decide : 3 ≤ 15)) hd.le).trans (hw hx)
      · exact le_min hh (mul_le_of_le_one_left hd.le (pow_le_one₀ ha.le hau))
    have hw'' : a^15*D ≤ min r Δ := (mul_le_mul_of_nonneg_left hΔ (by positivity)).trans hw'
    have hh := precision S hΔ hr hw'
    have hc : a^21*D ≤ a^6*min r Δ := by
      rw [show a^21*D = a^6*(a^15*D) by ring]
      exact mul_le_mul_of_nonneg_left hw'' (by positivity)
    have hc' : a^21*D ≤ 2*r/a := hc.trans (((mul_le_of_le_one_left
      (le_min hpos.le hd.le) (pow_le_one₀ ha.le hau)).trans (min_le_left _ _)).trans (large r hpos.le))
    refine ⟨⟨hd,hΔ',hh.2.2.1,hh.2.2.2.1,Z.pos,big S Z.batch,?_⟩,?_,
      group_sample S Z C hc',group_sample S Z C hc⟩
    · change 128*(2*(L:ℝ))^2 ≤ R*(a^15*(1/(A*L^3))*(min r Δ)^2/4)^2
      apply (duration S Z).trans
      gcongr
    · change h ≤ a^7*min r Δ
      rcases U.gain with h|⟨hx,h⟩
      · apply h.trans
        change a^22*Δ ≤ _
        rw [show a^22*Δ = a^7*(a^15*Δ) by ring]
        exact mul_le_mul_of_nonneg_left hw' (by positivity)
      · apply h.trans
        change a^10*Δ ≤ _
        rw [show a^10*Δ = a^7*(a^3*Δ) by ring]
        exact mul_le_mul_of_nonneg_left (hw hx) (by positivity)

end LongTails.Proofs.PowerMarginTunedPhase

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginCalendar

open LongTails.Algorithms.PowerMarginTuning LongTails.Setups.PowerMarginConvex
open PowerMarginCalibration PowerMarginWindow PowerMarginLocalPhase PowerMarginLadder PowerMarginRegional
open PowerMarginStages PowerMarginAdvance PowerMarginRetry PowerMarginAttempt PowerMarginScreen

variable {d L m : ℕ} {a κ β H s D A E Δ r δ : ℝ}
open PowerMarginRange
variable (S : Scale d L a s D A E)
open PowerMarginCounts
variable {R B : ℕ} (Z : Sizes d L R B a D A E)
open PowerMarginTailBudget PowerMarginPrecision PowerMarginCapacities
variable (C : Response κ β H a) (hΔ : D ≤ Δ) (hΔ' : Δ ≤ 1)
open PowerMarginTrials PowerMarginLocal PowerMarginFineGrid PowerMarginTunedPhase

include S in
lemma times : 1/(2*D) ≤ (2:ℝ)^stages D ∧ (2:ℝ)^stages D ≤ 1/D ∧ (stages D:ℝ) ≤ E := by
  have hD := S.dPos
  have hl := S.side
  have h₁ := S.logL
  have hx : 1 ≤ 1/(2*D) := (le_div_iff₀ (by positivity)).mpr (by linarith [S.dSmall])
  have hlog := Real.log_two_gt_d9
  have h₂ : 0 < log 2 := by linarith
  have hh : log (1/(2*D))/log 2 ≤ (stages D:ℝ) := Nat.le_ceil _
  have hh' : (stages D:ℝ) < log (1/(2*D))/log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (log_nonneg hx) h₂.le)
  have ht : (stages D:ℝ)-1 < log (1/(2*D))/log 2 := by linarith
  have hv := (lt_div_iff₀ h₂).mp ht
  have hu : (2:ℝ)^stages D ≤ 1/D := by
    have hr : (2:ℝ)^stages D ≤ 2*(1/(2*D)) := by
      rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_mul (by norm_num) (by positivity)]
      linarith
    convert hr using 1
    field_simp
  refine ⟨?_,hu,?_⟩
  · rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
    exact (div_le_iff₀ h₂).mp hh
  · have hle (k : ℕ) : (k:ℝ) ≤ (2:ℝ)^k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.cast_succ,pow_succ]
        linarith [one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 2)]
    exact (hle _).trans (hu.trans ((div_le_iff₀ hD).mpr S.logD))

include S in
lemma stage_param {t : ℕ} (ht : t < stages D) :
    D ≤ (1:ℝ)/2^(t+1) ∧ (1:ℝ)/2^(t+1) ≤ 1 := by
  have h := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht).trans (times S).2.1
  rw [le_div_iff₀ S.dPos,mul_comm] at h
  exact ⟨(le_div_iff₀ (by positivity)).mpr h,(div_le_iff₀ (by positivity)).mpr
    (by rw [one_mul]; apply one_le_pow₀; norm_num)⟩

include S in
lemma final_error : (stages D:ℝ)*(steps s a*(1/E^128)) ≤ D := by
  have hs := S.sPos
  have ha := S.aPos
  have hE : 2 ≤ E := by linarith [S.logL,S.side]
  have he : 1 ≤ E := by linarith
  have he₀ : 0 < E := by linarith
  have hD := S.dPos
  have hh : 2/(s*a^24) ≤ 2*E^25 := by
    rw [div_le_iff₀ (by positivity),show 2*E^25*(s*a^24) = 2*(E*s*(E*a)^24) by ring]
    exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le S.logs
      (one_le_pow₀ S.loga))
  have hu : (steps s a:ℝ) ≤ E^27 := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2/(s*a^24))).le.trans
    rw [show E^27 = E^25*E^2 by ring]
    nlinarith only [hh,one_le_pow₀ (n := 25) he,
      mul_le_mul_of_nonneg_left (show 4 ≤ E^2 by nlinarith) (pow_nonneg he₀.le 25)]
  have ht := (times S).2.2
  apply le_trans (b := E*(E^27*(1/E^128))) (by gcongr)
  apply le_trans _ ((div_le_iff₀ he₀).mpr (by rw [mul_comm]; exact S.logD) : 1/E ≤ D)
  field_simp
  exact one_le_pow₀ he

include S C hΔ hΔ' in
lemma valid_stage {p : Kernel (Pair d)} {f : Point d → ℝ}
    (U : ∀ v : Ball d, ∃ φ, Model (moved s v p) (shifted s v f) φ κ β H) :
    Works d p f s (LongTails.Algorithms.PowerMarginTuning.schedule d L κ β a D Δ) (8192*L) (steps s a)
      (11*(8192*L)^2*(count d L a D * block d L a D)) (1/E^128) := by
  have Z := sizes S
  have hs := S.sPos
  have ha := S.aPos
  have hj : 1 ≤ 8192*L := by
    have hl : (1:ℝ) ≤ L := by linarith [S.side]
    have : 1 ≤ L := by exact_mod_cast hl
    omega
  refine ⟨?_,(div_le_iff₀ (by positivity : 0 < s*a^24)).mp (Nat.le_ceil _),A,1/(mesh L),
    2*exp (-512*L),H,1024*L^2,mesh L,?_,?_,C,?_,U⟩
  · simp only [charge,LongTails.Algorithms.PowerMarginTuning.schedule,cost]
    generalize count d L a D = r
    generalize block d L a D = b
    generalize 8192*L = j at *
    have hu := mul_le_mul_of_nonneg_right (show 1 ≤ j^2 from one_le_pow₀ hj) (Nat.zero_le (r*b))
    nlinarith only [hu]
  · unfold LongTails.Algorithms.PowerMarginTuning.schedule
    rw [← S.rad]
    exact tuned S Z C hΔ hΔ' _
  · exact (risk S Z.tiny _ rfl _ rfl).2.2.2
  · unfold LongTails.Algorithms.PowerMarginTuning.schedule
    rw [← S.rad]
    exact grid S rfl rfl

end LongTails.Proofs.PowerMarginCalendar

end

import LongTails.Algorithms.PowerMarginPolicy
import LongTails.Proofs.PowerMarginStages

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginRange

open LongTails.Algorithms.PowerMarginTuning LongTails.Setups.PowerMarginConvex
open PowerMarginCalibration PowerMarginWindow PowerMarginLocalPhase PowerMarginLadder PowerMarginRegional
open PowerMarginStages PowerMarginAdvance PowerMarginRetry PowerMarginAttempt PowerMarginScreen

variable {d L m : ℕ} {a κ β H s D A E Δ r δ : ℝ}

structure Scale (d L : ℕ) (a s D A E : ℝ) : Prop where
  aPos : 0 < a
  aSmall : a ≤ 1
  sPos : 0 < s
  sSmall : s ≤ 1
  dPos : 0 < D
  dSmall : D ≤ 1/8
  dim : (1:ℝ) ≤ d
  side : (65536:ℝ) ≤ L
  rad : A = 128*√d*L
  large : (L:ℝ) ≤ A
  expn : E = exp L
  logL : (L:ℝ) ≤ E
  logd : (d:ℝ) ≤ E
  logA : A ≤ E^3
  loga : 1 ≤ E*a
  logs : 1 ≤ E*s
  logD : 1 ≤ E*D

lemma setup (hd : (1:ℝ) ≤ d) (ha : a ∈ Set.Ioc (0:ℝ) 1) (hs : s ∈ Set.Ioc (0:ℝ) 1)
    (hD : D ∈ Set.Ioc (0:ℝ) (1/8)) (hL : L = width d a s D)
    (hA : A = 128*√d*L) (hE : E = exp L) : Scale d L a s D A E := by
  have ha₀ := ha.1
  have hs₀ := hs.1
  have hD₀ := hD.1
  have ht : a*s*D ≤ 1 := by
    simpa using mul_le_mul (mul_le_mul ha.2 hs.2 hs₀.le (by norm_num)) (show D ≤ 1 by
      linarith [hD.2]) hD₀.le (by norm_num)
  have hx : 1 ≤ (d:ℝ)/(a*s*D) := (le_div_iff₀ (by positivity)).mpr
    (by rw [one_mul]; exact ht.trans hd)
  have hy : 65536 + log (d/(a*s*D)) ≤ (L:ℝ) := by rw [hL]; apply Nat.le_ceil
  have hl : (65536:ℝ) ≤ L := by linarith only [hy,log_nonneg hx]
  have hu : (d:ℝ) ≤ E*(a*s*D) := (div_le_iff₀ (by positivity)).mp (by
    rw [hE]; exact (log_le_iff_le_exp (by linarith)).mp (by linarith only [hy]))
  have hE₀ : 0 < E := hE.symm ▸ exp_pos _
  have hEL : (L:ℝ) ≤ E := by linarith only [hE,add_one_le_exp L]
  have hEd : (d:ℝ) ≤ E := hu.trans (mul_le_of_le_one_right hE₀.le ht)
  have hEa : √d ≤ E := sqrt_le_iff.mpr ⟨hE₀.le,hEd.trans (by nlinarith)⟩
  have hAs : (L:ℝ) ≤ A := by
    rw [hA]
    exact le_mul_of_one_le_left (by positivity) (by linarith only [one_le_sqrt.mpr hd])
  have hb := hd.trans hu
  refine ⟨ha₀,ha.2,hs₀,hs.2,hD₀,hD.2,hd,hl,hA,hAs,hE,hEL,hEd,?_,?_,?_,?_⟩
  · rw [hA,show E^3 = E*E*E by ring]
    gcongr; linarith
  · refine hb.trans (mul_le_mul_of_nonneg_left ?_ hE₀.le)
    exact (mul_le_of_le_one_right (by positivity) (by linarith [hD.2])).trans
      (mul_le_of_le_one_right ha₀.le hs.2)
  · refine hb.trans (mul_le_mul_of_nonneg_left ?_ hE₀.le)
    exact (mul_le_of_le_one_right (by positivity) (by linarith [hD.2])).trans
      (mul_le_of_le_one_left hs₀.le ha.2)
  · exact hb.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hD₀.le
      ((mul_le_of_le_one_right ha₀.le hs.2).trans ha.2)) hE₀.le)

variable (S : Scale d L a s D A E)

include S in
lemma mesh_bounds : E^100 ≤ (mesh L:ℝ) ∧ (mesh L:ℝ) ≤ E^101 := by
  have h : 2 ≤ E := by linarith [S.logL,S.side]
  have he : exp (100*L) = E^100 := by
    rw [S.expn,← exp_nat_mul]; norm_num
  unfold mesh
  rw [he]
  constructor
  · apply Nat.le_ceil
  have h₀ := one_le_pow₀ (n := 100) (show 1 ≤ E by linarith)
  apply (Nat.ceil_lt_add_one (by linarith : 0 ≤ E^100)).le.trans
  rw [pow_succ]
  nlinarith only [h₀,mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ E^100)]

include S in
lemma tiny : 1/(mesh L:ℝ) ≤ 1/E^100 := by
  have h : 0 < E := by linarith [S.logL,S.side]
  exact one_div_le_one_div_of_le (by positivity) (mesh_bounds S).1

end LongTails.Proofs.PowerMarginRange

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginFineGrid

open LongTails.Algorithms.PowerMarginTuning LongTails.Setups.PowerMarginConvex
open PowerMarginCalibration PowerMarginWindow PowerMarginLocalPhase PowerMarginLadder PowerMarginRegional
open PowerMarginStages PowerMarginAdvance PowerMarginRetry PowerMarginAttempt PowerMarginScreen

variable {d L m : ℕ} {a κ β H s D A E Δ r δ : ℝ}
open PowerMarginRange
variable (S : Scale d L a s D A E)

include S in
lemma grid {K : ℕ} (hm : m = mesh L) (hK : K = ⌈A*(m:ℝ)^2*√d⌉₊) :
    GridData d L K m A (1/m) (1/A) (1/(A*L^3)) (1024*L^2) := by
  have h₀ := S.side
  have h₁ := S.logL
  have h₂ := S.large
  have h₃ := S.dim
  have hl : (0:ℝ) < L := by linarith
  have hd : (0:ℝ) < d := by linarith
  have hA : 0 < A := by linarith
  have hE : 0 < E := by linarith
  have hE₁ : 1 ≤ E := by linarith
  have hm₀ : E^100 ≤ (m:ℝ) := hm.symm ▸ (mesh_bounds S).1
  have hm₁ : (m:ℝ) ≤ E^101 := hm.symm ▸ (mesh_bounds S).2
  have hm₂ : (16:ℝ) ≤ m := by linarith only [h₀,h₁,hm₀,le_self_pow₀ hE₁ (by decide : 100 ≠ 0)]
  have hm₃ : (0:ℝ) < m := by linarith
  have hk : A*m^2*√d ≤ K := by rw [hK]; apply Nat.le_ceil
  have hk' : (0:ℝ) < K := lt_of_lt_of_le (by positivity) hk
  refine ⟨⟨by linarith,S.rad.ge,by linarith,by exact_mod_cast hk',
    by exact_mod_cast (show (1:ℝ) ≤ m by linarith),
    (div_le_iff₀ hm₃).mpr (by linarith),by field_simp; exact le_rfl,?_,?_⟩,
    one_div_le_one_div_of_le (by norm_num) hm₂,by positivity,?_,by positivity,
    by positivity,?_,?_,?_⟩
  · rw [← mul_div_assoc,mul_one,le_div_iff₀ hm₃]
    convert hk using 1
    ring
  · have hx : √d ≤ E := sqrt_le_iff.mpr ⟨hE.le,S.logd.trans (by nlinarith)⟩
    have hK' : (K:ℝ) ≤ E^207 := by
      rw [hK]
      have hu : A*m^2*√d ≤ E^206 := by
        rw [show E^206 = E^3*(E^101)^2*E by ring]
        gcongr
        exact S.logA
      apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ A*m^2*√d)).le.trans
      rw [pow_succ]
      nlinarith only [hu,one_le_pow₀ (n := 206) hE₁,
        mul_le_mul_of_nonneg_left (show 2 ≤ E by linarith) (pow_nonneg hE.le 206)]
    have hp : (2:ℝ)*L*K+1 ≤ E^210 := by
      have hu : (2:ℝ)*L*K ≤ E^209 := by
        rw [show E^209 = E*E*E^207 by ring]
        gcongr; linarith
      rw [pow_succ]
      nlinarith only [hu,one_le_pow₀ (n := 209) hE₁,
        mul_le_mul_of_nonneg_left (show 2 ≤ E by linarith) (pow_nonneg hE.le 209)]
    have hb : m^2*(d:ℝ)*(2*L*K+1)*2 ≤ E^414 := by
      rw [show E^414 = (E^101)^2*E*E^210*E by ring]
      gcongr <;> first | exact S.logd | linarith
    have he : E^414 ≤ exp ((L:ℝ)^2/8) := by
      rw [S.expn,← exp_nat_mul]
      push_cast
      exact exp_le_exp.mpr (by nlinarith)
    rw [neg_div,exp_neg,le_div_iff₀ hm₃]
    field_simp
    linarith only [hb,he]
  · rw [one_div,inv_mul_le_iff₀ hA,S.rad]
    nlinarith only [show 0 ≤ √d*L by positivity]
  · rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  · field_simp
    have hu := mul_le_mul_of_nonneg_right h₀ (sq_nonneg (L:ℝ))
    nlinarith only [hu,one_le_pow₀ (n := 2) (show (1:ℝ) ≤ L by linarith)]
  · have he : m^2*(64:ℝ) ≤ E^256 := by
      apply le_trans _ (pow_le_pow_right₀ hE₁ (by decide : 203 ≤ 256))
      rw [show E^203 = (E^101)^2*E by ring]
      gcongr; linarith
    rw [show 2*(1/(8*(L:ℝ))*(1024*L^2)) = 256*L by field_simp; ring,
      exp_neg,le_div_iff₀ hm₃]
    rw [S.expn,← exp_nat_mul] at he
    push_cast at he
    field_simp
    linarith only [he]

end LongTails.Proofs.PowerMarginFineGrid

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginCounts

open LongTails.Algorithms.PowerMarginTuning LongTails.Setups.PowerMarginConvex
open PowerMarginCalibration PowerMarginWindow PowerMarginLocalPhase PowerMarginLadder PowerMarginRegional
open PowerMarginStages PowerMarginAdvance PowerMarginRetry PowerMarginAttempt PowerMarginScreen

variable {d L m : ℕ} {a κ β H s D A E Δ r δ : ℝ}
open PowerMarginRange
variable (S : Scale d L a s D A E)

structure Sizes (d L R B : ℕ) (a D A E : ℝ) : Prop where
  iter : (L:ℝ)^14*d ≤ R*(a^94*D^4)
  tiny : (R:ℝ) ≤ E^115
  many : 8 ≤ R
  batch : (L:ℝ)^2*d ≤ B
  tests : (L:ℝ)^2 ≤ B*(a^86*D^4)
  pos : 0 < B
  product : (L:ℝ)^16*d^2 ≤ (R*B:ℕ)*(a^94*D^4)
  exactA : A^2 = 128^2*d*(L:ℝ)^2

include S in
lemma sizes : Sizes d L (count d L a D) (block d L a D) a D A E := by
  have h₀ := S.side
  have h₁ := S.logL
  have h₂ := S.dim
  have ha := S.aPos
  have hD := S.dPos
  have hE : 1 ≤ E := by linarith
  have hl : (1:ℝ) ≤ L := by linarith
  have hE₀ : 0 < E := by linarith
  have hl₀ : (0:ℝ) < L := by linarith
  have hd : (0:ℝ) < d := by linarith
  have hr : (L:ℝ)^14*d ≤ count d L a D*(a^94*D^4) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hb : (L:ℝ)^2*(d+1/(a^86*D^4)) ≤ block d L a D := Nat.le_ceil _
  have hb₁ : (L:ℝ)^2*d ≤ block d L a D := by
    rw [mul_add] at hb
    exact (le_add_of_nonneg_right (by positivity)).trans hb
  refine ⟨hr,?_,?_,hb₁,?_,?_,?_,?_⟩
  · have hx : (L:ℝ)^14*d/(a^94*D^4) ≤ E^113 := by
      rw [div_le_iff₀ (by positivity),show E^113*(a^94*D^4) =
        E^14*E*((E*a)^94*(E*D)^4) by ring]
      apply le_trans _ (le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ S.loga) (one_le_pow₀ S.logD)))
      gcongr
      exact S.logd
    unfold count
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (L:ℝ)^14*d/(a^94*D^4))).le.trans ?_
    rw [show E^115 = E^113*E^2 by ring]
    nlinarith only [one_le_pow₀ (n := 113) hE,hx,
      mul_le_mul_of_nonneg_left (show 2 ≤ E^2 by nlinarith) (pow_nonneg hE₀.le 113)]
  · have hu : a^94*D^4 ≤ 1 := (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ hD.le (by linarith [S.dSmall]))).trans (pow_le_one₀ ha.le S.aSmall)
    have hy := hr.trans (mul_le_of_le_one_right (by positivity) hu)
    have hx : (8:ℝ) ≤ count d L a D := by
      exact (show (8:ℝ) ≤ L by linarith).trans ((le_self_pow₀ hl (by decide : 14 ≠ 0)).trans
        ((le_mul_of_one_le_right (by positivity) h₂).trans hy))
    exact_mod_cast hx
  · rw [mul_add,← mul_div_assoc,mul_one] at hb
    exact (div_le_iff₀ (by positivity)).mp ((le_add_of_nonneg_left (by positivity)).trans hb)
  · have hx : (0:ℝ) < block d L a D := lt_of_lt_of_le (by positivity) hb₁
    exact_mod_cast hx
  · have hx := mul_le_mul hr hb₁ (by positivity) (by positivity)
    push_cast
    linarith only [hx]
  · rw [S.rad,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]

include S in
lemma big {B : ℕ} (hb : (L:ℝ)^2*d ≤ B) : A^2 ≤ B*(2*(L:ℝ))^2 := by
  have hl := S.side
  rw [(sizes S).exactA]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  rw [show (L:ℝ)^2*d*(2*L)^2 = (2*L)^2*d*L^2 by ring]
  gcongr
  linarith

include S in
lemma duration {R B : ℕ} (Z : Sizes d L R B a D A E) :
    128*(2*(L:ℝ))^2 ≤ R*(a^15*(1/(A*L^3))*(a^15*D)^2/4)^2 := by
  have hl := S.side
  have ha := S.aPos
  have hd := S.dim
  have hl₀ : (0:ℝ) < L := by linarith
  have hA : 0 < A := by linarith [S.large]
  have hD := S.dPos
  have hu := pow_le_pow_of_le_one ha.le S.aSmall (by decide : 90 ≤ 94)
  have hv : (134217728:ℝ) ≤ (L:ℝ)^4 := by
    exact le_trans (by norm_num : (134217728:ℝ) ≤ 65536^4) (by gcongr)
  have hh : (L:ℝ)^14*d ≤ R*(a^90*D^4) := Z.iter.trans (by gcongr)
  field_simp
  rw [Z.exactA]
  linarith only [hh,mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (L:ℝ)^10*d)]

end LongTails.Proofs.PowerMarginCounts

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginCapacities

open LongTails.Algorithms.PowerMarginTuning LongTails.Setups.PowerMarginConvex
open PowerMarginCalibration PowerMarginWindow PowerMarginLocalPhase PowerMarginLadder PowerMarginRegional
open PowerMarginStages PowerMarginAdvance PowerMarginRetry PowerMarginAttempt PowerMarginScreen

variable {d L m : ℕ} {a κ β H s D A E Δ r δ : ℝ}
open PowerMarginRange
variable (S : Scale d L a s D A E)
open PowerMarginCounts
variable {R B : ℕ} (Z : Sizes d L R B a D A E)

include S Z in
lemma boost_size (hΔ : D ≤ Δ) (hr : a^15*(1/A)*Δ ≤ r) :
    64*((2*(L:ℝ))^2 + (128*r/(a*Δ))^2*A^2) ≤
      (R*B:ℕ)*(a^5*(1/(A*L^3))*Δ*r/256)^2 := by
  have hl := S.side
  have ha := S.aPos
  have hD := S.dPos
  have hd := S.dim
  have hl₀ : (0:ℝ) < L := by linarith
  have hA : 0 < A := by linarith [S.large]
  have hΔ₀ : 0 < Δ := by linarith
  have hr₀ : 0 < r := by exact lt_of_lt_of_le (by positivity) hr
  have hh : A^4 = 128^4*d^2*(L:ℝ)^4 := by
    have ht := congrArg (fun u : ℝ => u^2) Z.exactA
    linarith only [ht]
  have cap (i : ℕ) (hi : i ≤ 94) : (L:ℝ)^16*d^2 ≤ (R*B:ℕ)*(a^i*Δ^4) :=
    Z.product.trans (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_of_le_one ha.le S.aSmall hi) (pow_le_pow_left₀ hD.le hΔ 4) (by positivity) (by positivity)) (by positivity))
  suffices h₁ : 128*(2*(L:ℝ))^2 ≤ (R*B:ℕ)*(a^5*(1/(A*L^3))*Δ*r/256)^2 by
    have h₂ : 128*(128*r/(a*Δ))^2*A^2 ≤ (R*B:ℕ)*(a^5*(1/(A*L^3))*Δ*r/256)^2 := by
      have hu : (36893488147419103232:ℝ) ≤ (L:ℝ)^6 :=
        le_trans (by norm_num : (36893488147419103232:ℝ) ≤ 65536^6) (by gcongr)
      field_simp
      rw [hh]
      linarith only [cap 12 (by decide),mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (L:ℝ)^10*d^2)]
    linarith only [h₁,h₂]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ a^5*(1/(A*L^3))*Δ*(a^15*(1/A)*Δ)/256)
      (by gcongr : a^5*(1/(A*L^3))*Δ*(a^15*(1/A)*Δ)/256 ≤ a^5*(1/(A*L^3))*Δ*r/256) 2)
    (Nat.cast_nonneg (R*B)))
  have hu : (9007199254740992:ℝ) ≤ (L:ℝ)^4 :=
    le_trans (by norm_num : (9007199254740992:ℝ) ≤ 65536^4) (by gcongr)
  field_simp
  rw [hh]
  linarith only [cap 40 (by decide),mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (L:ℝ)^12*d^2)]

include S in
lemma enough {n : ℕ} {t : ℝ} (C : Response κ β H a)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (hr : t ≤ r)
    (h : 256*L ≤ (n:ℝ)*a^2*t^4) : Sample κ β r (2*exp (-512*L)) n := by
  have hl : (0:ℝ) < L := by linarith [S.side]
  have hn : 0 < n := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at h
    linarith
  have hκ := kpos C
  have ha := S.aPos
  have ht₀ := ht.1
  have hh : t^2 ≤ r^β := by
    rw [← Real.rpow_two]
    apply le_trans (rpow_le_rpow_of_exponent_ge ht₀ ht.2 C.upper)
    exact Real.rpow_le_rpow ht₀.le hr (by linarith [C.lower])
  refine ⟨ht₀.trans_le hr,hn,mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)⟩
  have hv : (16*a*t^2)^2 ≤ (κ*r^β)^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul C.margin hh (by positivity) hκ.le) _
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n),h]

include S Z in
lemma group_sample (C : Response κ β H a) (hr : a^21*D ≤ r) :
    Sample κ β r (2*exp (-512*L)) B := by
  have hl := S.side
  have ha := S.aPos
  have hD := S.dPos
  apply enough S C ⟨by positivity,(mul_le_of_le_one_left hD.le
    (pow_le_one₀ ha.le S.aSmall)).trans (by linarith [S.dSmall])⟩ hr
  nlinarith only [Z.tests,hl,Nat.cast_nonneg (α := ℝ) L]

include S Z in
lemma all_sample (C : Response κ β H a) (hr : a^23*(1/A)*D ≤ r) :
    Sample κ β r (2*exp (-512*L)) (R*B) := by
  have hl := S.side
  have ha := S.aPos
  have hD := S.dPos
  have hA : 1 ≤ A := by linarith [S.large]
  have hA₀ : 0 < A := by linarith
  have hd := S.dim
  apply enough S C ⟨by positivity,(mul_le_of_le_one_left hD.le
    ((mul_le_of_le_one_right (by positivity) (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      hA |>.trans (by norm_num))).trans (pow_le_one₀ ha.le S.aSmall))).trans
      (by linarith [S.dSmall])⟩ hr
  have hh : A^4 = 128^4*d^2*(L:ℝ)^4 := by
    have ht := congrArg (fun u : ℝ => u^2) Z.exactA
    linarith only [ht]
  have hu : (68719476736:ℝ) ≤ (L:ℝ)^11 :=
    le_trans (by norm_num : (68719476736:ℝ) ≤ 65536^11) (by gcongr)
  field_simp
  rw [hh]
  linarith only [Z.product,mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (L:ℝ)^5*d^2)]

end LongTails.Proofs.PowerMarginCapacities

end

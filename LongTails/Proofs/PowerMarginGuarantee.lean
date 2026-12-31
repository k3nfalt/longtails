import LongTails.Algorithms.PowerMarginDescent
import LongTails.Proofs.PowerMarginTranslation
import LongTails.Proofs.PowerMarginAccuracy

section

open Real LongTails.Algorithms.PowerMarginParameters

namespace LongTails.Proofs.PowerMarginScales
open PowerMarginTranslation

variable {d L M : ℕ} {G a A : ℝ}

lemma level_size (hd : (1:ℝ) ≤ d) (ha : 0 < a) (hG : a ≤ G)
    (hL : L = levels d G a) : (256:ℝ) ≤ L ∧ (d:ℝ)*G/a ≤ exp L := by
  have ht : 1 ≤ (d:ℝ)*G/a := by
    rw [le_div_iff₀ ha]
    nlinarith
  have hh : 256 + log (d*G/a) ≤ (L:ℝ) := by rw [hL]; apply Nat.le_ceil
  exact ⟨by linarith [log_nonneg ht],(Real.log_le_iff_le_exp (by linarith)).mp (by linarith)⟩

lemma resolution_size (hG : 0 < G) (ha : 0 < a) (hL : (0:ℝ) < L) (hA : 0 < A)
    (hM : M = resolution G a L A) (ht : 1 ≤ 4*G*L*A/a) :
    4*G*L*A/a ≤ (2:ℝ)^M ∧ (2:ℝ)^M ≤ 2*(4*G*L*A/a) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hh : log (4*G*L*A/a)/log 2 ≤ (M:ℝ) := by rw [hM]; apply Nat.le_ceil
  have hh' : (M:ℝ) < log (4*G*L*A/a)/log 2 + 1 := by
    rw [hM]; exact Nat.ceil_lt_add_one (div_nonneg (log_nonneg ht) hl.le)
  constructor
  · rw [← log_le_log_iff (by positivity) (by positivity), log_pow]
    exact (div_le_iff₀ hl).mp hh
  · rw [← log_le_log_iff (by positivity) (by positivity), log_pow,
      log_mul (by norm_num) (by positivity)]
    have he : (M:ℝ) - 1 < log (4*G*L*A/a)/log 2 := by linarith
    linarith only [(lt_div_iff₀ hl).mp he]

lemma screen {m K : ℕ} (hd : (1:ℝ) ≤ d) (ha : 0 < a) (hG : a ≤ G)
    (hL : (256:ℝ) ≤ L) (hl : (d:ℝ)*G/a ≤ exp L)
    (hA : A = 128*√d*L) (hM : (2:ℝ)^M ≤ 2*(4*G*L*A/a))
    (hm : m = 4096*2^M) (hK : K = ⌈A*(m:ℝ)^2*√d⌉₊) :
    (m:ℝ)*(d*((2*(L:ℝ)*K+1)*(2*exp (-(L:ℝ)^2/8)))) ≤ 1/m := by
  let E := exp ((L:ℝ)/2)
  have h₀ : (0:ℝ) < L := by linarith
  have h₁ : (0:ℝ) < G := by linarith
  have h₂ : (0:ℝ) < m := by rw [hm]; positivity
  have hd₀ : (0:ℝ) < d := by linarith
  have h₃ : 0 < A := by rw [hA]; positivity
  have hE : 4096 ≤ E ∧ (L:ℝ) ≤ E := by
    unfold E
    rw [show (L:ℝ)/2 = L/4+L/4 by ring,exp_add]
    have hh := add_one_le_exp ((L:ℝ)/4)
    constructor <;> nlinarith
  have hE₁ : 1 ≤ E := by linarith [hE.1]
  have hE₂ : 0 < E := by linarith
  have hs : exp L = E^2 := by unfold E; rw [sq,← exp_add,add_halves]
  rw [hs] at hl
  have hd' : (d:ℝ) ≤ E^2 := le_trans ((le_div_iff₀ ha).mpr
    (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg d))) hl
  have hs' : √d ≤ E := (sqrt_le_iff.mpr ⟨hE₂.le,hd'⟩)
  have hG' : G/a ≤ E^2 := le_trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left h₁.le hd) ha.le) hl
  have hA' : A ≤ E^3 := by
    rw [hA,show E^3 = E*E*E by ring]
    gcongr
    · linarith [hE.1]
    · exact hE.2
  have hm' : (m:ℝ) ≤ E^9 := by
    rw [hm]
    push_cast
    refine (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 4096)).trans ?_
    refine le_trans (b := E^8) ?_ (pow_le_pow_right₀ hE₁ (by norm_num))
    rw [show 4096*(2*(4*G*L*A/a)) = 4096*8*(G/a)*L*A by ring,
      show E^8 = E*E*E^2*E*E^3 by ring]
    gcongr <;> linarith [hE.1,hE.2]
  have hk : (K:ℝ) ≤ E^23 := by
    rw [hK]
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ A*(m:ℝ)^2*√d)).le.trans ?_
    have hh : A*(m:ℝ)^2*√d ≤ E^22 := by
      rw [show E^22 = E^3*(E^9)^2*E by ring]
      gcongr
    rw [pow_succ]
    nlinarith only [hh,one_le_pow₀ (n := 22) hE₁,
      mul_le_mul_of_nonneg_left (show 2 ≤ E by linarith [hE.1]) (pow_nonneg hE₂.le 22)]
  have hx : 2*(L:ℝ)*K+1 ≤ E^26 := by
    have hu : 2*(L:ℝ)*K ≤ E^25 := by
      rw [show E^25 = E*E*E^23 by ring]
      gcongr <;> linarith [hE.1,hE.2]
    rw [pow_succ]
    nlinarith only [hu,one_le_pow₀ (n := 25) hE₁,
      mul_le_mul_of_nonneg_left (show 2 ≤ E by linarith [hE.1]) (pow_nonneg hE₂.le 25)]
  have hp : m^2*(d:ℝ)*(2*L*K+1)*2 ≤ E^47 := by
    rw [show E^47 = (E^9)^2*E^2*E^26*E by ring]
    gcongr; linarith [hE.1]
  have hh : E^47 ≤ exp ((L:ℝ)^2/8) := by
    unfold E
    rw [← exp_nat_mul]
    push_cast
    exact exp_le_exp.mpr (by nlinarith)
  rw [neg_div,exp_neg,le_div_iff₀ h₂]
  field_simp
  linarith only [hp,hh]

end LongTails.Proofs.PowerMarginScales

end

section

open Real LongTails.Algorithms.PowerMarginParameters
open LongTails.Algorithms.PowerMarginDescent
open LongTails.Setups.PowerMarginConvex

namespace LongTails.Proofs.PowerMarginSizes

open PowerMarginTranslation PowerMarginScales PowerMarginSchedule

variable {d L M : ℕ} {G a A : ℝ}

structure Sizes (d : ℕ) (G a : ℝ) (L : ℕ) (A : ℝ) (M : ℕ) : Prop where
  dim : (1:ℝ) ≤ d
  target : 0 < a
  bound : a ≤ G
  length : (256:ℝ) ≤ L
  width : A = 128*√d*L
  base : 128 ≤ A
  scale : 4*G*L*A/a ≤ (2:ℝ)^M
  error : G*(1/(4096*2^M)) ≤ a/2
  mesh : Mesh d L ⌈A*(4096*(2:ℝ)^M)^2*√d⌉₊ (4096*2^M) A (1/(4096*2^M))

lemma sizes (hd : (1:ℝ) ≤ d) (ha : 0 < a) (hG : a ≤ G)
    (hL : L = levels d G a) (hA : A = 128*√d*L) (hM : M = resolution G a L A) :
    Sizes d G a L A M := by
  obtain ⟨h₁,h₂⟩ := level_size hd ha hG hL
  have hL' : (1:ℝ) ≤ L := by linarith
  have hL₀ : (0:ℝ) < L := by linarith
  have hG₀ := ha.trans_le hG
  have hs := one_le_sqrt.mpr hd
  have hb : 128 ≤ A := by
    rw [hA]
    nlinarith only [hs,hL',one_le_mul_of_one_le_of_one_le hs hL']
  have hb' : 0 < A := by linarith
  have h₃ : G ≤ 4*G*L*A := by
    have hu : 1 ≤ 4*(L:ℝ)*A := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hu hG₀.le]
  obtain ⟨h₄,h₅⟩ := resolution_size hG₀ ha hL₀ hb' hM ((one_le_div ha).mpr (hG.trans h₃))
  have ht : (1:ℝ) ≤ 2^M := one_le_pow₀ (by norm_num)
  have hh : (0:ℝ) < d := by linarith
  refine ⟨hd,ha,hG,h₁,hA,hb,h₄,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hG₀,h₃,(div_le_iff₀ ha).mp h₄]
  · refine ⟨by linarith, hA.ge, by linarith, Nat.ceil_pos.mpr (by positivity),
      by exact Nat.one_le_iff_ne_zero.mpr (by positivity),
      (div_le_one (by positivity)).mpr (by linarith),?_,?_,?_⟩
    · push_cast
      field_simp
      norm_num
    · push_cast
      rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_one]
      refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
      ring
    · have hx := screen (m := 4096*2^M) hd ha hG h₁ h₂ hA h₅ rfl rfl
      push_cast at hx
      push_cast
      exact hx

lemma repetitions {s z : ℝ} (hs : 0 < s) (hz : 1 < z) :
    0 < ⌈8*log z/s^2⌉₊ ∧
      2*exp (-((⌈8*log z/s^2⌉₊:ℕ):ℝ)*s^2/8) ≤ 2/z := by
  have ht := log_pos hz
  have h := Nat.le_ceil (8*log z/s^2)
  rw [div_le_iff₀ (by positivity)] at h
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_⟩
  rw [show 2/z = 2*exp (-(log z)) by rw [exp_neg,exp_log (by linarith : 0 < z),div_eq_mul_inv]]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h])) (by norm_num)

lemma controls {s : ℝ} (hs : 0 < s) (M : ℕ) :
    Levels s (1/(12*(M+1:ℝ)*2^M)) ⌈8*log (24*(M+1:ℝ)*2^M)/s^2⌉₊ M ∧
    2*(M+1:ℝ)*(1/(12*(M+1:ℝ)*2^M)) ≤ 1/(6*2^M) := by
  have ht : (1:ℝ) ≤ 2^M := one_le_pow₀ (by norm_num)
  have hz : 1 < 24*(M+1:ℝ)*2^M := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨hn,h₁⟩ := repetitions hs hz
  refine ⟨⟨hs,hn,h₁.trans (le_of_eq (by field_simp; ring)),?_⟩,?_⟩
  · field_simp
    linarith [Nat.cast_nonneg (α := ℝ) M]
  · field_simp
    norm_num

end LongTails.Proofs.PowerMarginSizes

end

section

open Real LongTails.Algorithms.PowerMarginParameters
open LongTails.Algorithms.PowerMarginDescent
open LongTails.Setups.PowerMarginConvex

namespace LongTails.Proofs.PowerMarginRates
open PowerMarginSizes PowerMarginDescent PowerMarginAccuracy

variable {L M : ℕ} {a A : ℝ} {p : Params}

lemma conditions (hp : parameterRange p) (D : Sizes p.d p.G a L A M) :
    Conditions p.d p.G p.κ p.β p.ρ a (build p a A L M) A
      (1/(4096*2^M)) (1/(12*(M+1:ℝ)*2^M)) (4096*2^M) := by
  have ha := D.target
  have hG := ha.trans_le D.bound
  have hA : 0 < A := by linarith [D.base]
  have hk := hp.2.2.1
  have hr := hp.2.2.2.2.1.1
  let σ := min a p.ρ/(p.G*A)
  let h := σ*a/A
  let s := p.κ * min (((2:ℝ)^M*h)^p.β) (2^M*h^p.β)/4
  have hσ : 0 < σ := by unfold σ; positivity
  have hs : 0 < s := by unfold s h; positivity
  obtain ⟨h₁,h₂⟩ := controls hs M
  have hR : 1-a/p.G ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hG).mpr D.bound), sub_le_self _ (by positivity)⟩
  have hb : (p.G:ℝ)*σ*(√p.d*L) = min a p.ρ / 128 := by
    have hd : (0:ℝ) < p.d := by linarith [D.dim]
    have hl : (0:ℝ) < L := by linarith [D.length]
    unfold σ
    rw [D.width]
    field_simp
  have h₃ : 1-a/p.G+σ*(√p.d*L) < 1 := by
    apply lt_of_mul_lt_mul_left _ hG.le
    rw [mul_add,mul_sub,mul_div_cancel₀ _ hG.ne']
    linarith only [hb,ha,min_le_left a p.ρ]
  have h₄ : 2*p.G*σ*(√p.d*L) ≤ p.ρ := by linarith only [hb,hr,min_le_right a p.ρ]
  have h₅ : (p.G:ℝ)*(1/(4096*2^M) + 2*σ*(√p.d*L)) ≤ a := by
    linarith only [hb,ha,min_le_left a p.ρ,D.error]
  have h₆ : 4*p.G*σ*L ≤ 2^M*h := by
    unfold h
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp D.scale) hσ.le
    rw [← mul_div_assoc (2^M:ℝ) (σ*a) A,le_div_iff₀ hA]
    linarith only [hh]
  refine ⟨D.mesh,h₁,hσ,hR,h₃,h₄,h₅,h₆,?_,h₂,?_,?_,?_,?_,?_⟩
  · simp only [build]
    field_simp
    norm_num
  · simp only [build]
    exact le_of_eq (by ring)
  · simp only [build]; positivity
  · simp only [build]
    field_simp
    norm_num
  · simp only [build]
    push_cast
    rw [show (4:ℝ)^M = ((2:ℝ)^M)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    field_simp
    norm_num
  · have ht := h₁.size
    let N := ⌈8*log (24*(M+1:ℝ)*2^M)/s^2⌉₊
    change 1 ≤ ((↑(1048576*((M+1)*4^M)*(M+1)*N):ℝ)) *
      ((1/(360*A*(M+1:ℝ)*2^M)*A)^2*(1/N)/8)
    have hN : 0 < N := ht
    push_cast
    rw [show (4:ℝ)^M = ((2:ℝ)^M)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    field_simp
    norm_num

end LongTails.Proofs.PowerMarginRates

end

section

open Real LongTails.Algorithms.PowerMarginParameters
open LongTails.Algorithms.PowerMarginDescent
open LongTails.Setups.PowerMarginConvex

namespace LongTails.Proofs.PowerMarginSelection
open PowerMarginSizes PowerMarginDescent PowerMarginAccuracy

variable {L M : ℕ} {a A : ℝ} {p : Params}

lemma repeat_error {a r G : ℝ} (ha : 0 < a) (hr : 0 < r) (hG : 0 < G) :
    2*G*exp (-((⌈2*log (2*G/a)/r⌉₊:ℕ):ℝ)*r/2) ≤ a := by
  have h := (div_le_iff₀ hr).mp (Nat.le_ceil (2*log (2*G/a)/r))
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show -((⌈2*log (2*G/a)/r⌉₊:ℕ):ℝ)*r/2 ≤ -(log (2*G/a)) by linarith)) (by positivity)) ?_
  rw [exp_neg,exp_log (by positivity)]
  field_simp; norm_num

lemma selection (hp : parameterRange p) (D : Sizes p.d p.G a L A M) :
    ∃ b, Selection p.G p.κ p.β p.ρ a (build p a A L M) b := by
  have ha := D.target
  have hG := ha.trans_le D.bound
  have hk := hp.2.2.1
  have hr := hp.2.2.2.2.1.1
  let r := min 1 (p.ρ/(2*p.G))
  let S : ℕ := 262144*((M+1)*4^M)
  let t := p.κ * (r*a)^p.β / 4
  let z := 4*(S+1:ℝ)*p.G/(r*a)
  have hr₀ : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := min_le_left _ _
  have ht : 0 < t := by unfold t; positivity
  have he : 1 < z := by
    unfold z
    rw [lt_div_iff₀ (by positivity)]
    have hu := mul_le_mul_of_nonneg_right hr' ha.le
    linarith only [D.bound,hG,hu,show 0 ≤ (S:ℝ)*p.G by positivity]
  have h₁ : 2*p.G*r ≤ p.ρ := by
    have he' : r ≤ p.ρ/(2*p.G) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at he'
    linarith
  have h₂ : (p.G:ℝ)*(1-(1-a/p.G)) ≤ a := by rw [sub_sub_cancel,mul_div_cancel₀ _ hG.ne']
  have h₃ : (S+1:ℝ)*(2*p.G*(2/z)) ≤ r*a := by
    unfold z
    field_simp; norm_num
  have h₄ : 4*t ≤ p.κ*(r*a)^p.β := by unfold t; linarith
  have h := repetitions ht he
  exact ⟨2/z,h₂,⟨hr₀,hr'⟩,h₁,ht,h₄,h.1,h.2,h₃,repeat_error ha hr₀ hG⟩

end LongTails.Proofs.PowerMarginSelection

end

section

open Real OracleTemplate LongTails.Algorithms.PowerMarginParameters
open LongTails.Algorithms.PowerMarginDescent
open LongTails.Algorithms.PowerMarginStep
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginGuarantee
open PowerMarginSizes PowerMarginDescent PowerMarginAccuracy PowerMarginContest
open PowerMarginTrials PowerMarginRates PowerMarginSelection DuelingReferenceDrift

variable {p : Params}

lemma budget_bound (p : Params) (a A : ℝ) (L M : ℕ) :
    let u := build p a A L M
    (search p.d u).depth ≤
      1048576*u.J*((M+1)*4^M)*((M+1)*u.N + u.n) := by
  let u := build p a A L M
  apply le_trans (depth_bound p.d u)
  have ht : 1 ≤ (M+1)*4^M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : u.S+1 ≤ 1048576*((M+1)*4^M) := by
    change 262144*((M+1)*4^M)+1 ≤ _
    omega
  have hc : u.C = 1048576*((M+1)*4^M)*(M+1)*u.N := rfl
  rw [hc]
  refine le_trans (Nat.mul_le_mul_left u.J (Nat.add_le_add_left (Nat.mul_le_mul_right u.n he) _)) ?_
  change u.J * _ ≤ 1048576*u.J*((M+1)*4^M)*((M+1)*u.N + u.n)
  exact le_of_eq (by ring)

lemma guarantee (hp : parameterRange p) (f : Point p.d → ℝ)
    (hf : ConvexOn ℝ (Ball p.d) f) (hl : LipschitzOnWith p.G f (Ball p.d))
    {k : Kernel (Pair p.d)} (hk : Honest k f p.κ p.β p.ρ)
    {w : Ball p.d} (hw : IsMinOn f (Ball p.d) w.val) :
    bill k 0 (fun y => f y.val-f w.val) (plan p) ≤ p.ε := by
  unfold plan
  split
  next h =>
    rw [bill,retract_eq (mem_ball (by simp))]
    have h₀ := hl.dist_le_mul 0 (mem_ball (by simp)) _ w.property
    rw [Real.dist_eq,dist_zero_left] at h₀
    exact (le_abs_self _).trans (h₀.trans ((mul_le_of_le_one_right
      (by positivity) (norm_ball w.property)).trans h))
  next h =>
    let a := p.ε/16
    let L := levels p.d p.G a
    let A := 128*√p.d*L
    let M := resolution p.G a L A
    have hd : (1:ℝ) ≤ p.d := by exact_mod_cast (NeZero.one_le : 1 ≤ p.d)
    have he := hp.2.2.2.2.2.2
    have ha : 0 < a := by unfold a; positivity
    have D := sizes (L := L) (M := M) (A := A) hd ha (by unfold a; linarith : a ≤ (p.G:ℝ))
      rfl rfl rfl
    obtain ⟨b,T⟩ := selection hp D
    exact (accuracy (conditions hp D) T hf hl hk hp.2.1.1 hp.2.2.1 ha hw).trans
      (by unfold a; linarith)

end LongTails.Proofs.PowerMarginGuarantee

end

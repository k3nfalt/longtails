import LongTails.Proofs.SignedSensor
import LongTails.Proofs.SignedClock

noncomputable section

open scoped RealInnerProductSpace
open Lower LongTails.Proofs.SignedRelay LongTails.Proofs.SignedGate
open LongTails.Proofs.SignedClock

namespace LongTails.Proofs.SignedPair

abbrev Pair := Pr ℝ ℝ

def D (p : Pair) : ℝ := reading p.fst p.snd
def dD (p : Pair) : Pair := pr 1 (clip p.snd - 2)
def G (p : Pair) : ℝ := energy p.fst p.snd
def dG (p : Pair) : Pair := pr 1 (speed p.snd)

lemma lift_lip (v : ℝ → ℝ) (hv : ∀ x y, |v x - v y| ≤ |x-y|) (p q : Pair) :
    ‖(pr 1 (v p.snd) : Pair) - pr 1 (v q.snd)‖ ≤ 1 * ‖p-q‖ := by
  rw [show (pr 1 (v p.snd) : Pair) - pr 1 (v q.snd) = pr 0 (v p.snd - v q.snd)
    by apply pr_ext <;> simp]
  refine (norm_mk_le _ _).trans ?_
  rw [norm_zero, zero_add, one_mul, Real.norm_eq_abs]
  exact (hv _ _).trans (norm_snd_le' (p-q))

lemma D_cvx : Cvx D dD 1 := by
  constructor
  · intro p q
    simp only [D, dD, pr_inner, re_inner, pr_fst, pr_snd, fst_sub', snd_sub']
    linarith [read_tangent p.fst p.snd q.fst q.snd]
  · apply lift_lip (fun y => clip y - 2)
    intro x y
    simpa using clip_lip x y

lemma G_cvx : Cvx G dG 1 := by
  constructor
  · intro p q
    simp only [G, dG, pr_inner, re_inner, pr_fst, pr_snd, fst_sub', snd_sub']
    linarith [energy_tangent p.fst p.snd q.fst q.snd]
  · exact lift_lip speed speed_lip

lemma D_norm (p : Pair) : ‖dD p‖ ≤ 4 := by
  refine (norm_mk_le _ _).trans ?_
  have h := clip_range p.snd
  rw [norm_one, Real.norm_eq_abs, abs_of_nonpos (by linarith : clip p.snd - 2 ≤ 0)]
  linarith

lemma G_norm (p : Pair) : ‖dG p‖ ≤ 2 := by
  refine (norm_mk_le _ _).trans ?_
  have h := speed_range p.snd
  rw [norm_one, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ speed p.snd)]
  linarith

lemma perpendicular (p : Pair) : ⟪dD p, dG p⟫ = 0 := by
  simp only [dD, dG, pr_inner, pr_fst, pr_snd, re_inner]
  linarith [speed_cancel p.snd]

def meter (c : ℝ) (hc : 0 < c) (hu : c ≤ 1) (j : ℕ) : Sensor Pair where
  read x := D (c • x) / c - j
  slope x := dD (c • x)
  bound x := D_norm _
  start := by simp [D, reading_zero]
  cvx := by
    constructor
    · intro p q
      have hh := D_cvx.sub (c • p) (c • q)
      rw [← smul_sub, real_inner_smul_right] at hh
      field_simp
      linarith
    intro p q
    refine (D_cvx.lip (c • p) (c • q)).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, one_mul, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hu

def device (r c : ℝ) (hr : 0 < r) (hc : 0 < c) (hu : c ≤ 1) (j : ℕ) : Device Pair where
  f := G
  g := dG
  out := meter c hc hu j
  gain := c
  rate := r
  gain_pos := hc
  rate_pos := hr
  start := energy_zero
  perpendicular y _ := by
    change ⟪dD (c • c⁻¹ • y), dG y⟫ = 0
    rw [smul_inv_smul₀ hc.ne', perpendicular]

def walk (r : ℝ) (h : List ℝ) : Pair := evalSteps (fun x => r • dG x) 0 h

lemma walk_step (r : ℝ) (h : List ℝ) (a : ℝ) :
    walk r (h ++ [a]) = walk r h - (a*r) • dG (walk r h) := by
  unfold walk
  rw [eval_append, mul_smul]
  rfl

lemma climb (r : ℝ) (h : List ℝ) (a : ℝ) :
    D (walk r h) ≤ D (walk r (h ++ [a])) := by
  rw [walk_step]
  refine le_trans ?_ (D_cvx.sub (walk r h) _)
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right,
    perpendicular, mul_zero, neg_zero, add_zero]

lemma climb_many (r : ℝ) {h p : List ℝ} (hp : p <+: h) : D (walk r p) ≤ D (walk r h) := by
  obtain ⟨l,rfl⟩ := hp
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton us u ih =>
    rw [← List.append_assoc]
    exact ih.trans (climb r _ _)

lemma walk_bound {r : ℝ} (hr : 0 < r) (h : List ℝ) :
    ‖walk r h‖ ≤ 2*r*variation h := by
  induction h using List.reverseRecOn with
  | nil => simp [walk, variation, evalSteps]
  | append_singleton us u ih =>
    rw [walk_step]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr,
      show variation (us ++ [u]) = variation us + |u| by simp [variation]]
    linarith [mul_le_mul_of_nonneg_left (G_norm (walk r us)) (mul_nonneg (abs_nonneg u) hr.le)]

lemma close_bounds {p : Pair} (hp : ‖p‖ ≤ 1/50) : D p ≤ 1 ∧ -(1/10) ≤ G p := by
  have hd := D_cvx.sub p 0
  have hg := G_cvx.sub 0 p
  rw [show D 0 = 0 from reading_zero, zero_sub, inner_neg_right] at hd
  rw [show G 0 = 0 from energy_zero, sub_zero] at hg
  have hu := (real_inner_le_norm (dD p) p).trans
    (mul_le_mul (D_norm p) hp (norm_nonneg _) (by norm_num))
  have hl := (abs_real_inner_le_norm (dG 0) p).trans
    (mul_le_mul (G_norm 0) hp (norm_nonneg _) (by norm_num))
  constructor <;> linarith [(abs_le.mp hl).1]

def slots (K : ℕ) := 40*K^2+1

def factor (K : ℕ) : ℝ := 1/(40*(K:ℝ)^2)

lemma factor_pos {K : ℕ} (hk : 2 ≤ K) : 0 < factor K := by
  have hh : 0 < K := by omega
  unfold factor
  positivity

lemma factor_small {K : ℕ} (hk : 2 ≤ K) : factor K ≤ 1 := by
  have hh : (2:ℝ) ≤ K := by exact_mod_cast hk
  unfold factor
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

def clock {H : ℝ} (hH : 0 < H) {K : ℕ} (hK : 2 ≤ K) (j : Fin (slots K)) : Device Pair :=
  device (1 / (K*H)) (factor K) (by
    have h : 0 < K := by omega
    positivity) (factor_pos hK) (factor_small hK) j.val

lemma clock_sends {H : ℝ} (hH : 0 < H) {K : ℕ} (hK : 2 ≤ K)
    (l : List ℝ) (a : ℝ) (hv : 100*variation l ≤ K * H) (ha : H ≤ |a|) :
    ∃ j : Fin (slots K), (clock hH hK j).sends l a := by
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hk0 : (0:ℝ) < K := by linarith
  let r := 1 / (K*H)
  have hr : 0 < r := by unfold r; positivity
  have hw : r * variation l ≤ 1/100 := by
    unfold r
    field_simp
    linarith
  have hnorm (p : List ℝ) (hp : p <+: l) : ‖walk r p‖ ≤ 1/50 := by
    obtain ⟨s,rfl⟩ := hp
    have hh : variation (p ++ s) = variation p + variation s := by simp [variation]
    rw [hh] at hw
    linarith [walk_bound hr p, mul_nonneg hr.le (variation_nonneg s)]
  have he := hnorm l List.prefix_rfl
  have hq : |(walk r l).snd| ≤ 1/2 :=
    (norm_snd_le' (walk r l)).trans (he.trans (by norm_num))
  have hs : 1/(K:ℝ) ≤ |a*r| := by
    rw [abs_mul, abs_of_pos hr]
    unfold r
    field_simp
    exact ha
  have hu : 1/(K:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hk
  have hg : D (walk r l) + (1/(K:ℝ))^2 / 18 ≤ D (walk r (l ++ [a])) := by
    rw [walk_step]
    simpa only [D, fst_sub', snd_sub', fst_smul', snd_smul', dG, pr_fst, pr_snd,
      smul_eq_mul, mul_one] using register (walk r l).fst _ _ _ hq (by positivity) hu hs
  have hc := factor_pos hK
  have hd : 0 ≤ D (walk r l) := by
    have hx := climb_many r (show [] <+: l from List.nil_prefix)
    exact (show D (walk r []) = 0 from reading_zero).symm.le.trans hx
  let j := ⌈D (walk r l) / factor K⌉₊
  have hj : D (walk r l) / factor K ≤ j := Nat.le_ceil _
  have hj' : (j:ℝ) < D (walk r l) / factor K + 1 := Nat.ceil_lt_add_one
    (div_nonneg hd hc.le)
  have hjk : j < slots K := by
    have hb : D (walk r l) / factor K ≤ 40 * (K:ℝ)^2 := by
      rw [div_le_iff₀ hc, show 40*(K:ℝ)^2 * factor K = 1 by unfold factor; field_simp]
      exact (close_bounds he).1
    unfold slots
    exact_mod_cast (show (j:ℝ) < 40 * (K:ℝ)^2 + 1 by linarith)
  refine ⟨⟨j,hjk⟩, hw, ?_, ?_⟩
  · intro p hp
    refine ⟨(close_bounds (hnorm p hp)).2, ?_⟩
    change D (factor K • (factor K)⁻¹ • walk r p) / factor K - j ≤ 0
    rw [smul_inv_smul₀ hc.ne']
    exact sub_nonpos.mpr ((div_le_div_of_nonneg_right (climb_many r hp) hc.le).trans hj)
  · change 1 ≤ D (factor K • (factor K)⁻¹ • walk r (l ++ [a])) / factor K - j
    rw [smul_inv_smul₀ hc.ne']
    have hi : 2 * factor K ≤ (1/(K:ℝ))^2 / 18 := by
      unfold factor
      field_simp
      norm_num
    have hdiff : D (walk r l) / factor K + 2 ≤ D (walk r (l ++ [a])) / factor K := by
      field_simp
      linarith
    linarith

end LongTails.Proofs.SignedPair

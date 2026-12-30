import LongTails.Proofs.MeanLogisticDynamics
import LongTails.Proofs.SeparableLogisticComparator

open LongTails.Setups.SeparableLogisticLossGDExpectation
open LongTails.Proofs.SeparableLogisticRareDynamics
open scoped RealInnerProductSpace
open Real

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params}

namespace Family

variable (D : Family p) {w : Point p} {B η : ℝ}

lemma needed {e : ℝ} (hit : loss D.rows w ≤ e) :
    D.G.m * softplus ⟪w,D.A⟫ ≤ e ∧ D.G.m * softplus ⟪w,D.C⟫ ≤ e ∧
    D.G.α * (-⟪w,D.rare⟫) ≤ e := by
  rw [D.value] at hit
  have ⟨hm,_,hb,hr⟩ := D.freq
  have a := mul_nonneg hm.le (softplus_nonneg ⟪w,D.A⟫)
  have b := mul_nonneg hm.le (softplus_nonneg ⟪w,D.C⟫)
  have c := mul_nonneg hr.le (softplus_nonneg ⟪w,D.rare⟫)
  have d := mul_nonneg hb.le (softplus_nonneg ⟪w,D.launch⟫)
  have e := mul_le_mul_of_nonneg_left (neg_le_softplus ⟪w,D.rare⟫) hr.le
  exact ⟨by linarith, by linarith, by linarith⟩

lemma tangent (x : ℝ) : log 2 - x/2 ≤ softplus x := by
  have h := SeparableLogisticComparator.softplus_tangent 0 x
  norm_num [softplus] at h ⊢
  linarith

lemma initial (bp : 0 < B) (hx : D.X B w ≤ 0) (hz : D.Z B w ≤ D.X B w)
    (hy : 0 ≤ D.Y B w) (hu : D.U B w ≤ 0) :
    log 2 ≤ loss D.rows w := by
  have np : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  obtain ⟨ha,hc,hr,hl⟩ := D.scores B w bp
  have hc' : ⟪w,D.A⟫ + ⟪w,D.C⟫ ≤ 0 := by
    rw [ha,hc]; linarith only [mul_nonpos_of_nonneg_of_nonpos bp.le hx]
  have hr' : ⟪w,D.rare⟫ ≤ 0 := hr.trans_le (mul_nonpos_of_nonneg_of_nonpos bp.le (by linarith))
  have hk := D.k_bounds.1
  have hl' : ⟪w,D.launch⟫ ≤ 0 := hl.trans_le (mul_nonpos_of_nonneg_of_nonpos bp.le
    (by linarith [mul_nonneg (mul_nonneg D.q_bounds.1 (show 0 ≤ D.k by linarith)) hy]))
  have hsum : D.G.m+D.G.m+D.G.α+D.G.β = 1 := by
    unfold Groups.m Groups.α Groups.β
    rw [← add_div, ← add_div, ← add_div, div_eq_iff np.ne', one_mul]
    exact_mod_cast D.G.total
  have ⟨hm,_,hb,hα⟩ := D.freq
  rw [D.value]
  have aa : 2*log 2 ≤ softplus ⟪w,D.A⟫ + softplus ⟪w,D.C⟫ :=
    by linarith [tangent ⟪w,D.A⟫, tangent ⟪w,D.C⟫]
  have rr : log 2 ≤ softplus ⟪w,D.rare⟫ := by linarith [tangent ⟪w,D.rare⟫]
  have ll : log 2 ≤ softplus ⟪w,D.launch⟫ := by linarith [tangent ⟪w,D.launch⟫]
  linarith only [mul_le_mul_of_nonneg_left aa hm.le, mul_le_mul_of_nonneg_left rr hα.le,
    mul_le_mul_of_nonneg_left ll hb.le, congrArg (fun t => t*log 2) hsum]

lemma progress (rp : 0 < p.R) (bp : 0 < B) (eq : B = η*p.R^2)
    (w : Point p) (t : ℕ) :
    let v := (step D.rows η)^[t] w
    D.Z B v ≤ D.Z B w + 3*t*D.G.α*(p.γ/p.R)^2 ∧
      D.X B w ≤ D.X B v + t*D.G.α*(p.γ/p.R)^2 ∧ D.U B w ≤ D.U B v := by
  induction t with
  | zero => simp
  | succ t ih =>
    let u := (step D.rows η)^[t] w
    obtain ⟨hm,_,hb,hr⟩ := D.freq
    have h := mul_le_mul_of_nonneg_left (show D.W u ≤ 1 from sigmoid_le_one _)
      (mul_nonneg hr.le (sq_nonneg (p.γ/p.R)))
    have h1 : 0 ≤ (p.γ/p.R)^2*D.G.m*(D.P u+D.Q u) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hm.le) (add_nonneg (sigmoid_nonneg _) (sigmoid_nonneg _))
    have h2 : 0 ≤ (p.γ/p.R)^2*D.G.β*D.V u :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hb.le) (sigmoid_nonneg _)
    have h3 : 0 ≤ D.b^2*D.G.β*D.V u :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hb.le) (sigmoid_nonneg _)
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    dsimp only at ih ⊢
    rw [D.moveZ rp bp eq, D.moveX rp bp eq, D.moveU rp bp eq]
    dsimp only [u] at h h1 h2 h3
    exact ⟨by linarith only [ih.1,h], by linarith only [ih.2.1,h,h1,h2],
      by linarith only [ih.2.2,h3]⟩

def Near (B : ℝ) (v : Point p) : Prop :=
  -B/2^29 ≤ ⟪v,D.A⟫ ∧ -B/2^29 ≤ ⟪v,D.C⟫ ∧ -B/2^32 ≤ ⟪v,D.rare⟫

lemma near (bp : 0 < B) {v : Point p} (hit : loss D.rows v ≤ D.G.α*B/2^32) : D.Near B v := by
  have ⟨a,c,r⟩ := D.needed hit
  have ar : D.G.α ≤ 1 := by
    have np : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
    unfold Groups.α
    rw [div_le_iff₀ np, one_mul]
    exact_mod_cast (show D.G.r ≤ (p.n:ℕ) by rw [← D.G.total]; omega)
  have common (s : ℝ) (hs : D.G.m * softplus s ≤ D.G.α*B/2^32) : -B/2^29 ≤ s := by
    linarith only [hs, mul_le_mul_of_nonneg_right ar bp.le, mul_le_mul_of_nonneg_right D.mass (softplus_nonneg s),
      neg_le_softplus s]
  have h : -⟪v,D.rare⟫ ≤ B/2^32 := le_of_mul_le_mul_left (by linarith only [r]) D.freq.2.2.2
  exact ⟨common _ a, common _ c, by linarith only [h]⟩

structure Large (D : Family p) (B : ℝ) (w : Point p) (t : ℕ) : Prop where
  rp : 0 < p.R
  big : 2^40 ≤ B
  time : (t:ℝ)*D.G.α*(p.γ/p.R)^2 ≤ 1/2^60
  hx : D.X B w ≤ 0
  hz : D.Z B w ≤ D.X B w
  hy : 0 ≤ D.Y B w
  hu : D.U B w ≤ 0

lemma barrier {t : ℕ} (L : D.Large B w t) (eq : B = η*p.R^2)
    (hit : D.Near B ((step D.rows η)^[t] w)) :
    D.Z B w ≥ -(1/2^26) ∧
    |D.Y B ((step D.rows η)^[t] w)| < 1/128 ∧
    ∀ j ≤ t, |D.X B ((step D.rows η)^[j] w)| ≤ 1/2^26 := by
  let v := (step D.rows η)^[t] w
  have big := L.big
  have bp : 0 < B := by linarith
  obtain ⟨ca,cc,r⟩ := hit
  have sc := D.scores B v bp
  rw [sc.1] at ca
  rw [sc.2.1] at cc
  rw [sc.2.2.1] at r
  have rr : D.X B v - D.Z B v ≤ 1/2^32 := by
    apply (mul_le_mul_iff_right₀ bp).mp
    linarith only [r]
  have ax : -(1/2^29) ≤ 2*D.X B v + D.k*D.Y B v := by
    apply (mul_le_mul_iff_right₀ bp).mp
    linarith only [big, ca]
  have cx : -(1/2^29) ≤ 2*D.X B v - D.k*D.Y B v := by
    apply (mul_le_mul_iff_right₀ bp).mp
    linarith only [big, cc]
  have zv : D.Z B v ≤ D.Z B w + 3/2^60 := by
    have pr := (D.progress L.rp bp eq w t).1
    change D.Z B v ≤ _ at pr
    linarith only [pr, L.time]
  have z0 : -(1/2^28) ≤ D.Z B w := by linarith
  have xv : D.X B v ≤ 1/2^30 := by linarith only [rr,zv,L.hz,L.hx]
  refine ⟨by linarith, ?_, ?_⟩
  · change |D.Y B v| < _
    rw [abs_lt]
    have kp : 0 < D.k := by linarith [D.k_bounds.1]
    constructor <;> apply (mul_lt_mul_iff_right₀ kp).mp <;> linarith only [ax,cx,xv,D.k_bounds.1]
  intro j hj
  have tm (i : ℕ) (hi : i ≤ t) : i*D.G.α*(p.γ/p.R)^2 ≤ 1/2^60 := by
    have := D.freq.2.2.2
    exact le_trans (by gcongr) L.time
  have h1 := (D.progress L.rp bp eq w j).2.1
  have h2 := (D.progress L.rp bp eq ((step D.rows η)^[j] w) (t-j)).2.1
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj] at h2
  unfold v at xv
  rw [abs_le]
  constructor <;> linarith only [h1,h2,tm j hj,tm (t-j) (by omega),xv,z0,L.hz]

end Family

end

end LongTails.Proofs.MeanLogistic

import LongTails.Proofs.MeanLogisticTransverse
import LongTails.Proofs.MeanLogisticResonance

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.JointLogistic
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {m K T : ℕ}

def good (I : Instance p) (m K : ℕ) (v : Point p) : Prop :=
  (∀ i j, ¬collision I m v i j) ∧
    (proxy I.val ((m:ℝ)^8) v ≤ 1-4*radius p K ∨
      1+40*radius p K ≤ proxy I.val ((m:ℝ)^8) v)

lemma unit_nonneg (p : Params) (T : ℕ) {q : ℝ} (qp : 0 < q) :
    0 ≤ unitCost p T q := div_nonneg measureReal_nonneg qp.le

lemma finite_space (p : Params) (T : ℕ) (q : ℝ) : vol p (space p T q) ≠ ∞ :=
  finite_ball p _

lemma exceptional (hp : spec.valid p) (I : Instance p) (kp : 0 < K) (km : K ≤ m) (T : ℕ) :
    let q := (m:ℝ)^8
    (vol p).real {v ∈ space p T q | ¬good I m K v} ≤ errors p/K * unitCost p T q := by
  classical
  intro q
  obtain ⟨u,hu,h⟩ := sep I (geom hp).1
  let S := {v ∈ space p T q | ¬good I m K v}
  let A := (Fin p.n × Fin p.n) ⊕ (Signs p × Bool)
  let F : A → Set (Point p) := Sum.elim
    (fun ij => {v ∈ space p T q | collision I m v ij.1 ij.2})
    (fun sb => bandSet I.val q (radius p K) T u sb.1 sb.2)
  have cover (v : Point p) : ∃ i, v ∈ S → v ∈ F i := by
    by_cases hv : v ∈ S
    swap
    · exact ⟨.inl (0,0),fun e => (hv e).elim⟩
    by_cases bad : ∀ i j, ¬collision I m v i j
    · have t := not_or.mp (fun e => hv.2 ⟨bad,e⟩ :
        ¬(proxy I.val q v ≤ 1-4*radius p K ∨ 1+40*radius p K ≤ proxy I.val q v))
      obtain ⟨s,b,a⟩ := band_cover I.val u hv.1 (le_of_not_ge t.1) (le_of_not_ge t.2)
      exact ⟨.inr (s,b),fun _ => a⟩
    push Not at bad
    obtain ⟨i,j,e⟩ := bad
    exact ⟨.inl (i,j),fun _ => ⟨hv.1,e⟩⟩
  choose tag ht using cover
  have cost (i : A) : (vol p).real (F i) ≤ unitCost p T q/K := by
    rcases i with ⟨i,j⟩|⟨s,b⟩
    · exact collision_cost hp I i j kp km T
    exact band_cost hp I hu h (kp.trans_le km) kp s b T
  have sf (i : A) : F i ⊆ space p T q := by
    cases i <;> exact fun _ hv => hv.1
  have count : (Fintype.card A : ℝ) = errors p := by
    simp [A,Signs,errors]
    ring
  rw [← count, div_mul_eq_mul_div,mul_div_assoc]
  apply cover_bound (measure_ne_top_of_subset (Set.sep_subset _ _) (finite_space _ _ _)) tag
  intro i
  apply le_trans _ (cost i)
  apply measureReal_mono _ (measure_ne_top_of_subset (sf i) (finite_space _ _ _))
  rintro v ⟨hv,rfl⟩
  exact ht v hv

def stretchCost (p : Params) (K : ℕ) := (1+2*p.R)/radius p K

lemma expansion (hp : spec.valid p) (I : Instance p) {J : ℝ} (kp : 0 < K)
    (fit : ready p m K J) (i : Fin p.n) {v w : Point p}
    (g : good I m K v) (eq : label I.val ((m:ℝ)^8) m (width p K) v =
      label I.val ((m:ℝ)^8) m (width p K) w)
    (hit : J = 0 ∨ (|⟪v,I.val i⟫| ≤ H p ∧ |⟪w,I.val i⟫| ≤ H p)) :
    let F := step I.val (p.n*(m:ℝ)^8)
    ‖stretch (I.val i) J (v-w)‖ ≤ stretchCost p K * ‖F v - F w‖ := by
  intro F
  have mp := kp.trans_le fit.1
  have qp : 0 < (m:ℝ)^8 := by positivity
  obtain ⟨u,mid,e⟩ := secant_step I.val ((m:ℝ)^8) v w
  let c := fun j => (m:ℝ)^8 * slope (u j)
  have cp (j) : 0 ≤ c j := mul_nonneg qp.le (le_trans
    (by have := (fade_range (u j)).1; positivity) (slope_range _).1)
  have ⟨rp,rs,dp,ds,dr⟩ := controls hp kp
  obtain ⟨a,ha,h⟩ := thin hp I kp fit g.1 eq mid
  have large (j) : 16 ≤ width p K*((m:ℝ)^8 * ‖I.val j‖^2) := by
    have gp := (geom hp).1
    apply fit.2.1.trans
    gcongr
    exact row_min hp I j
  have gap := trace_gap dp ds dr (by linarith) qp (row_pos hp I) large g.2 eq mid
  have b := inverse_bound rp (by linarith) ha cp h gap (v-w)
  have high : J^2 ≤ c i := by
    rcases hit with rfl|⟨hv,hw⟩
    · simpa using cp i
    have t : |u i| ≤ H p := abs_le.mpr
      ⟨(le_min (abs_le.mp hv).1 (abs_le.mp hw).1).trans (mid i).1,
        (mid i).2.trans (max_le (abs_le.mp hv).2 (abs_le.mp hw).2)⟩
    have z : Real.exp (-H p) ≤ fade (u i) := Real.exp_le_exp.mpr (neg_le_neg t)
    apply fit.2.2.2.2.trans
    unfold c
    linarith only [mul_le_mul_of_nonneg_left z qp.le,
      mul_le_mul_of_nonneg_left (slope_range (u i)).1 qp.le]
  have sb := score_bound rp (by linarith) cp (v-w) b i high
  have t : stretch (I.val i) J (v-w) =
      v-w + (J*⟪v-w,I.val i⟫) • I.val i := by
    simp [stretch,smul_smul,real_inner_comm (I.val i),mul_comm]
  unfold F stretchCost
  rw [t,e]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs, div_mul_eq_mul_div,le_div_iff₀ rp]
  have rp' := (geom hp).2.1
  linarith only [b,mul_le_mul_of_nonneg_right sb rp'.le,
    mul_le_mul_of_nonneg_left (row_bound I i)
      (mul_nonneg rp.le (abs_nonneg (J*⟪v-w,I.val i⟫)))]

end

end LongTails.Proofs.MeanLogistic

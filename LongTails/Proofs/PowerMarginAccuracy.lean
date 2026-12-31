import LongTails.Algorithms.PowerMarginDescent
import LongTails.Proofs.PowerMarginDescent

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginWalk
open LongTails.Algorithms.PowerMarginChampion

namespace LongTails.Proofs.PowerMarginAmplify

open Trial PowerMarginTrials PowerMarginWalk PowerMarginDraw
variable {Q X : Type} [MeasurableSpace Q] {p : Kernel Q}
  {cmp : X → X → Trial Q X} {F : X → ℝ} {r e t : ℝ} {bad : X → Prop} {n : ℕ}

lemma scan (hr : r ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ e)
    (ha : ∀ x y, bill p 0 F (cmp x y) ≤ F x + e)
    (hb : ∀ x y, ¬bad y → bill p 0 F (cmp x y) ≤ (1-r)*F x + r*t + e)
    (row : Fin n → X) (x : X) :
    bill p 0 F (fold cmp row x) ≤ F x + n*e ∧
    (¬(∀ i, bad (row i)) → bill p 0 F (fold cmp row x) ≤ (1-r)*F x + r*t + n*e) := by
  induction n generalizing x with
  | zero => simp [fold,bill]
  | succ n ih =>
    let rest := fun i : Fin n => row i.succ
    let T := fun y => bill p 0 F (fold cmp rest y)
    have h₁ : bill p 0 T (cmp x (row 0)) ≤ bill p 0 F (cmp x (row 0)) + n*e := by
      have h := mono p 0 T (fun y => F y+n*e) (cmp x (row 0)) (fun y => (ih rest y).1)
      rwa [offset] at h
    rw [fold, bind_bill, Nat.cast_succ]
    constructor
    · change bill p 0 T (cmp x (row 0)) ≤ _
      linarith only [h₁,ha x (row 0)]
    intro hg
    change bill p 0 T (cmp x (row 0)) ≤ _
    by_cases h : bad (row 0)
    · have hu : ¬(∀ i, bad (rest i)) := fun h' => hg (Fin.forall_fin_succ.mpr ⟨h,h'⟩)
      have h₂ := mono p 0 T (fun y => (1-r)*F y + r*t + n*e) (cmp x (row 0))
        (fun y => (ih rest y).2 hu)
      have hh := affine p 0 F F (cmp x (row 0)) (1-r) 0 (r*t+n*e) 0
      simp only [mul_zero,zero_mul,add_zero] at hh
      simp only [add_assoc] at h₂
      rw [hh] at h₂
      linarith only [h₂,mul_le_mul_of_nonneg_left (ha x (row 0)) (sub_nonneg.mpr hr.2),
        mul_nonneg hr.1 he]
    · linarith only [h₁,hb x (row 0) h]

lemma pass_bound (hr : r ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hf : ∀ x, 0 ≤ F x)
    (ha : ∀ x y, bill p 0 F (cmp x y) ≤ F x + e)
    (hb : ∀ x y, ¬bad y → bill p 0 F (cmp x y) ≤ (1-r)*F x + r*t + e)
    {u : Trial Q (Fin n → X)} (hu : bill p 0 (miss bad) u ≤ 1/2) (x : X) :
    bill p 0 F (sweep cmp u x) ≤ (1-r/2)*F x + r*t + n*e := by
  classical
  have H (row : Fin n → X) : bill p 0 F (fold cmp row x) ≤
      r*F x * miss bad row + ((1-r)*F x + r*t + n*e) := by
    have hh := scan hr he ha hb row x
    unfold miss
    split
    · linarith only [hh.1, mul_nonneg hr.1 ht]
    next h => simpa using hh.2 h
  rw [sweep, bind_bill]
  refine (mono p 0 _ _ u H).trans ?_
  rw [offset,← mul_zero (r*F x),PowerMarginTrials.smul]
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hr.1 (hf x))]

lemma repeat_bound {step : X → Trial Q X} {q : ℝ}
    (hq : 0 ≤ q) (hs : ∀ x, bill p 0 F (step x) ≤ q*F x + (1-q)*t)
    (x : X) (n : ℕ) :
    bill p 0 F (repeatStep step x n) ≤ q^n*(F x-t)+t := by
  induction n with
  | zero => simp [repeatStep,bill]
  | succ n ih =>
    rw [repeatStep,bind_bill]
    refine (mono p 0 _ _ _ hs).trans ?_
    rw [offset,← mul_zero q,PowerMarginTrials.smul,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ih hq]

lemma repeat_depth {step : X → Trial Q X} (x : X) (n : ℕ) {b : ℕ}
    (hs : ∀ y, (step y).depth ≤ b) :
    (repeatStep step x n).depth ≤ n*b := by
  induction n with
  | zero => simp [repeatStep,depth]
  | succ n ih =>
    rw [repeatStep,Nat.succ_mul]
    exact (bind_depth _ _ hs).trans (Nat.add_le_add_right ih _)

end LongTails.Proofs.PowerMarginAmplify

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginWalk
open LongTails.Algorithms.PowerMarginStep LongTails.Algorithms.PowerMarginDescent
open LongTails.Algorithms.PowerMarginChampion
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open OracleTemplate Real

namespace LongTails.Proofs.PowerMarginAccuracy

open PowerMarginWalk PowerMarginDraw PowerMarginTrials PowerMarginSchedule PowerMarginContest
open PowerMarginDescent DuelingReferenceDrift PowerMarginAmplify

variable {d : ℕ} {G : NNReal} {κ β ρ ε : ℝ} {p : Kernel (Pair d)}
  {f : Point d → ℝ} {u : Tune} {z : Point d}

structure Selection (G : NNReal) (κ β ρ ε : ℝ) (u : Tune) (b : ℝ) : Prop where
  radius : (G:ℝ)*(1-u.R) ≤ ε
  rate : u.r ∈ Set.Ioc (0:ℝ) 1
  window : 2*G*u.r ≤ ρ
  tol : 0 < u.t
  margin : 4*u.t ≤ κ * (u.r*ε)^β
  count : 0 < u.n
  tail : 2*exp (-(u.n:ℝ)*u.t^2/8) ≤ b
  error : (u.S+1:ℝ)*(2*G*b) ≤ u.r*ε
  epochs : 2*G*exp (-(u.J:ℝ)*u.r/2) ≤ ε

lemma depth_bound (d : ℕ) (u : Tune) :
    (search d u).depth ≤ u.J * (u.C + (u.S+1)*u.n) := by
  apply repeat_depth
  intro x
  unfold sweep
  refine le_trans (bind_depth _ _ (fun row => fold_depth _ (contest_depth u.r u.t u.n) row x)) ?_
  unfold candidates
  rw [map_depth]
  exact Nat.add_le_add_right (walk_depth _ _ _ _) _

variable {A δ e b : ℝ} {m : ℕ} (H : Conditions d G κ β ρ ε u A δ e m)
    (T : Selection G κ β ρ ε u b)
    (hf : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d))
    (hp : Honest p f κ β ρ) (hb : 0 < β) (hk : 0 < κ) (he : 0 < ε)

lemma bounded_gap (hl : LipschitzOnWith G f (Ball d)) {w : Ball d}
    (hw : IsMinOn f (Ball d) w.val) (v : Point d) (hv : v ∈ Ball d) :
    f v - f w.val ∈ Set.Icc (0:ℝ) (2*G) := by
  refine ⟨sub_nonneg.mpr (hw hv),?_⟩
  have h := hl.dist_le_mul _ hv _ w.property
  rw [Real.dist_eq,dist_eq_norm] at h
  have hn := (norm_sub_le v w.val).trans (show ‖v‖+‖w.val‖ ≤ 2 by
    linarith [norm_ball hv,norm_ball w.property])
  exact (le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (mul_comm _ _)))

include H T hf hl hp hb hk he in
lemma accuracy {w : Ball d} (hw : IsMinOn f (Ball d) w.val) :
    bill p 0 (fun y => f y.val - f w.val) (search d u) ≤ 11*ε := by
  let F := fun y : Ball d => f y.val-f w.val
  let z := u.R • w.val
  have hr := T.rate.1
  have hR := H.radius.1
  have hz : ‖z‖ ≤ u.R := by
    rw [show z = u.R • w.val from rfl,norm_smul,Real.norm_of_nonneg hR]
    exact mul_le_of_le_one_right hR (norm_ball w.property)
  have hz' : f z - f w.val ≤ ε := by
    have h := hl.dist_le_mul _ (mem_ball (hz.trans H.radius.2)) _ w.property
    rw [Real.dist_eq,dist_comm,dist_eq_norm,show w.val-z=(1-u.R) • w.val by simp [z,sub_smul],
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr H.radius.2)] at h
    exact (le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (sub_nonneg.mpr H.radius.2) (norm_ball w.property))
      (by positivity)).trans T.radius))
  let bad := fun y : Ball d => f z + 2*ε < f y.val
  have hhit := search_hits H hf hl hp hb hk he hz
  let cmp := contest (d := d) u.r u.t u.n
  let B := 2*G*b
  have hb₀ : 0 ≤ b := (show 0 ≤ 2*exp (-(u.n:ℝ)*u.t^2/8) by positivity).trans T.tail
  have hB : 0 ≤ B := by unfold B; positivity
  have ht (x y : Ball d) := contest_bill hf hl hp hb hk T.rate T.window T.tol he T.margin T.count
    T.tail x y (f w.val) (bounded_gap hl hw)
  have ha (x y) : bill p 0 F (cmp x y) ≤ F x + B :=
    (ht x y).trans (add_le_add (min_le_left _ _) le_rfl)
  have hh (x y) (hy : ¬bad y) : bill p 0 F (cmp x y) ≤ (1-u.r)*F x+u.r*(4*ε)+B := by
    have he₁ : f y.val-f w.val+ε ≤ 4*ε := by
      unfold bad at hy
      linarith
    exact (ht x y).trans (add_le_add ((min_le_right _ _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left he₁ hr.le))) le_rfl)
  let q := 1-u.r/2
  have hq : 0 ≤ q := by unfold q; linarith [T.rate.2]
  have hs x : bill p 0 F (sweep cmp (candidates d u) x) ≤ q*F x+(1-q)*(10*ε) := by
    have h := pass_bound ⟨hr.le,T.rate.2⟩ hB (by positivity : 0 ≤ 4*ε)
      (fun y => (bounded_gap hl hw _ y.property).1) ha hh hhit x
    rw [Nat.cast_add,Nat.cast_one] at h
    change bill p 0 F _ ≤ q*F x + u.r*(4*ε) + (u.S+1:ℝ)*(2*G*b) at h
    unfold q at *
    linarith only [h,T.error]
  let x := retract (0 : Point d)
  refine (repeat_bound hq hs x u.J).trans ?_
  have hq' : q^u.J ≤ exp (-(u.J:ℝ)*u.r/2) := by
    rw [show -(u.J:ℝ)*u.r/2 = u.J*(-u.r/2) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ hq (by unfold q; linarith [add_one_le_exp (-u.r/2)]) _
  have hl' : F x - 10*ε ≤ 2*G := by
    unfold F
    linarith only [(bounded_gap hl hw _ x.property).2,he]
  have h₁ := mul_le_mul_of_nonneg_left hl' (pow_nonneg hq u.J)
  linarith only [h₁,T.epochs,mul_le_mul_of_nonneg_left hq' (by positivity : (0:ℝ) ≤ 2*G)]

end LongTails.Proofs.PowerMarginAccuracy

end

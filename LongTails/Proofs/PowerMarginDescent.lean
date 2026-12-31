import LongTails.Algorithms.PowerMarginDescent
import LongTails.Proofs.PowerMarginTrials
import LongTails.Proofs.PowerMarginStep

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginWalk

namespace LongTails.Proofs.PowerMarginWalk

open Trial PowerMarginTrials PowerMarginDraw DuelingBinaryTesting

variable {Q X Y : Type} [MeasurableSpace Q] {p : Kernel Q}

lemma map_depth (u : Trial Q X) (f : X → Y) : (u.map f).depth = u.depth := by
  induction u <;> simp_all [Trial.map,Trial.bind,depth]

lemma limit_depth (u : Trial Q X) (n : ℕ) (y : Y) (k : X → ℕ → Trial Q Y)
    (h : ∀ x m, (k x m).depth ≤ m) :
    (limit y k u n).depth ≤ n := by
  induction u generalizing n with
  | done x => exact h x n
  | coin t l ih => exact max_le (ih true n) (ih false n)
  | ask q hq l ih =>
    cases n with
    | zero => exact le_rfl
    | succ n => exact Nat.succ_le_succ (max_le (ih true n) (ih false n))

lemma walk_depth (step : X → Trial Q X) (s n : ℕ) (x : X) :
    (walk step s n x).depth ≤ n := by
  induction s generalizing x n with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    rw [walk]
    apply limit_depth
    intro y m
    rw [map_depth]
    exact ih _ _

lemma copies_depth (u : Trial Q X) (n : ℕ) :
    (copies u n).depth ≤ n*u.depth := by
  induction n with
  | zero => simp [copies,depth]
  | succ n ih =>
    rw [copies,Nat.succ_mul,add_comm (n*u.depth)]
    exact bind_depth _ _ fun x => by rw [map_depth]; exact ih

lemma fold_depth (compare : X → X → Trial Q X) {b : ℕ}
    (h : ∀ x y, (compare x y).depth ≤ b) {n : ℕ} (row : Fin n → X) (x : X) :
    (fold compare row x).depth ≤ n*b := by
  induction n generalizing x with
  | zero => simp [fold,depth]
  | succ n ih =>
    rw [fold,Nat.succ_mul,add_comm (n*b)]
    exact (bind_depth _ _ (fun y => ih _ y)).trans (Nat.add_le_add_right (h _ _) _)

lemma limit_bill (u : Trial Q X) (n : ℕ) (y : Y) (k : X → ℕ → Trial Q Y)
    (F : Y → ℝ) (V : X → ℝ) {c a : ℝ} (hc : 0 ≤ c) (hv : ∀ x, 0 ≤ V x)
    (hy : F y ≤ a + n*c)
    (h : ∀ x m, m ≤ n → bill p 0 F (k x m) ≤ V x+a+(n-(m:ℝ))*c) :
    bill p 0 F (limit y k u n) ≤ bill p c V u + a := by
  induction u generalizing n a with
  | done x => simpa [limit,bill] using h x n le_rfl
  | coin t l ih =>
    rw [limit,bill,bill]
    exact (mix_le t (ih true n hy h) (ih false n hy h)).trans_eq (by unfold mix; ring)
  | ask q hq l ih =>
    cases n with
    | zero =>
      rw [limit,bill]
      exact (by simpa using hy : F y ≤ a).trans
        (le_add_of_nonneg_left (positive p c V _ hc hv))
    | succ n =>
      have hh b := ih b n (a := a+c) (by push_cast at hy; linarith only [hy])
        (fun x m hm => by
          have := h x m (by omega)
          push_cast at this
          linarith only [this])
      rw [limit,bill,bill,zero_add]
      exact (mix_le (p q) (hh true) (hh false)).trans_eq (by unfold mix; ring)

noncomputable def miss (bad : X → Prop) {n : ℕ} (row : Fin n → X) : ℝ := by
  classical
  exact if ∀ i, bad (row i) then 1 else 0

lemma miss_unit (bad : X → Prop) {n : ℕ} (row : Fin n → X) : miss bad row ∈ Set.Icc (0:ℝ) 1 := by
  unfold miss
  split <;> norm_num

lemma walk_bound (step : X → Trial Q X) (bad : X → Prop) (V : X → ℝ) {c r : ℝ}
    (hv : ∀ x, 0 ≤ V x) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hs : ∀ x, bad x → bill p c V (step x) + r ≤ V x)
    {S N : ℕ} (hS : 1 ≤ S*r) (hN : 1 ≤ N*c)
    (s n : ℕ) (h₁ : s ≤ S) (h₂ : n ≤ N) (x : X) :
    bill p 0 (miss bad) (walk step s n x) ≤ V x + (S-(s:ℝ))*r + (N-(n:ℝ))*c := by
  classical
  have hs' : 0 ≤ (S-(s:ℝ))*r := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h₁)) hr
  have hn' : 0 ≤ (N-(n:ℝ))*c := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h₂)) hc
  induction s generalizing n x with
  | zero =>
    rw [walk,bill,Nat.cast_zero]
    linarith only [(miss_unit bad (fun _ : Fin 1 => x)).2,hS,hv x,hn']
  | succ s ih =>
    rw [walk]
    let a : ℝ := (S-(s:ℝ))*r + (N-(n:ℝ))*c
    have ht : 0 ≤ (S-(s:ℝ))*r := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.le_of_succ_le h₁)) hr
    by_cases hx : bad x
    · refine le_trans (b := bill p c V (step x) + a) ?_ ?_
      · apply limit_bill _ _ _ _ _ _ hc hv
        · unfold a
          linarith only [ht,hN,(miss_unit bad (fun _ : Fin (s+1+1) => x)).2]
        intro y m hm
        rw [map_bill]
        have he : (fun z : Fin (s+1) → X => miss bad (Fin.cons x z)) = miss bad := by
          funext z
          simp [miss,Fin.forall_fin_succ,hx]
        rw [he]
        have hm' := hm.trans h₂
        have hh := ih m (Nat.le_of_succ_le h₁) hm' y ht
          (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm')) hc)
        unfold a
        linarith only [hh]
      · unfold a
        push_cast
        linarith only [hs x hx]
    · refine le_trans (b := 0) ?_ ?_
      · have he (u : Trial Q X) (n : ℕ) :
            bill p 0 (miss bad) (limit (fun _ : Fin (s+1+1) => x)
              (fun y m => (walk step s m y).map (Fin.cons x)) u n) = 0 := by
          induction u generalizing n with
          | done y =>
            rw [limit,map_bill]
            simp [miss,Fin.forall_fin_succ,hx,constant]
          | coin t k ih => simp only [limit,bill,ih,mix,mul_zero,add_zero]
          | ask q h k ih =>
            cases n with
            | zero => simp [limit,bill,miss,hx]
            | succ n => simp only [limit,bill,ih,mix,mul_zero,add_zero]
        rw [he]
      ·
        exact add_nonneg (add_nonneg (hv x) hs') hn'

end LongTails.Proofs.PowerMarginWalk

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginChampion
open LongTails.Setups.StronglyConvexDueling (Point Ball score)
open LongTails.Setups.PowerMarginConvex
open Real MeasureTheory

namespace LongTails.Proofs.PowerMarginContest

open PowerMarginWalk PowerMarginDraw PowerMarginTrials PowerMarginVotes
open PowerMarginConfidence PowerMarginSchedule DuelingReferenceDrift Trial

variable {d n : ℕ} {p : Kernel (Pair d)} {f : Point d → ℝ}
variable {r β κ ρ t ε e : ℝ} {G : NNReal}

def Honest (p : Kernel (Pair d)) (f : Point d → ℝ) (κ β ρ : ℝ) : Prop :=
  ∀ x y : Ball d, f x.val - f y.val ∈ Set.Ioc 0 ρ →
    κ * (f x.val - f y.val)^β ≤ bias p x y

lemma contest_depth (r t : ℝ) (n : ℕ) (x y : Ball d) :
    (contest r t n x y).depth ≤ n := by
  have he : ∀ (m : ℕ) (u : Trial (Pair d) ℝ), u.depth = 1 → (total u m).depth ≤ m := by
    intro m u hu
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [total,add_comm m 1,← hu]
      exact bind_depth _ _ fun x => by rw [map_depth]; exact ih
  unfold contest LongTails.Algorithms.PowerMarginSearch.average
  simp only [map_depth]
  exact he _ _ (by simp [duel,vote,depth])

lemma contest_bill (hf : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d))
    (hp : Honest p f κ β ρ) (hb : 0 < β) (hk : 0 < κ)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (hw : 2*G*r ≤ ρ)
    (ht : 0 < t) (he : 0 < ε) (hm : 4*t ≤ κ * (r*ε)^β)
    (hn : 0 < n) (hd : 2*exp (-(n:ℝ)*t^2/8) ≤ e)
    (x y : Ball d) (a : ℝ)
    (hz : ∀ v ∈ Ball d, f v - a ∈ Set.Icc (0:ℝ) (2*G)) :
    bill p 0 (fun w => f w.val-a) (contest r t n x y) ≤
      min (f x.val-a) ((1-r)*(f x.val-a)+r*(f y.val-a+ε)) + 2*G*e := by
  let z := partialStep r x y
  have hr₀ := hr.1
  have hr₁ := sub_nonneg.mpr hr.2
  have hxy : ‖x.val - y.val‖ ≤ 2 := (norm_sub_le _ _).trans
    (by linarith [norm_ball x.property,norm_ball y.property])
  have heq : z.val = (1-r) • x.val + r • y.val := retract_eq
    (hf.1 x.property y.property hr₁ hr₀.le (by ring))
  have hmix : f z.val ≤ (1-r)*f x.val + r*f y.val := by
    rw [heq]
    exact hf.2 x.property y.property hr₁ hr₀.le (by ring)
  have hgap : |f x.val - f z.val| ≤ ρ := by
    have h := hl.dist_le_mul _ x.property _ z.property
    rw [Real.dist_eq,dist_eq_norm,heq,show x.val-((1-r) • x.val+r • y.val) =
      r • (x.val-y.val) by module,norm_smul,Real.norm_of_nonneg hr₀.le] at h
    rw [heq]
    exact h.trans (by linarith only [hw,mul_le_mul_of_nonneg_left hxy (show 0 ≤ (G:ℝ)*r by positivity)])
  let B := min (f x.val-a) ((1-r)*(f x.val-a)+r*(f y.val-a+ε))
  let F := fun u : ℝ => f (if t < u then z else x).val - a
  have hgood u (hu : |u-bias p x z| ≤ t) : F u ≤ B := by
    have hu₁ := abs_le.mp hu
    unfold F B
    split
    next h =>
      have hy : f z.val ≤ f x.val := by
        by_contra! h'
        have hh := hp z x ⟨by linarith,by linarith [(abs_le.mp hgap).1]⟩
        rw [PowerMarginSchedule.flip] at hh
        have hpos : 0 ≤ κ * (f z.val - f x.val)^β :=
          mul_nonneg hk.le (rpow_nonneg (by linarith) _)
        linarith
      exact le_min (by linarith) (by nlinarith)
    next h =>
      have hh : f x.val - f z.val ≤ r*ε := by
        by_contra! h'
        have hpos : 0 < r*ε := by positivity
        have h'₁ := hp x z ⟨by linarith,(abs_le.mp hgap).2⟩
        linarith only [h'₁,hu₁.1,ht,h,hm,mul_le_mul_of_nonneg_left (rpow_le_rpow hpos.le h'.le hb.le) hk.le]
      exact le_min le_rfl (by linarith)
  have hB : 0 ≤ B := le_min (hz _ x.property).1 (add_nonneg
    (mul_nonneg hr₁ (hz _ x.property).1)
    (mul_nonneg hr₀.le (add_nonneg (hz _ y.property).1 he.le)))
  have hall u : F u ≤ B + 2*G := (hz _ (if t < u then z else x).property).2.trans
    (le_add_of_nonneg_left hB)
  unfold contest
  rw [map_bill]
  exact control p (duel x z) (m := bias p x z) (vote_mgf p measurable_const measurable_const)
    ht hn (by positivity : (0:ℝ) ≤ 2*G) hd F hgood hall

end LongTails.Proofs.PowerMarginContest

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginWalk
open LongTails.Algorithms.PowerMarginStep LongTails.Algorithms.PowerMarginDescent
open LongTails.Algorithms.PowerMarginProbes
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open OracleTemplate Real

namespace LongTails.Proofs.PowerMarginDescent

open PowerMarginWalk PowerMarginDraw PowerMarginTrials PowerMarginSchedule PowerMarginContest
open PowerMarginTranslation PowerMarginLattice DuelingReferenceDrift

variable {d : ℕ} {G : NNReal} {κ β ρ ε : ℝ} {p : Kernel (Pair d)}
  {f : Point d → ℝ} {u : Tune} {z : Point d}

structure Conditions (d : ℕ) (G : NNReal) (κ β ρ ε : ℝ) (u : Tune) (A δ e : ℝ) (m : ℕ) : Prop where
  mesh : Mesh d u.L u.K m A δ
  level : Levels u.s e u.N u.M
  width : 0 < u.σ
  radius : u.R ∈ Set.Icc (0:ℝ) 1
  interior : u.R + u.σ*(√d*u.L) < 1
  window : 2*G*u.σ*(√d*u.L) ≤ ρ
  slack : (G:ℝ)*(δ + 2*u.σ*(√d*u.L)) ≤ ε
  range : 4*G*u.σ*u.L ≤ 2^u.M*(u.σ*ε/A)
  density : 640*δ ≤ 1/(6*2^u.M)
  confidence : 2*(u.M+1:ℝ)*e ≤ 1/(6*2^u.M)
  margin : 4*u.s ≤ κ * min ((2^u.M*(u.σ*ε/A))^β) (2^u.M*(u.σ*ε/A)^β)
  rate : 0 < u.η
  small : 360*u.η*A*(u.M+1:ℝ)*2^u.M ≤ 1
  steps : 1 ≤ u.S*(u.η*A/(60*2^u.M)/8)
  cost : 1 ≤ u.C*((u.η*A)^2*(1/u.N)/8)

variable {A δ e : ℝ} {m : ℕ} (H : Conditions d G κ β ρ ε u A δ e m)
    (hf : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d))
    (hp : Honest p f κ β ρ) (hb : 0 < β) (hk : 0 < κ) (he : 0 < ε)

include H hf hl hp hb hk he in
lemma advance_bill (hz : ‖z‖ ≤ u.R) (x : Point d)
    (hg : f z + 2*ε < f (clip u.R x)) :
    bill p ((u.η*A)^2*(1/u.N)/8) (fun y => ‖clip u.R y-z‖^2/8) (advance u x) +
      u.η*A/(60*2^u.M)/8 ≤ ‖clip u.R x-z‖^2/8 := by
  have hr := H.radius.1
  have ha : 0 < A := by linarith [H.mesh.base]
  have hs := H.width
  let X := clip u.R x
  let Z := fun i : Grid d u.L u.K => X + u.σ • vec i
  have hx : ‖X‖ ≤ u.R := norm_clip_le hr x
  have hi (i : Grid d u.L u.K) : ‖Z i‖ < 1 := by
    apply lt_of_le_of_lt (norm_add_le _ _) _
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact lt_of_le_of_lt (add_le_add hx (mul_le_mul_of_nonneg_left (vec_le i) hs.le)) H.interior
  have hZ (i) : Z i ∈ Ball d := mem_ball (hi i).le
  have hq (i j) : f (Z i) - f (Z j) ≤ ρ := by
    have hh := hl.dist_le_mul _ (hZ i) _ (hZ j)
    rw [Real.dist_eq,dist_eq_norm] at hh
    have hn : ‖Z i - Z j‖ ≤ u.σ * (√d*u.L+√d*u.L) := by
      dsimp [Z]
      rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (vec_le i) (vec_le j))) hs.le
    exact (le_abs_self _).trans (hh.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans
      (by linarith only [H.window])))
  have heq (i : Grid d u.L u.K) : (probe X u.σ i).val = Z i := retract_eq (hZ i)
  have h₁ (i j : Grid d u.L u.K) (h : f (Z j) < f (Z i)) :
      κ * (f (Z i) - f (Z j))^β ≤ bias p (probe X u.σ i) (probe X u.σ j) := by
    rw [← heq,← heq j]
    apply hp
    rw [heq,heq]
    exact ⟨sub_pos.mpr h,hq i j⟩
  have h₂ := PowerMarginStep.progress H.mesh H.level hf hl
    (mem_ball (hx.trans H.radius.2)) (mem_ball (hz.trans H.radius.2)) hs hi he H.slack hg
    H.range H.density H.confidence (fun i j => signal (by positivity) hb hk H.margin (h₁ i j) (h₁ j i))
    (norm_clip_sub_le hr hz) H.rate H.small
  have h₃ := mono p ((u.η*A)^2*(1/u.N)) (fun y => ‖clip u.R y-z‖^2) (fun y => ‖y-z‖^2)
    (advance u x) (fun y => pow_le_pow_left₀ (norm_nonneg _) (norm_clip_sub_le hr hz y) 2)
  have hs₁ : bill p ((u.η*A)^2*(1/u.N)) (fun y => ‖y-z‖^2) (advance u x) +
      u.η*A/(60*2^u.M) ≤ ‖clip u.R x-z‖^2 := h₂
  simp_rw [div_eq_inv_mul (α := ℝ) _ 8]
  rw [PowerMarginTrials.smul]
  linarith only [hs₁,h₃]

include H hf hl hp hb hk he in
lemma search_hits (hz : ‖z‖ ≤ u.R) :
    bill p 0 (miss (fun y : Ball d => f z + 2*ε < f y.val)) (candidates d u) ≤ 1/2 := by
  have ha : 0 < A := by linarith [H.mesh.base]
  have ht := H.rate
  have hw := walk_bound (advance u) (fun y => f z+2*ε < f (clip u.R y))
    (fun y => ‖clip u.R y-z‖^2/8) (fun _ => by positivity) (by positivity) (by positivity)
    (advance_bill H hf hl hp hb hk he hz) H.steps H.cost u.S u.C le_rfl le_rfl 0
  have hr := H.radius.1
  have hn : ‖clip u.R (0 : Point d)-z‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [norm_clip_le (v := (0 : Point d)) hr,H.radius.2])
  have hu : ∀ x : Point d, (retract (clip u.R x)).val = clip u.R x :=
    fun x => retract_eq (mem_ball ((norm_clip_le hr x).trans H.radius.2))
  simp only [candidates,map_bill,miss,hu]
  simp only [sub_self,zero_mul,add_zero] at hw
  exact hw.trans (by linarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2])

end LongTails.Proofs.PowerMarginDescent

end

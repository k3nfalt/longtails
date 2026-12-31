import LongTails.Algorithms.PowerMarginSearch
import LongTails.Proofs.DuelingBinaryTesting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

section

open MeasureTheory LongTails.Algorithms.PowerMarginSearch
open scoped unitInterval

namespace LongTails.Proofs.PowerMarginTrials

open DuelingBinaryTesting Trial
variable {Q X Y : Type} [MeasurableSpace Q]

abbrev Kernel (Q : Type) := (I → Q) → I

noncomputable def bill (p : Kernel Q) (c : ℝ) (F : X → ℝ) : Trial Q X → ℝ
  | done x => F x
  | coin t l => mix t (bill p c F (l true)) (bill p c F (l false))
  | ask q _ l => c + mix (p q) (bill p c F (l true)) (bill p c F (l false))

variable (p : Kernel Q) (c : ℝ) (F G : X → ℝ) (u : Trial Q X)

lemma mix_le (t : I) {a b y z : ℝ} (ha : a ≤ y) (hb : b ≤ z) :
    mix t a b ≤ mix t y z := add_le_add (mul_le_mul_of_nonneg_left ha t.property.1)
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr t.property.2))

lemma bind_bill (k : X → Trial Q Y) (g : Y → ℝ) :
    bill p c g (u.bind k) = bill p c (fun x => bill p c g (k x)) u := by
  induction u <;> simp_all only [Trial.bind, bill]

lemma map_bill (k : X → Y) (g : Y → ℝ) :
    bill p c g (u.map k) = bill p c (fun x => g (k x)) u := by
  simp only [Trial.map, bind_bill, bill]

lemma mono (h : ∀ x, F x ≤ G x) :
    bill p c F u ≤ bill p c G u := by
  induction u with
  | done x => exact h x
  | coin t l ih => exact mix_le t (ih true) (ih false)
  | ask q _ l ih => exact add_le_add le_rfl (mix_le (p q) (ih true) (ih false))

lemma constant (a : ℝ) : bill p 0 (fun _ => a) u = a := by
  induction u <;> simp_all only [bill,mix] <;> ring

lemma positive (hc : 0 ≤ c) (h : ∀ x, 0 ≤ F x) : 0 ≤ bill p c F u := by
  induction u with
  | done x => exact h x
  | coin t l ih =>
    simpa only [bill,mix, mul_zero,add_zero] using mix_le t (ih true) (ih false)
  | ask q _ l ih =>
    apply add_nonneg hc
    simpa only [mix, mul_zero,add_zero] using mix_le (p q) (ih true) (ih false)

lemma affine (a b r d : ℝ) :
    bill p (a*c+b*d) (fun x => a*F x+b*G x+r) u =
      a*bill p c F u+b*bill p d G u+r := by
  induction u <;> simp_all only [bill,mix] <;> ring

lemma add (d : ℝ) :
    bill p (c+d) (fun x => F x + G x) u = bill p c F u + bill p d G u := by
  simpa using affine p c F G u 1 1 0 d

lemma offset (r : ℝ) :
    bill p c (fun x => F x+r) u = bill p c F u+r := by
  simpa using affine p c F F u 1 0 r 0

lemma smul (r : ℝ) :
    bill p (r*c) (fun x => r*F x) u = r*bill p c F u := by
  simpa using affine p c F F u r 0 0 0

lemma cut_depth (x : X) (n : ℕ) : (u.cut x n).depth ≤ n := by
  induction u generalizing n with
  | done => simp [cut,depth]
  | coin t k ih => exact max_le (ih true n) (ih false n)
  | ask q h k ih =>
    cases n with
    | zero => exact le_rfl
    | succ m => exact Nat.succ_le_succ (max_le (ih true m) (ih false m))

lemma cut_bill (hc : 0 ≤ c) (hf : ∀ x, 0 ≤ F x) (x : X) (n : ℕ) (hx : F x ≤ n*c) :
    bill p 0 F (u.cut x n) ≤ bill p c F u := by
  suffices h : bill p 0 F (u.cut x n) ≤ bill p c F u + max 0 (F x - n*c) by
    rwa [max_eq_left (sub_nonpos.mpr hx), add_zero] at h
  clear hx
  induction u generalizing n with
  | done y => exact le_add_of_nonneg_right (le_max_left _ _)
  | coin t k ih =>
    refine (mix_le t (ih true n) (ih false n)).trans_eq ?_
    simp only [bill, mix]
    ring
  | ask q h k ih =>
    cases n with
    | zero =>
      simp only [cut, bill, Nat.cast_zero, zero_mul, sub_zero]
      exact (le_max_right _ _).trans (le_add_of_nonneg_left (positive p c F (ask q h k) hc hf))
    | succ m =>
      rw [cut, bill, zero_add, bill]
      refine (mix_le (p q) (ih true m) (ih false m)).trans ?_
      have hs : max 0 (F x - m*c) ≤ c + max 0 (F x - (m+1:ℝ)*c) := by
        apply max_le (add_nonneg hc (le_max_left _ _))
        linarith only [le_max_right (0:ℝ) (F x - (m+1:ℝ)*c)]
      simp only [mix, Nat.cast_succ]
      linarith only [hs]

end LongTails.Proofs.PowerMarginTrials

end

section

open LongTails.Algorithms.PowerMarginSearch
open scoped unitInterval

namespace LongTails.Proofs.PowerMarginDraw

open Trial DuelingBinaryTesting PowerMarginTrials
variable {Q X : Type} [MeasurableSpace Q]

lemma mass_nonneg (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (s : List X) : 0 ≤ mass w s := by
  induction s with
  | nil => exact le_rfl
  | cons x s ih => exact add_nonneg (hw x) ih

lemma pick_bill (p : Kernel Q) (c : ℝ) (F w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (x₀ : X) (s : List X) :
    mass w s * bill p c F (pick w x₀ s) = mass (fun x => w x * F x) s := by
  induction s with
  | nil => simp [mass]
  | cons x s ih =>
    have hx := hw x
    have hs := mass_nonneg w hw s
    have he : mass w (x::s) = w x + mass w s := rfl
    have hr : mass (fun x => w x * F x) (x::s) =
        w x * F x + mass (fun x => w x * F x) s := rfl
    rw [hr, ← ih]
    by_cases h : 0 < mass w (x::s)
    · have ht : w x / mass w (x::s) ∈ I :=
        ⟨div_nonneg hx h.le,(div_le_one h).mpr (by linarith)⟩
      rw [pick, dite_eq_left ht,bill]
      simp only [Bool.false_eq_true,ite_false,ite_true,bill,mix]
      field_simp
      rw [he]
      ring
    · rw [show mass w (x::s) = 0 by linarith,zero_mul,
        show w x = 0 by linarith,show mass w s = 0 by linarith]
      ring

lemma draw_bill [Fintype X] (p : Kernel Q) (c : ℝ) (F w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (ht : ∑ x, w x = 1) (x₀ : X) :
    bill p c F (draw w x₀) = ∑ x, w x * F x := by
  simpa only [draw,mass,Finset.sum_map_toList,ht,one_mul] using
    pick_bill p c F w hw x₀ Finset.univ.toList

lemma pick_depth (w : X → ℝ) (x₀ : X) (s : List X) :
    (pick (Q := Q) w x₀ s).depth = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [pick]; split <;> simp [depth, ih]

lemma bind_depth {Y : Type} (u : Trial Q X) (k : X → Trial Q Y)
    {m : ℕ} (h : ∀ x, (k x).depth ≤ m) : (u.bind k).depth ≤ u.depth + m := by
  induction u with
  | done x => simpa only [Trial.bind,depth,zero_add] using h x
  | coin t l ih =>
    rw [Trial.bind,depth,depth]
    exact max_le ((ih true).trans (by omega)) ((ih false).trans (by omega))
  | ask q hq l ih =>
    rw [Trial.bind,depth,depth]
    have := ih true
    have := ih false
    omega

end LongTails.Proofs.PowerMarginDraw

end

section

open Real LongTails.Algorithms.PowerMarginSearch
open LongTails.Setups.StronglyConvexDueling (score)
open scoped unitInterval

namespace LongTails.Proofs.PowerMarginVotes

open Trial PowerMarginTrials DuelingBinaryTesting

variable {Q : Type} [MeasurableSpace Q] (p : Kernel Q)
variable {q r : I → Q} (hq : Measurable q) (hr : Measurable r)

lemma vote_cost (c : ℝ) (F : ℝ → ℝ) :
    bill p c F (vote q r hq hr) =
      c + mix ((1+(p q:ℝ)-p r)/2) (F 1) (F (-1)) := by
  simp only [vote, bill, ite_true,Bool.false_eq_true,ite_false,score,neg_neg,mix]
  ring

lemma vote_mean :
    bill p 0 id (vote q r hq hr) = (p q:ℝ) - p r := by
  rw [vote_cost]
  simp only [mix, id]
  ring

lemma mgf {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    mix z (exp (t*(1-(2*z-1)))) (exp (t*(-1-(2*z-1)))) ≤ exp (2*t^2) := by
  have hn := sub_nonneg.mpr hz.2
  have h₁ : exp (t*(1-(2*z-1))) ≤ mix z 1 (exp (2*t)) := by
    let w := t*(1-(2*z-1))
    have h := add_le_add (mul_le_mul_of_nonneg_left (add_one_le_exp (-w)) hz.1)
      (mul_le_mul_of_nonneg_left (add_one_le_exp (2*t-w)) hn)
    have hh := mul_le_mul_of_nonneg_right h (exp_pos w).le
    rw [add_mul,add_mul,mul_assoc _ (exp _),mul_assoc _ (exp _),← exp_add, ← exp_add] at hh
    rw [neg_add_cancel,sub_add_cancel,exp_zero] at hh
    unfold mix
    dsimp [w] at hh
    linarith only [hh]
  have h₂ : exp (t*(-1-(2*z-1))) ≤ mix z (exp (-(2*t))) 1 := by
    let w := t*(-1-(2*z-1))
    have h := add_le_add (mul_le_mul_of_nonneg_left (add_one_le_exp (-(2*t)-w)) hz.1)
      (mul_le_mul_of_nonneg_left (add_one_le_exp (-w)) hn)
    have hh := mul_le_mul_of_nonneg_right h (exp_pos w).le
    rw [add_mul,add_mul,mul_assoc _ (exp _),mul_assoc _ (exp _),← exp_add, ← exp_add] at hh
    rw [neg_add_cancel,sub_add_cancel,exp_zero] at hh
    unfold mix
    dsimp [w] at hh
    linarith only [hh]
  have h₃ : cosh (2*t) ≤ exp (2*t^2) := by
    rw [show 2*t^2 = (2*t)^2/2 by ring]
    exact cosh_le_exp_half_sq _
  have h₄ : 1 ≤ exp (2*t^2) := one_le_exp (by positivity)
  unfold mix at *
  rw [cosh_eq] at h₃
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hz.1,mul_le_mul_of_nonneg_left h₂ hn,
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hz.1 hn),
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg z),mul_le_mul_of_nonneg_left h₄ (sq_nonneg (1-z))]

lemma vote_mgf (t : ℝ) :
    bill p 0 (fun x => exp (t*(x-((p q:ℝ)-p r)))) (vote q r hq hr) ≤ exp (2*t^2) := by
  rw [vote_cost, zero_add]
  have h : (1+(p q:ℝ)-p r)/2 ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> linarith [(p q).property.1,(p q).property.2,(p r).property.1,(p r).property.2]
  simpa only [show 2*((1+(p q:ℝ)-p r)/2)-1 = (p q:ℝ)-p r by ring] using mgf h t

variable (u : Trial Q ℝ)

lemma total_cost {c : ℝ} (hu : ∀ a, bill p c (fun _ => a) u = c+a) (n : ℕ) (b : ℝ) :
    bill p c (fun _ => b) (total u n) = n*c+b := by
  induction n with
  | zero => simp [total,bill]
  | succ n ih =>
    simp only [total,bind_bill,map_bill,ih,hu,Nat.cast_succ]
    ring

lemma total_mgf (m t : ℝ) (hu : bill p 0 (fun x => exp (t*(x-m))) u ≤ exp (2*t^2)) (n : ℕ) :
    bill p 0 (fun x => exp (t*(x-n*m))) (total u n) ≤ exp (n*(2*t^2)) := by
  have scale (v : Trial Q ℝ) (f : ℝ → ℝ) (a : ℝ) :
      bill p 0 (fun x => a*f x) v = a*bill p 0 f v := by simpa using smul p 0 f v a
  induction n with
  | zero => simp [total,bill]
  | succ n ih =>
    simp only [total,bind_bill,map_bill,Nat.cast_succ]
    have he (x y : ℝ) : t*(x+y-(n+1)*m) = t*(x-m)+t*(y-n*m) := by ring
    simp_rw [he, exp_add, scale]
    rw [add_mul,one_mul,exp_add]
    apply le_trans (mono p 0 _ (fun x => exp (n*(2*t^2))*exp (t*(x-m))) u
      (fun x => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right ih (exp_pos _).le))
    rw [scale]
    exact mul_le_mul_of_nonneg_left hu (exp_pos _).le

end LongTails.Proofs.PowerMarginVotes

end

section

open Real LongTails.Algorithms.PowerMarginSearch
open scoped unitInterval

namespace LongTails.Proofs.PowerMarginConfidence

open Trial PowerMarginTrials PowerMarginVotes
variable {Q : Type} [MeasurableSpace Q] (p : Kernel Q) (u : Trial Q ℝ)
variable {m t c : ℝ} {n : ℕ}

lemma flag {a b : ℝ} (h : b < |a|) : 1 ≤ exp (a-b) + exp (-a-b) := by
  by_cases h₀ : 0 ≤ a
  · rw [abs_of_nonneg h₀] at h
    exact (one_le_exp (by linarith : 0 ≤ a-b)).trans (le_add_of_nonneg_right (exp_pos _).le)
  rw [abs_of_neg (not_le.mp h₀)] at h
  exact (one_le_exp (by linarith : 0 ≤ -a-b)).trans (le_add_of_nonneg_left (exp_pos _).le)

lemma confidence (hu : ∀ s, bill p 0 (fun x => exp (s*(x-m))) u ≤ exp (2*s^2))
    (ht : 0 < t) (hn : 0 < n) :
    bill p 0 (fun x => if t < |x-m| then 1 else 0) (average u n) ≤
      2 * exp (-(n:ℝ)*t^2/8) := by
  let s := t/4
  let b := n*t^2/4
  let F := fun z x => exp (z*(x-(n:ℝ)*m)-b)
  have h₁ (z : ℝ) (hz : z^2 = s^2) :
      bill p 0 (F z) (total u n) ≤ exp (-(n:ℝ)*t^2/8) := by
    have he : F z = fun x => exp (-b) * exp (z*(x-(n:ℝ)*m)) := by
      funext x
      simp only [F,← exp_add]
      congr 1
      ring
    have hb := mul_le_mul_of_nonneg_left (total_mgf p u m z (hu z) n) (exp_pos (-b)).le
    rw [he,← mul_zero (exp (-b)), PowerMarginTrials.smul]
    refine hb.trans_eq ?_
    rw [← exp_add,hz]
    dsimp [s,b]
    congr 1
    ring
  have h₂ (x : ℝ) : (if t < |x/n-m| then (1:ℝ) else 0) ≤ F s x + F (-s) x := by
    split
    next h =>
      have hn₀ : 0 < (n:ℝ) := by positivity
      rw [show F s x + F (-s) x =
        exp (s*(x-(n:ℝ)*m)-b)+exp (-(s*(x-(n:ℝ)*m))-b) by simp [F]]
      apply flag
      rw [abs_mul,abs_of_pos (show 0 < s by unfold s; positivity)]
      rw [div_sub' hn₀.ne',abs_div,abs_of_pos hn₀,lt_div_iff₀ hn₀] at h
      unfold b s
      nlinarith only [mul_lt_mul_of_pos_left h ht]
    · unfold F; positivity
  unfold average
  rw [map_bill]
  refine (mono p 0 _ _ (total u n) h₂).trans ?_
  have hh := add p 0 (F s) (F (-s)) (total u n) 0
  rw [add_zero] at hh
  rw [hh,two_mul]
  exact add_le_add (h₁ s rfl) (h₁ (-s) (neg_sq _))

lemma average_bill (hu : ∀ a, bill p c (fun _ => a) u = c+a) (n : ℕ) (G : ℝ → ℝ) :
    bill p c G (average u n) = n*c + bill p 0 G (average u n) := by
  have hh := add p c (fun _ => 0) G (average u n) 0
  simp only [add_zero, zero_add] at hh
  rw [hh]
  congr 1
  simpa only [average,map_bill,add_zero] using total_cost p u hu n 0

lemma control (hu : ∀ s, bill p 0 (fun x => exp (s*(x-m))) u ≤ exp (2*s^2))
    (ht : 0 < t) (hn : 0 < n) {δ B D : ℝ} (hD : 0 ≤ D)
    (he : 2 * exp (-(n:ℝ)*t^2/8) ≤ δ)
    (F : ℝ → ℝ) (h : ∀ x, |x-m| ≤ t → F x ≤ B) (h' : ∀ x, F x ≤ B+D) :
    bill p 0 F (average u n) ≤ B + D*δ := by
  let b := fun x => if t < |x-m| then (1:ℝ) else 0
  have hh x : F x ≤ D*b x+B := by
    unfold b
    split
    · linarith [h' x]
    next ht' => simpa using h x (le_of_not_gt ht')
  refine (mono p 0 _ _ (average u n) hh).trans ?_
  rw [offset,← mul_zero D, PowerMarginTrials.smul, add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((confidence p u hu ht hn).trans he) hD)

end LongTails.Proofs.PowerMarginConfidence

end

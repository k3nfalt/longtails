import LongTails.Proofs.PowerMarginView

open Real Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginFields

open PowerMarginHash PowerMarginMesh PowerMarginJet PowerMarginMoment PowerMarginView
    PowerMarginRipple

abbrev Tags (m d n : ℕ) := Label m d n × Label m d n

variable {d m n : ℕ} {h : ℝ}

noncomputable def atom (h : ℝ) (i : Tags m d n) (x : Space d) :=
  weight h x i.1 * weight (2*h) x i.2

noncomputable def square (h : ℝ) (i : Tags m d n × Tags m d n) (x : Space d) :=
  atom h i.1 x * atom h i.2 x

noncomputable def speed (m : ℕ) (h : ℝ) := rate m h + rate m (2*h)

lemma positive {h : ℝ} (hh : 0 < h) (m : ℕ) : 0 ≤ rate m h := by
  have := zero_le_one.trans Cpos
  unfold rate
  positivity

lemma speed_nonneg (hh : 0 < h) (m : ℕ) : 0 ≤ speed m h :=
  add_nonneg (positive hh _) (positive (by positivity) _)

lemma speed_one (hh : 0 < h) (hu : h ≤ 1) (hm : 1 ≤ m) : 1 ≤ speed m h := by
  have ht : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hr : 1 ≤ (m:ℝ)*C/h :=
    (one_le_div hh).mpr (hu.trans (one_le_mul_of_one_le_of_one_le ht Cpos))
  exact le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le hr (by linarith))
    (positive (by positivity) _)

lemma smooth {x : Space d} (hh : 0 < h) (hn : √d < (n:ℝ)*h)
    (hx : ‖x‖ ≤ 1) (v : Space d) (u : Label m d n) :
    Smooth (fun t : ℝ => weight h (x+t • v) u) :=
  fun k => ((PowerMarginJet.along hh hn hx u.1 v).1 u.2 k).div_const _

lemma regular {x : Space d} (hh : 0 < h) (hn : √d < (n:ℝ)*h)
    (hx : ‖x‖ ≤ 1) (v : Space d) (i : Tags m d n) :
    Smooth (fun t : ℝ => atom h i (x+t • v)) :=
  fun k => (smooth hh hn hx v i.1 k).mul
    (smooth (h:=2*h) (by positivity) (by nlinarith) hx v i.2 k)

lemma tensor {x v : Space d} (hh : 0 < h) (hn : √d < (n:ℝ)*h)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (m : ℕ) :
    Bound (fun i : Tags m d n => fun t => atom h i (x+t • v)) (speed m h) :=
  pair (positive hh _) (positive (by positivity) _)
    (control hh hn hx hv _) (control (h:=2*h) (by positivity) (by nlinarith) hx hv _)

noncomputable def singleView (hh : 0 < h) (hn : √d < (n:ℝ)*h) (m : ℕ) :
    View (lift (atom (m:=m) (d:=d) (n:=n) h)) (speed m h) :=
  make _ (fun _ v hx => regular hh hn hx v)
    (fun _ _ hx hv => tensor hh hn hx hv _) (speed_nonneg hh _)

noncomputable def doubleView (hh : 0 < h) (hn : √d < (n:ℝ)*h) (m : ℕ) :
    View (lift (square (m:=m) (d:=d) (n:=n) h)) (speed m h + speed m h) :=
  make _ (fun _ v hx i k => (regular hh hn hx v i.1 k).mul (regular hh hn hx v i.2 k))
    (fun _ _ hx hv => pair (speed_nonneg hh _) (speed_nonneg hh _)
      (tensor hh hn hx hv _) (tensor hh hn hx hv _))
    (add_nonneg (speed_nonneg hh _) (speed_nonneg hh _))

end LongTails.Proofs.PowerMarginFields

import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds

def scale : ℤ := 1000000

noncomputable def val (a : ℤ) : ℝ := (a : ℝ) / (scale : ℝ)

lemma val_mono {a b : ℤ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [scale])

lemma val_add (a b : ℤ) : val (a+b) = val a + val b := by simp [val, add_div]
lemma val_neg (a : ℤ) : val (-a) = -val a := by simp [val,neg_div]

lemma val_min (a b : ℤ) : val (min a b) = min (val a) (val b) :=
  (show Monotone val from fun _ _ h => val_mono h).map_min
lemma val_max (a b : ℤ) : val (max a b) = max (val a) (val b) :=
  (show Monotone val from fun _ _ h => val_mono h).map_max

def down (a b : ℤ) : ℤ := a*b/scale
def up (a b : ℤ) : ℤ := -down (-a) b

lemma down_le (a b : ℤ) : val (down a b) ≤ val a * val b := by
  have h := Int.ediv_mul_le (a*b) (show (scale : ℤ) ≠ 0 by decide)
  have h' : ((a*b/scale : ℤ):ℝ) * (scale:ℝ) ≤ (a:ℝ)*b := by exact_mod_cast h
  dsimp only [down,val]
  norm_num [scale] at h' ⊢
  linarith only [h']

lemma le_up (a b : ℤ) : val a * val b ≤ val (up a b) := by
  rw [up,val_neg,←neg_le_neg_iff,neg_neg]
  simpa [val_neg] using down_le (-a) b

structure Span where
  lo : ℤ
  hi : ℤ
  deriving Inhabited, Repr

def Span.Holds (s : Span) (x : ℝ) : Prop := val s.lo ≤ x ∧ x ≤ val s.hi

def const (a : ℤ) : Span := ⟨a,a⟩
def plus (a b : Span) : Span := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Span) : Span := ⟨-a.hi,-a.lo⟩
def smaller (a b : Span) : Span := ⟨min a.lo b.lo,min a.hi b.hi⟩
def larger (a b : Span) : Span := ⟨max a.lo b.lo,max a.hi b.hi⟩

def times (a b : Span) : Span :=
  ⟨min (min (down a.lo b.lo) (down a.lo b.hi)) (min (down a.hi b.lo) (down a.hi b.hi)),
   max (max (up a.lo b.lo) (up a.lo b.hi)) (max (up a.hi b.lo) (up a.hi b.hi))⟩

lemma hConst (a : ℤ) : (const a).Holds (val a) := ⟨le_rfl,le_rfl⟩
lemma hPlus {a b x y} (hx : Span.Holds a x) (hy : Span.Holds b y) : (plus a b).Holds (x+y) := by
  simpa [Span.Holds,plus,val_add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)
lemma hNeg {a x} (hx : Span.Holds a x) : (neg a).Holds (-x) := by
  simpa [Span.Holds,neg,val_neg] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)
lemma hSmaller {a b x y} (hx : Span.Holds a x) (hy : Span.Holds b y) : (smaller a b).Holds (min x y) := by
  simpa [Span.Holds,smaller,val_min] using And.intro (min_le_min hx.1 hy.1) (min_le_min hx.2 hy.2)
lemma hLarger {a b x y} (hx : Span.Holds a x) (hy : Span.Holds b y) : (larger a b).Holds (max x y) := by
  simpa [Span.Holds,larger,val_max] using And.intro (max_le_max hx.1 hy.1) (max_le_max hx.2 hy.2)

private lemma corners {a b p q x y t : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : p ≤ y ∧ y ≤ q)
    (h₁ : t ≤ a*p) (h₂ : t ≤ a*q) (h₃ : t ≤ b*p) (h₄ : t ≤ b*q) : t ≤ x*y := by
  have h (u : ℝ) (ha : t ≤ u*p) (hb : t ≤ u*q) : t ≤ u*y := by
    rcases le_total 0 u with h|h
    · exact ha.trans (mul_le_mul_of_nonneg_left hy.1 h)
    · exact hb.trans (mul_le_mul_of_nonpos_left hy.2 h)
  rcases le_total 0 y with h'|h'
  · exact (h a h₁ h₂).trans (mul_le_mul_of_nonneg_right hx.1 h')
  · exact (h b h₃ h₄).trans (mul_le_mul_of_nonpos_right hx.2 h')

lemma hTimes {a b x y} (hx : Span.Holds a x) (hy : Span.Holds b y) : (times a b).Holds (x*y) := by
  constructor
  · dsimp only [times]
    simp only [val_min]
    apply corners hx hy <;> first
      | exact (min_le_left ..).trans ((min_le_left ..).trans (down_le ..))
      | exact (min_le_left ..).trans ((min_le_right ..).trans (down_le ..))
      | exact (min_le_right ..).trans ((min_le_left ..).trans (down_le ..))
      | exact (min_le_right ..).trans ((min_le_right ..).trans (down_le ..))
  · dsimp only [times]
    simp only [val_max]
    rw [← neg_le_neg_iff]
    rw [← neg_mul]
    apply corners (show -val a.hi ≤ -x ∧ -x ≤ -val a.lo from ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩) hy
    all_goals rw [neg_mul,neg_le_neg_iff]
    all_goals first
      | exact (le_up ..).trans ((le_max_left ..).trans (le_max_left ..))
      | exact (le_up ..).trans ((le_max_right ..).trans (le_max_left ..))
      | exact (le_up ..).trans ((le_max_left ..).trans (le_max_right ..))
      | exact (le_up ..).trans ((le_max_right ..).trans (le_max_right ..))

def quotLo (a b : ℤ) : ℤ := (a*scale)/b

lemma quotLo_le {a b : ℤ} (bp : 0 < b) : val (quotLo a b) ≤ val a / val b := by
  have h := Int.ediv_mul_le (a*scale) bp.ne'
  have h' : (((a*scale)/b:ℤ):ℝ)*(b:ℝ) ≤ (a:ℝ)*(scale:ℝ) := by exact_mod_cast h
  have p : (0:ℝ)<b := by exact_mod_cast bp
  have pb : 0 < val b := div_pos p (by norm_num [scale])
  apply (le_div_iff₀ pb).2
  dsimp only [quotLo,val]; norm_num [scale] at h' ⊢
  linarith only [h']

end LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds

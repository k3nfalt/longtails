import LongTails.Proofs.SeparableLogisticFiniteFace.Five.Interval

namespace LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds

instance : Add Span := ⟨plus⟩
instance : Neg Span := ⟨neg⟩
instance : Sub Span := ⟨fun a b => plus a (neg b)⟩
instance : Mul Span := ⟨times⟩
instance : Min Span := ⟨smaller⟩
instance : Max Span := ⟨larger⟩

lemma hSub {a b x y} (hx : Span.Holds a x) (hy : Span.Holds b y) :
    (a-b).Holds (x-y) := by
  change (plus a (neg b)).Holds _
  rw [sub_eq_add_neg]; exact hPlus hx (hNeg hy)

def recip (s : Span) : Span :=
  ⟨quotLo scale s.hi, -quotLo (-scale) s.lo⟩

lemma hRecip {s : Span} {x : ℝ} (h : s.Holds x) (p : 0 < s.lo) :
    (recip s).Holds (1/x) := by
  have ps : 0 < val s.lo := div_pos (by exact_mod_cast p) (by norm_num [scale])
  have px := ps.trans_le h.1
  have ph : 0 < s.hi := by
    have hh := px.trans_le h.2
    dsimp [val,scale] at hh
    exact_mod_cast (by linarith : 0 < (s.hi:ℝ))
  constructor
  · exact (by simpa [val,scale] using quotLo_le (a:=scale) ph : val (quotLo scale s.hi) ≤ 1/val s.hi).trans
      (one_div_le_one_div_of_le px h.2)
  · apply (one_div_le_one_div_of_le ps h.1).trans
    change 1 / val s.lo ≤ val (-quotLo (-scale) s.lo)
    rw [val_neg,← neg_le_neg_iff,neg_neg]
    convert quotLo_le (a:= -scale) p using 1
    norm_num [val,scale]
    ring

structure CloudBox (α : Type) where
  z : α
  r : α
  C : α
  H : α
  w : α
  d : α
  A : α
  deriving Inhabited

def CloudBox.Holds (b : CloudBox Span) (x : CloudBox ℝ) :=
  b.z.Holds x.z ∧ b.r.Holds x.r ∧ b.C.Holds x.C ∧ b.H.Holds x.H ∧
  b.w.Holds x.w ∧ b.d.Holds x.d ∧ b.A.Holds x.A

def K (q : ℤ → α) := q 641030
def L (q : ℤ → α) := q 3571440
def B (q : ℤ → α) := q 1000010

def mCloud [Add α] [Sub α] [Mul α] (q : ℤ → α) (x : CloudBox α) (invD : α) :=
  (q 1000000 + x.z) * q 500000 - q 2000000 * x.A * invD

def mDense [Sub α] [Mul α] (q : ℤ → α) (x : CloudBox α) (invD₂ : α) :=
  (x.d*x.z-q 2000000)*invD₂

def minRead (x : CloudBox Span) : ℤ :=
  let m := max (-641030) (mCloud const x (recip x.d)).lo
  let d₂ := x.d - const 2000000
  if 0 < d₂.lo then max m (mDense const x (recip d₂)).lo else m

def heat [Add α] [Sub α] [Mul α] [Max α] (q : ℤ → α) (x : CloudBox α) (m invD : α) :=
  max (x.d*x.z+(q 3000000-x.d)*m) (q 3000000-q 4000000*x.A*invD)*q 500000
    - x.r + m*x.H-q 1000

def crop (x : CloudBox Span) : CloudBox Span :=
  let pre := heat const x (const (minRead x)) (recip x.d)
  {x with C := ⟨max x.C.lo (quotLo pre.lo 641030),x.C.hi⟩}

structure Geometry (x : CloudBox ℝ) (m : ℝ) : Prop where
  dense : 2 < x.d → x.d*x.z-2 ≤ (x.d-2)*m
  cloud : (1+x.z)/2-2*x.A/x.d ≤ m
  sep : -(641030/1000000) ≤ m
  prior : max (x.d*x.z+(3-x.d)*m) (3-4*x.A/x.d)/2-x.r+m*x.H-1/1000 ≤ 641030/1000000*x.C
  dose : x.d ≤ 3
  past : 0 ≤ x.H
  counter : 0 ≤ x.w
  heavy : 1 ≤ x.d

open Lean Meta in
private partial def encloseGoal (g : MVarId) : MetaM Unit := g.withContext do
  let goal ← zetaReduce (← instantiateMVars (← g.getType))
  let some x := goal.consumeMData.getAppArgs.back? | throwError "expected real enclosure"
  let x := x.consumeMData
  let th := match x.getAppFn.constName? with
    | some ``HAdd.hAdd => some ``hPlus
    | some ``HSub.hSub => some ``hSub
    | some ``HMul.hMul => some ``hTimes
    | some ``Min.min => some ``hSmaller
    | some ``Max.max => some ``hLarger
    | some ``Neg.neg => some ``hNeg
    | some ``val => some ``hConst
    | _ => none
  match th with
  | some t =>
    for child in ← g.apply (← mkConstWithFreshMVarLevels t) do
      encloseGoal child
  | none => g.assumption

open Lean.Elab.Tactic in
def enclose : TacticM Unit := do
  encloseGoal (← getMainGoal)

lemma read_le {b x m} (hb : CloudBox.Holds b x) (hp : 0 < b.d.lo) (g : Geometry x m) :
    val (minRead b) ≤ m := by
  obtain ⟨hz,_,_,_,_,hd,ha⟩ := hb
  have hq := hRecip hd hp
  have h₁ : (mCloud const b (recip b.d)).Holds (mCloud val x (1/x.d)) := by unfold mCloud; run_tac enclose
  have h₁' : val (mCloud const b (recip b.d)).lo ≤ m :=
    h₁.1.trans (by convert g.cloud using 1; dsimp [mCloud,val,scale];ring)
  have sep : val (-641030) ≤ m := by convert g.sep using 1; norm_num [val,scale]
  simp only [minRead]
  split
  · rename_i h₂
    have hh := hSub hd (hConst 2000000)
    have hq₂ : (recip (b.d - const 2000000)).Holds (1 / (x.d - val 2000000)) := hRecip hh h₂
    have hh' : 2 < x.d := by
      have pos : 0 < val (b.d - const 2000000).lo := div_pos (by exact_mod_cast h₂) (by norm_num [scale])
      have lt := pos.trans_le hh.1
      norm_num [val,scale] at lt; linarith
    have h₃ : (mDense const b (recip (b.d-const 2000000))).Holds
          (mDense val x (1/(x.d-val 2000000))) := by unfold mDense; run_tac enclose
    rw [val_max,val_max]
    apply max_le (max_le sep h₁')
    apply h₃.1.trans
    have gt : 0 < x.d-2 := sub_pos.mpr hh'
    have bound : (x.d*x.z-2)/(x.d-2) ≤ m := (div_le_iff₀ gt).2 ((g.dense hh').trans_eq (mul_comm _ _))
    norm_num [mDense,val,scale]
    simpa [div_eq_mul_inv] using bound
  · rw [val_max]; exact max_le sep h₁'

lemma hCrop {b x m} (hb : CloudBox.Holds b x) (hp : 0 < b.d.lo) (g : Geometry x m) :
    (crop b).Holds x := by
  have read := read_le hb hp g
  obtain ⟨hz,hr,hC,hH,hw,hd,ha⟩ := hb
  have recipH := hRecip hd hp
  let u := val (minRead b)
  have pre : (heat const b (const (minRead b)) (recip b.d)).Holds (heat val x u (1/x.d)) := by
    unfold heat u; run_tac enclose
  have mono₁ := mul_le_mul_of_nonneg_left read (sub_nonneg.mpr g.dose)
  have mono₂ := mul_le_mul_of_nonneg_right read g.past
  have chi : heat val x u (1/x.d) ≤ 641030/1000000*x.C := by
    apply le_trans _ g.prior
    have ma := max_le_max_right (3-4*x.A/x.d) (add_le_add_right mono₁ (x.d*x.z))
    unfold heat u
    norm_num [val,scale]
    norm_num only [val,scale,div_eq_mul_inv] at ma mono₂ ⊢
    linarith only [ma,mono₂]
  have q := quotLo_le (a:=(heat const b (const (minRead b)) (recip b.d)).lo) (show (0:ℤ)<641030 by decide)
  have p : 0 < val 641030 := by norm_num [val,scale]
  refine ⟨hz,hr,⟨?_,hC.2⟩,hH,hw,hd,ha⟩
  change val (max _ _) ≤ _
  rw [val_max]
  apply max_le hC.1 (q.trans ((div_le_iff₀ p).2 ?_))
  convert pre.1.trans chi using 1
  norm_num [val,scale];ring

end LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds

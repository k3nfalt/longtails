import LongTails.Proofs.SeparableLogisticFiniteFace.Five.Score

namespace LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds

inductive Axis | z | r | C | H | w | d | A
  deriving DecidableEq, Inhabited, Repr

def axis (b : CloudBox α) : Axis → α
  | .z => b.z
  | .r => b.r
  | .C => b.C
  | .H => b.H
  | .w => b.w
  | .d => b.d
  | .A => b.A

def choose (b : CloudBox α) (j : Axis) (v : α) : CloudBox α :=
  match j with
  | .z => {b with z:=v}
  | .r => {b with r:=v}
  | .C => {b with C:=v}
  | .H => {b with H:=v}
  | .w => {b with w:=v}
  | .d => {b with d:=v}
  | .A => {b with A:=v}

def halves (b : CloudBox Span) (j : Axis) :=
  let a := axis b j
  let m := (a.lo+a.hi)/2
  (choose b j ⟨a.lo,m⟩, choose b j ⟨m,a.hi⟩)

lemma cover {b x} (hx : CloudBox.Holds b x) (j : Axis) :
    (halves b j).1.Holds x ∨ (halves b j).2.Holds x := by
  let v := val (((axis b j).lo+(axis b j).hi)/2)
  have hv := le_total (axis x j) v
  cases j <;> rcases hv with h|h
  all_goals dsimp [CloudBox.Holds,Span.Holds] at hx
  all_goals dsimp [axis,v] at h
  all_goals dsimp [halves,axis,choose,CloudBox.Holds,Span.Holds]
  all_goals tauto


def bottom (b : CloudBox Span) : CloudBox Span := {b with C := const b.C.lo}

def shortfall (b : CloudBox Span) : ℤ :=
  let a := bottom b
  10000-(yValue a).lo-max 0 (bonus const a).lo

def doneBox (b : CloudBox Span) : Bool :=
  b.C.hi < b.C.lo || 10000000 < b.C.lo+b.H.lo || (0 ≤ b.C.lo && shortfall b ≤ 0)

def start : CloudBox Span :=
  ⟨⟨179480,1000000⟩,⟨-1000000,333340⟩,⟨0,10000000⟩,⟨0,10000000⟩,
   ⟨0,2000000⟩,⟨1000000,3000000⟩,⟨0,2250000⟩⟩

def Pass (x : CloudBox ℝ) := 10 < x.C+x.H ∨ 1/100 ≤ direct val x ∨ 1/100 ≤ prefixGain val x

lemma passed_done {b x} (hx : CloudBox.Holds b x) (g : Geometry x m) (h : doneBox b) : Pass x := by
  obtain ⟨hz,hr,hc,hh,hw,hd,ha⟩ := hx
  simp only [doneBox,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h)|⟨cp,h⟩
  · have falseBound := (hc.1.trans hc.2)
    have hn : b.C.lo ≤ b.C.hi := by
      dsimp [val,scale] at falseBound
      exact_mod_cast (show (b.C.lo:ℝ)≤b.C.hi by linarith)
    omega
  · left
    have vi : (10000000:ℝ) < (b.C.lo:ℝ)+(b.H.lo:ℝ) := by exact_mod_cast h
    obtain ⟨h₁,_⟩ := hc
    obtain ⟨h₂,_⟩ := hh
    norm_num [val,scale] at h₁ h₂
    linarith
  · right
    let a := val b.C.lo
    let y : CloudBox ℝ := {x with C:=a}
    have hb : (bottom b).Holds y := ⟨hz,hr,hConst _,hh,hw,hd,ha⟩
    have an : 0 ≤ a := div_nonneg (by exact_mod_cast cp) (by norm_num [scale])
    apply passMono x a an hc.1 g.past g.counter g.heavy
    have cur := yLower hb g.counter (by dsimp [y];linarith only [g.heavy])
    have old := (hBonus hb).1
    have price : (10000:ℤ) ≤ (yValue (bottom b)).lo+max 0 (bonus const (bottom b)).lo := by
      dsimp only [shortfall] at h;omega
    have p := val_mono price
    rw [val_add,val_max] at p
    have t : val 10000 = 1/100 := by norm_num [val,scale]
    rw [t,show val 0=0 by norm_num [val,scale]] at p
    rcases le_total (val (bonus const (bottom b)).lo) 0 with cl|cl
    · left;rw [max_eq_left cl] at p;linarith only [p,cur]
    · right;rw [max_eq_right cl] at p
      change 1/100 ≤ prefixGain val y
      rw [←bonus_eq];linarith only [p,cur,old]

def Sound (b : CloudBox Span) := ∀ (x : CloudBox ℝ) (m : ℝ), b.Holds x → Geometry x m → Pass x

lemma localBox (b : CloudBox Span) (ok : decide (0 < b.d.lo) && doneBox (crop b) = true) : Sound b := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact fun _ _ h g => passed_done (hCrop h ok.1 g) g ok.2

lemma splitBox (b : CloudBox Span) (j : Axis) (lo hi : CloudBox Span)
    (eq : halves (crop b) j = (lo,hi)) (ok : decide (0 < b.d.lo) = true)
    (hl : Sound lo) (hr : Sound hi) : Sound b := by
  intro x m h g
  have hs := cover (hCrop h (of_decide_eq_true ok) g) j
  rw [eq] at hs
  exact hs.elim (fun h => hl x m h g) (fun h => hr x m h g)

end LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds

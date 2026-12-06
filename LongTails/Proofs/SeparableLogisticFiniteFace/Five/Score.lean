import LongTails.Proofs.SeparableLogisticFiniteFace.Five.Box

namespace LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds

def reach [Add α] [Sub α] [Mul α] [Min α] [Max α] [Neg α] (q : ℤ → α) (x : CloudBox α) :=
  min x.w (min (max (q 0) (K q-q 2000000*x.r)*x.w)
    (max (q 0) (K q-q 2000000*x.r)+max (q 0) (-(q 2000000*x.r))*max (q 0) (x.w-q 1000000)))

def oldWork [Add α] [Mul α] [Min α] (q : ℤ → α) (x : CloudBox α) :=
  min (q 3000000*x.H) (x.H*x.H)+q 666680*x.H+
    min (q 3000000*x.C) (min (q 2000000*x.H) (x.C*x.H))

def newWork [Add α] [Sub α] [Mul α] [Min α] [Max α] [Neg α] (q : ℤ → α) (x : CloudBox α) :=
  x.d*x.d*x.z+q 2000000*x.d*x.r+q 2000000*x.d*reach q x

def direct [Add α] [Sub α] [Mul α] [Min α] [Max α] [Neg α] (q : ℤ → α) (x : CloudBox α) :=
  let T := x.w+x.d
  T*(q 5000000+q 2000000*(x.C+x.H)+T)-L q*newWork q x-B q*x.w

def prefixGain [Add α] [Sub α] [Mul α] [Min α] [Max α] [Neg α] (q : ℤ → α) (x : CloudBox α) :=
  let T := x.C+x.H+x.w+x.d
  T*(q 5000000+T)-B q*(x.w+x.C)-L q*(oldWork q x+newWork q x-q 750000*x.A)

def bonus [Add α] [Sub α] [Mul α] [Min α] (q : ℤ → α) (x : CloudBox α) :=
  x.C*(q 5000000-B q+x.C+q 2000000*x.H)+x.H*(q 5000000+x.H)-L q*(oldWork q x-q 750000*x.A)

lemma bonus_eq (x : CloudBox ℝ) : direct val x + bonus val x = prefixGain val x := by
  unfold direct bonus prefixGain
  norm_num [B,L,val,scale]
  ring

lemma hBonus {b x} (h : CloudBox.Holds b x) : (bonus const b).Holds (bonus val x) := by
  obtain ⟨hz,hr,hC,hH,hw,hd,ha⟩ := h
  dsimp only [bonus,oldWork,B,L]
  run_tac enclose

end LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds

namespace LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds

private lemma pairedPrice {C H:ℝ} (c:0≤C) :
    min (3*C) (min (2*H) (C*H))=min (min 3 H*C) (2*H) := by
  rw [min_mul_of_nonneg _ _ c]
  rw [mul_comm H C];simp only [min_assoc,min_comm,min_left_comm]

private lemma minShift {p q a:ℝ} (pq:p≤q) : min q a-min p a≤q-p := by
  rcases le_total p a with h|h
  · rw [min_eq_left h];linarith only [min_le_left q a]
  · rw [min_eq_right h,min_eq_right (h.trans pq)]
    linarith only [pq]

private lemma oldShift (x:CloudBox ℝ) (C:ℝ) (c:0≤C) (h:C≤x.C) (H:0≤x.H) :
    oldWork val x-oldWork val {x with C:=C}≤min 3 x.H*(x.C-C) := by
  dsimp only [oldWork]
  rw [show val 3000000=3 by norm_num [val,scale],show val 2000000=2 by norm_num [val,scale]]
  rw [pairedPrice (c.trans h),pairedPrice c]
  have p:0≤min (3:ℝ) x.H:=le_min (by norm_num) H
  have f:=minShift (a:=2*x.H) (mul_le_mul_of_nonneg_left h p)
  linarith only [f]

lemma directMono (x:CloudBox ℝ) (C:ℝ) (h:C≤x.C) (w:0≤x.w) (d:1≤x.d) :
    direct val {x with C:=C}≤direct val x := by
  unfold direct
  have eq:newWork val {x with C:=C}=newWork val x:=rfl
  rw [eq];dsimp only
  rw [show val 2000000=2 by norm_num [val,scale]]
  nlinarith only [mul_nonneg (show 0≤x.w+x.d by linarith only [w,d]) (sub_nonneg.mpr h)]

lemma prefixMono (x:CloudBox ℝ) (C:ℝ) (c:0≤C) (h:C≤x.C) (H:0≤x.H) (w:0≤x.w) (d:1≤x.d) :
    prefixGain val {x with C:=C}≤prefixGain val x := by
  unfold prefixGain
  have eq:newWork val {x with C:=C}=newWork val x:=rfl
  rw [eq];dsimp only
  have f:=oldShift x C c h H
  have ls:0≤5+2*x.H+2*x.d-val 1000010-val 3571440*min 3 x.H:=by
    norm_num [val,scale]
    rcases le_total x.H 3 with small|big
    · rw [min_eq_right small];linarith only [small,d]
    · rw [min_eq_left big];linarith only [big,d]
  have p:=mul_nonneg (sub_nonneg.mpr h) ls
  have lp:0≤val 3571440:=by norm_num [val,scale]
  have a:=mul_le_mul_of_nonneg_left f lp
  have sq:=mul_nonneg (sub_nonneg.mpr h) (show 0≤x.C+C+2*x.w by linarith only [c,h,w])
  dsimp only [B,L] at *
  rw [show val 5000000=5 by norm_num [val,scale]]
  nlinarith only [a,p,sq]

lemma passMono (x:CloudBox ℝ) (C:ℝ) (c:0≤C) (h:C≤x.C) (H:0≤x.H) (w:0≤x.w) (d:1≤x.d) :
    1/100≤direct val {x with C:=C} ∨ 1/100≤prefixGain val {x with C:=C} →
    1/100≤direct val x ∨ 1/100≤prefixGain val x := by
  exact Or.imp (fun h₁=>h₁.trans (directMono x C h w d)) (fun h₂=>h₂.trans (prefixMono x C c h H w d))

end LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds

namespace LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds
variable {α : Type}

def ySlope [Add α] [Sub α] [Mul α] [Min α] [Max α] (q:ℤ→α) (x:CloudBox α) :=
  q 5000000-B q+q 2000000*(x.C+x.H)+x.d*(q 2000000-q 2000000*L q*min (q 1000000) (max (q 0) (K q-q 2000000*x.r)))
def yBase [Add α] [Sub α] [Mul α] (q:ℤ→α) (x:CloudBox α) :=
  x.d*(q 5000000+q 2000000*(x.C+x.H)+x.d*(q 1000000-L q*x.z)-q 2000000*L q*x.r)
def yBound [Add α] [Sub α] [Mul α] [Min α] [Max α] (q:ℤ→α) (x:CloudBox α) (p:α) :=
  x.w*(ySlope q x+q 2000000*p)-p*p+yBase q x
def yAt (b:CloudBox Span) := max 0 (min 2000000 (-(ySlope const b).lo/2))
def yValue (b:CloudBox Span) := yBound const b (const (yAt b))

lemma yAbstract (x:CloudBox ℝ) (p:ℝ) (hw:0≤x.w) (hd:0≤x.d) :
    yBound val x p≤direct val x := by
  have gain : reach val x ≤ min (val 1000000) (max (val 0) (K val-val 2000000*x.r))*x.w := by
    rw [min_mul_of_nonneg _ _ hw]
    unfold reach
    refine le_min ?_ ((min_le_right ..).trans (min_le_left ..))
    rw [show val 1000000=1 by norm_num [val,scale],one_mul]
    exact min_le_left ..
  have rate:0≤L val:=by norm_num [L,val,scale]
  have z:=mul_le_mul_of_nonneg_left gain (mul_nonneg rate hd)
  unfold direct newWork yBound ySlope yBase
  rw [show val 2000000=2 by norm_num [val,scale],show val 1000000=1 by norm_num [val,scale],
    show val 5000000=5 by norm_num [val,scale]]
  rw [show val 2000000=2 by norm_num [val,scale],show val 1000000=1 by norm_num [val,scale]] at z
  nlinarith only [z,sq_nonneg (x.w-p)]

lemma yLower {b x} (hb:CloudBox.Holds b x) (hw:0≤x.w) (hd:0≤x.d) :
    val (yValue b).lo≤direct val x := by
  have h:(yValue b).Holds (yBound val x (val (yAt b))) := by
    obtain ⟨hz,hr,hC,hH,hw,hd,ha⟩:=hb
    dsimp only [yValue,yBound,ySlope,yBase,K,L,B]
    run_tac enclose
  exact h.1.trans (yAbstract x _ hw hd)

end LongTails.Proofs.SeparableLogisticFiniteFace.FiveBounds

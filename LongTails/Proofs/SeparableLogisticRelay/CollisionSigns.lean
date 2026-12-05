import LongTails.Proofs.SeparableLogisticRelay.CollisionCalendar
namespace LogisticUniformCollision
structure Region (q:State) : Prop where
  xl : -(13/100:ℝ)≤q.lam
  xu : q.lam≤ -15/1000
  el : -(21/1000:ℝ)≤q.E
  eu : q.E≤1/1000
  hl : 0≤q.h
  hu : q.h≤1/1000
structure Coeff (f:Frame) : Prop where
  aa : f.a∈Set.Icc (99/100:ℝ) 1
  bb : f.b∈Set.Icc (74/100:ℝ) (76/100)
  kk : f.K∈Set.Icc (0:ℝ) 9
def signs (f:Frame) (k:Kind) (p:State) : Prop :=
  match k with
  | .second=> p.first≤ -1/1000 ∧ 1/1000≤p.third f
  | .third=> 1/1000≤p.first ∧ p.second f≤ -1/1000
  | .full=> 1/1000≤p.first ∧ p.second f≤ -1/1000 ∧ p.third f≤ -1/1000
  | .first=> p.first≤ -1/1000 ∧ 1/1000≤p.second f ∧ 1/1000≤p.third f
lemma initialSigns {f:Frame} {q:State} (C:Coeff f) (U:Region q) : signs f .second q := by
  have kn : f.K*q.E≤9/1000 := (mul_le_mul_of_nonneg_left U.eu C.kk.1).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right C.kk.2 (by norm_num : (0:ℝ)≤1/1000)])
  have bn : f.b*q.lam≤ -(74/100)*(15/1000) :=
    (mul_le_mul_of_nonneg_left U.xu (by linarith only [C.bb.1])).trans
      (by nlinarith only [mul_le_mul_of_nonpos_right C.bb.1 (by norm_num : -(15/1000:ℝ)≤0)])
  change q.lam+q.E≤_ ∧ _≤q.h-f.b*q.lam-f.K*q.E
  constructor <;> linarith only [U.xu,U.eu,kn,bn,U.hl]
lemma awaySigns {f:Frame} {q p:State} (C:Coeff f) (U:Region q) (j:Fin 11) (nz:j≠0)
    (px : |p.lam-q.lam-shift j|≤11/1000) (pe:|p.E-q.E|≤2/1000) (ph:|p.h-q.h|≤2/1000) :
    signs f (kind j) p := by
  obtain ⟨p1,p2⟩:=abs_le.mp px;obtain ⟨e1,e2⟩:=abs_le.mp pe;obtain ⟨h1,h2⟩:=abs_le.mp ph
  have eu : p.E≤3/1000 := by linarith only [e2,U.eu]
  have el : -(23/1000:ℝ)≤p.E := by linarith only [e1,U.el]
  have ku : f.K*p.E≤27/1000 := (mul_le_mul_of_nonneg_left eu C.kk.1).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right C.kk.2 (by norm_num : (0:ℝ)≤3/1000)])
  have kl : -(207/1000:ℝ)≤f.K*p.E := (show -(207/1000:ℝ)≤f.K*(-(23/1000)) by
    nlinarith only [mul_le_mul_of_nonpos_right C.kk.2 (by norm_num : -(23/1000:ℝ)≤0)]).trans
    (mul_le_mul_of_nonneg_left el C.kk.1)
  have pos (t:ℝ) (T:0≤t) (l:t≤p.lam) :
      (99/100)*t≤f.a*p.lam ∧ (74/100)*t≤f.b*p.lam :=
    ⟨mul_le_mul C.aa.1 l T (by linarith only [C.aa.1]),mul_le_mul C.bb.1 l T (by linarith only [C.bb.1])⟩
  have neg (t:ℝ) (T:t≤0) (l:p.lam≤t) :
      f.a*p.lam≤(99/100)*t ∧ f.b*p.lam≤(74/100)*t :=
    ⟨(mul_le_mul_of_nonneg_left l (by linarith only [C.aa.1])).trans (mul_le_mul_of_nonpos_right C.aa.1 T),
    (mul_le_mul_of_nonneg_left l (by linarith only [C.bb.1])).trans (mul_le_mul_of_nonpos_right C.bb.1 T)⟩
  have sh : (kind j=Kind.first ∧ shift j≤ -1/4) ∨ (kind j=Kind.full ∧ 1/2≤shift j) ∨
      (kind j=Kind.third ∧ 1/4≤shift j) := by fin_cases j <;> norm_num [kind,shift] at *
  rcases sh with ⟨k,x⟩|⟨k,x⟩|⟨k,x⟩ <;> rw [k] <;> dsimp [signs,State.first,State.second,State.third]
  · have a:=neg (-1/5) (by norm_num) (by linarith only [x,U.xu,p2])
    obtain ⟨al,bl⟩:=a
    refine ⟨?_,?_,?_⟩ <;> linarith only [al,bl,ku,U.hl,h1,el,eu,U.xu,p2,x]
  · obtain ⟨al,bl⟩:=pos (35/100) (by norm_num) (by linarith only [x,U.xl,p1])
    refine ⟨?_,?_,?_⟩ <;> linarith only [al,bl,kl,U.hu,h2,el,eu,U.xl,p1,x]
  · obtain ⟨al,bl⟩:=pos (1/10) (by norm_num) (by linarith only [x,U.xl,p1])
    constructor <;> linarith only [al,el,eu,U.xl,p1,x]
end LogisticUniformCollision

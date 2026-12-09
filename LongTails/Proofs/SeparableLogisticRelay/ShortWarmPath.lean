import LongTails.Proofs.SeparableLogisticRelay.ShortWarmNominal

namespace LogisticUniformCollision.ShortSeed

open Real Set

structure SlowPoint where
  E : ℝ
  Y : ℝ

noncomputable def slow (f:Frame) (w:SlowPoint) : ℕ→SlowPoint
  | 0=>w
  | j+1=>
    let v:=slow f w j
    let hi:=select v.Y
    ⟨v.E+f.δ*force hi f v.Y,v.Y+drag hi f v.Y⟩

lemma path {g:Frame} (G:LowGeometry g) (small:g.δ≤1/1000000) (start:SlowPoint)
    (initial:start.Y∈Icc (0:ℝ) (3/16)) (height:0≤start.Y+(g.K+g.b/g.a)*start.E) :
    ∀j:ℕ,let w:=slow g start j
      w.Y∈Icc (0:ℝ) (3/16+27*g.δ) ∧ (j:ℝ)*g.s/5≤w.Y+(g.K+g.b/g.a)*w.E ∧ -(21/1000:ℝ)≤w.E :=by
  let K:=g.K+g.b/g.a
  have dp:0≤g.δ:=by linarith only [G.scale.1,G.scale.2]
  have kp:9≤K:=by dsimp only [K];linarith only [G.tilt.1]
  have box {j:ℕ} {w:SlowPoint} (y:w.Y≤3/16+27*g.δ) (e:(j:ℝ)*g.s/5≤w.Y+K*w.E): -(21/1000:ℝ)≤w.E :=by
    by_contra! no
    have neg:w.E<0:=by linarith only [no]
    nlinarith only [e,y,small,no,mul_nonneg (Nat.cast_nonneg j (α:=ℝ)) G.scale.1,mul_le_mul_of_nonpos_right kp neg.le]
  intro j
  induction j with
  | zero =>
    change start.Y∈Icc _ _ ∧ (0:ℕ)*g.s/5≤start.Y+K*start.E ∧ _
    have y:start.Y≤3/16+27*g.δ:=by linarith only [initial.2,dp]
    have e:((0:ℕ):ℝ)*g.s/5≤start.Y+K*start.E:=by simpa using height
    exact ⟨⟨initial.1,y⟩,e,box y e⟩
  | succ j ih =>
    let w:=slow g start j
    let t:=select w.Y
    change w.Y∈_ ∧ (j:ℝ)*g.s/5≤w.Y+K*w.E ∧ _ at ih
    have ub:w.Y≤188/1000:=by linarith only [ih.1.2,small]
    obtain ⟨q,_,up,dn⟩:=nominal_rates G ub
    change dose t g w.Y∈_ at q
    have next:(slow g start (j+1)).Y∈Icc (0:ℝ) (3/16+27*g.δ):=by
      change w.Y+drag t g w.Y∈_
      by_cases hi:3/16≤w.Y
      · have z:t=true:=by dsimp only [t,select];simp [hi]
        have h:=(up z).2
        constructor <;> linarith only [h.1,h.2,hi,dp,small,ih.1.2]
      · have z:t=false:=by dsimp only [t,select];simp [hi]
        have h:=(dn z).2
        constructor <;> linarith only [h.1,h.2,hi,dp,ih.1.1]
    have liftStep : (slow g start (j+1)).Y+K*(slow g start (j+1)).E=w.Y+K*w.E+g.s*dose t g w.Y:=by
      change w.Y+drag t g w.Y+K*(w.E+g.δ*force t g w.Y)=_
      dsimp only [drag,K];ring
    have e:((j+1:ℕ):ℝ)*g.s/5≤(slow g start (j+1)).Y+K*(slow g start (j+1)).E:=by
      rw [liftStep,Nat.cast_succ];nlinarith only [ih.2.1,mul_le_mul_of_nonneg_left q.1 G.scale.1]
    exact ⟨next,e,box next.2 e⟩

lemma crossing {B c:ℝ} {g:Frame} (G:LowGeometry g) (small:g.δ≤1/1000000)
    (start:SlowPoint) (initial:start.Y∈Icc (0:ℝ) (3/16)) (height:0≤start.Y+(g.K+g.b/g.a)*start.E)
    (b:0<B) (lg:1≤log B) (cold:B*start.E< -(7/10)*log B) (c0:0<c) (s:1/c≤g.s) :
    ∃j:ℕ,0<j ∧ j≤⌈5*c⌉₊ ∧ (∀i<j,B*(slow g start i).E< -(7/10)*log B) ∧
      B*(slow g start j).E∈Icc (-(7/10)*log B) (-(7/10)*log B+B*g.δ) ∧
      (slow g start j).Y∈Icc (187/1000:ℝ) (188/1000) :=by
  classical
  let K:=g.K+g.b/g.a
  let w:=slow g start
  have dp:0≤g.δ:=by linarith only [G.scale.1,G.scale.2]
  have kp:0≤K:=by dsimp only [K];linarith only [G.tilt.1]
  let n:ℕ:=⌈5*c⌉₊
  have nb:(5*c:ℝ)≤n:=Nat.le_ceil _
  have cost:5≤(n:ℝ)*g.s:=by
    calc 5=(5*c)*(1/c):=by field_simp
         _≤(n:ℝ)*g.s:=mul_le_mul nb s (one_div_nonneg.mpr c0.le) (Nat.cast_nonneg _)
  have geom (j:ℕ):=(path G small start initial height j)
  have final:0<(w n).E:=by
    by_contra! no
    have e:=(geom n).2.1;have y:=(geom n).1.2
    change (n:ℝ)*g.s/5≤(w n).Y+K*(w n).E at e
    change (w n).Y≤3/16+27*g.δ at y
    linarith only [e,cost,y,mul_nonpos_of_nonneg_of_nonpos kp no,small]
  let P:=fun j:ℕ=> -(7/10)*log B≤B*(w j).E
  have hit:P n:=by dsimp only [P];linarith only [mul_pos b final,lg]
  have ex:∃j,P j:=⟨n,hit⟩
  let j:=Nat.find ex
  have atj:P j:=Nat.find_spec ex
  have before (i:ℕ) (lt:i<j):B*(w i).E< -(7/10)*log B:=lt_of_not_ge (Nat.find_min ex lt)
  have prior:0<j:=by
    by_contra! no
    have z:j=0:=by omega
    rw [z] at atj
    exact (not_le.mpr cold) atj
  refine ⟨j,prior,Nat.find_min' ex hit,before,?_,?_⟩
  all_goals
    let i:=j-1
    have ij:j=i+1:=by dsimp only [i];omega
    have prev:=before i (by omega)
    have t: (w i).Y≤188/1000:=by have z:=(geom i).1.2;change (w i).Y≤_ at z;linarith only [z,small]
    obtain ⟨_,ff,hi,lo⟩:=nominal_rates G t
    let choice:=select (w i).Y
    have step:(w j).E=(w i).E+g.δ*force choice g (w i).Y:=by rw [ij];rfl
    change -(7/10)*log B≤B*(w j).E at atj
  · refine ⟨atj,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ff.2 dp) b.le,
      congrArg (fun v:ℝ=>B*v) step,prev]
  · have bright:choice=true:=by
      by_contra! no
      have neg:choice=false:=by cases h:choice <;> simp_all
      have e:=(lo neg).1.2
      have d: g.δ*force choice g (w i).Y≤0:=mul_nonpos_of_nonneg_of_nonpos dp (by linarith only [e])
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos b.le d,congrArg (fun v:ℝ=>B*v) step,prev,atj]
    have pre:3/16≤(w i).Y:=of_decide_eq_true bright
    have D:=(hi bright).2
    have sy:(w j).Y=(w i).Y+drag choice g (w i).Y:=by rw [ij];rfl
    have upper:=(geom j).1.2
    change (w j).Y∈_
    constructor <;> linarith only [sy,pre,D.1,small,upper]

end LogisticUniformCollision.ShortSeed

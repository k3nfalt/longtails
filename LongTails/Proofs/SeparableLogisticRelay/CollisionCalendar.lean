import LongTails.Proofs.SeparableLogisticRelay.CollisionMap
import Mathlib.Tactic
namespace LogisticUniformCollision
inductive Kind | second | first | full | third deriving DecidableEq
def kind : Fin 11→Kind := ![.second,.full,.first,.third,.first,.first,.full,.first,.first,.full,.first]
def prescribed (k:Kind) (x d:ℝ) : Fin 3→ℝ :=
  match k with
  | .second=>![1,x,0]
  | .full=>![0,1,1]
  | .first=>![1,0,0]
  | .third=>![0,1,1-d]
def counts : Fin 12→(Fin 3→ℝ) :=
  ![![0,0,0],![1,0,0],![1,1,1],![2,1,1],![2,2,2],![3,2,2],![4,2,2],
  ![4,3,3],![5,3,3],![6,3,3],![6,4,4],![7,4,4]]
def count (j:Fin 12) (x d:ℝ) : Fin 3→ℝ :=
  ![counts j 0,counts j 1+(if j.val>0 then x else 0),
    counts j 2-(if 3<j.val then d else 0)]
lemma consecutive (j:Fin 11) (x d:ℝ) (i:Fin 3) :
    count j.succ x d i=count j.castSucc x d i+prescribed (kind j) x d i := by
  fin_cases j <;> fin_cases i <;> norm_num [count,counts,kind,prescribed] <;> ring
def loc (w:State) (f:Frame) (j:Fin 12) (x d:ℝ) : State := w.add f (count j x d 0) (count j x d 1) (count j x d 2)
noncomputable def shift : Fin 11→ℝ := ![0,1,-(3/4),1/4,-(3/2),-(1/2),1/2,-(5/4),-(1/4),3/4,-1]
set_option maxHeartbeats 1600000 in
lemma phases (f:Frame) (w:State) (j:Fin 11) (x d:ℝ) (q : |f.θ-3/4|≤1/1000)
    (δ : f.δ∈Set.Icc (0:ℝ) (1/100000)) (k : f.k=4) (s : f.s∈Set.Icc (0:ℝ) (1/100000))
    (xp : x∈Set.Icc (0:ℝ) (1/1000)) (dp : d∈Set.Icc (0:ℝ) (1/1000)) :
    let v:=loc w f j.castSucc x d
    |v.lam-w.lam-shift j|≤1/100 ∧ |v.E-w.E|≤1/1000 ∧ |v.h-w.h|≤1/1000 := by
  obtain ⟨t1,t2⟩:=abs_le.mp q
  have θd : f.θ*d∈Set.Icc (0:ℝ) (1/1000) :=
    ⟨mul_nonneg (by linarith) dp.1,(mul_le_mul (by linarith : f.θ≤1) dp.2 dp.1 zero_le_one).trans (by norm_num)⟩
  obtain ⟨e1,e2⟩:=θd
  obtain ⟨p1,p2⟩:=xp;obtain ⟨d1,d2⟩:=dp;obtain ⟨r1,r2⟩:=δ;obtain ⟨s1,s2⟩:=s
  have δx:=mul_le_mul r2 p2 p1 (by norm_num : (0:ℝ)≤1/100000)
  have δd:=mul_le_mul r2 d2 d1 (by norm_num : (0:ℝ)≤1/100000)
  have sd:=mul_le_mul s2 d2 d1 (by norm_num : (0:ℝ)≤1/100000)
  have ax:=mul_nonneg r1 p1;have ad:=mul_nonneg r1 d1;have asd:=mul_nonneg s1 d1
  dsimp only [loc,State.add]
  simp only [abs_le]
  fin_cases j <;> norm_num [count,counts,shift,k]
  all_goals repeat' apply And.intro
  all_goals nlinarith only [t1,t2,e1,e2,p1,p2,d1,d2,r1,r2,s1,s2,δx,δd,sd,ax,ad,asd]
end LogisticUniformCollision

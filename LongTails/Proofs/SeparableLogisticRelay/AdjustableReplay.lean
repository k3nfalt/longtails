import LongTails.Proofs.SeparableLogisticRelay.AdjustableShadow
import LongTails.Proofs.SeparableLogisticRelay.RelayIntegerTrajectory
namespace LogisticUniformCollision.Adjustable
open Replay Real LongTails.Proofs.SeparableLogisticMixedWalk LongTails.Proofs.SeparableLogisticMixedRows
def same (f:Frame) (E:ℝ) (p q:State):Prop:=∀i,|margin p f i-margin q f i|≤E
lemma one {p q:State} {f:Frame} {B d E:ℝ} (bp:0≤B) (ep:0≤E)
    (bound:∀i j,|gram (Param.lift f) i j|≤1) (read:same f E p q) (z:Fin 3→ℝ)
    (sign:∀k, z k=Real.sigmoid (-(B*margin q f k)) ∨ (z k=0 ∧ d≤margin q f k) ∨ (z k=1 ∧ margin q f k≤ -d)):
    same f ((1+3*B)*E+3*exp (-(B*d))) (realStep B f p) (q.add f (z 0) (z 1) (z 2)):=by
  intro i
  rw [Physical.rec,IntegerSeed.replay]
  change |(_ + ∑k,Real.sigmoid (-(B*margin p f k))*gram (Param.lift f) k i)-
    (_ + ∑k,amounts (z 0) (z 1) (z 2) k*gram (Param.lift f) k i)|≤_
  have weight:amounts (z 0) (z 1) (z 2)=z:=by funext k;fin_cases k <;> rfl
  rw [weight];exact tap bp ep _ bound read sign i
lemma many {p q:State} {f:Frame} {B d E:ℝ} (bp:0≤B) (dp:0≤d) (fit:E≤d) (T:ℕ)
    (G:∀i j,|gram (Param.lift f) i j|≤1) (read:same f E p q)
    (v:ℕ→Fin 3→ℝ) (Q:ℕ→State) (init:Q 0=q)
    (advance:∀j<T,Q (j+1)=(Q j).add f (v j 0) (v j 1) (v j 2))
    (sign:∀j<T,∀i,(v j i=0 ∧ 3*d≤margin (Q j) f i) ∨ (v j i=1 ∧ margin (Q j) f i≤ -(3*d)))
    (res:3*(T:ℝ)*exp (-(B*d))≤d):
    ∀j≤T, same f (E+3*(j:ℝ)*exp (-(B*d))) (orbit B f p j) (Q j):=by
  let X:=fun t=>margin (orbit B f p t) f
  let Y:=fun t=>margin (Q t) f
  have start:∀i,|X 0 i-Y 0 i|≤E:=by dsimp only [X,Y];rw [init];exact read
  apply shifted_shadow bp dp fit _ (gram (Param.lift f)) G Y X v start _ _ sign res
  · intro j jr i;dsimp only [Y];rw [advance j jr,IntegerSeed.replay];congr 1
  · intro j _ i
    rw [show X (j+1) i=exactStep (Param.lift f) B (X j) i by dsimp only [X,orbit];rw [Function.iterate_succ_apply',Physical.rec]]
    rfl
lemma readout {f:Frame} {p q:State} {E:ℝ} (read:same f E p q) (_ep:0≤E)
    (a:0≤f.a) (b:|f.b|≤1) (K:|f.K|≤4):
    |p.lam-q.lam|≤2*E ∧ |p.E-q.E|≤3*E ∧ |p.h-q.h|≤15*E:=by
  have s0:|p.first-q.first|≤E:=read 0
  have s1:|p.second f-q.second f|≤E:=read 1
  have s2:|p.third f-q.third f|≤E:=read 2
  have sum:|(1+f.a)*(p.lam-q.lam)|≤2*E:=by
    rw [show (1+f.a)*(p.lam-q.lam)=(p.first-q.first)-(p.second f-q.second f) by dsimp only [State.first,State.second];ring]
    exact (abs_sub ..).trans (by linarith only [s0,s1])
  rw [abs_mul,abs_of_nonneg (by linarith only [a] : 0≤1+f.a)] at sum
  have rho:|p.lam-q.lam|≤2*E:=by nlinarith only [sum,mul_nonneg a (abs_nonneg (p.lam-q.lam))]
  have eng:|p.E-q.E|≤3*E:=by
    rw [show p.E-q.E=(p.first-q.first)-(p.lam-q.lam) by dsimp only [State.first];ring]
    exact (abs_sub ..).trans (by linarith only [s0,rho])
  refine ⟨rho,eng,?_⟩
  have small:|f.b*(p.lam-q.lam)|≤2*E:=by rw [abs_mul];simpa only [one_mul] using mul_le_mul b rho (abs_nonneg _) zero_le_one
  have mid:|f.K*(p.E-q.E)|≤4*(3*E):=by rw [abs_mul];exact mul_le_mul K eng (abs_nonneg _) (by norm_num)
  rw [show p.h-q.h=(p.third f-q.third f)+f.b*(p.lam-q.lam)+f.K*(p.E-q.E) by dsimp only [State.third];ring]
  exact (abs_add_le ..).trans (by linarith only [abs_add_le (p.third f-q.third f) (f.b*(p.lam-q.lam)),s2,small,mid])
end LogisticUniformCollision.Adjustable

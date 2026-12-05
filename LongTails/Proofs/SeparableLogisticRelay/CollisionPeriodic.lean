import LongTails.Proofs.SeparableLogisticRelay.CollisionTravel
namespace LogisticUniformCollision
namespace Replay
lemma kindBinary {f:Frame} {q:State} {j:Fin 11} {m:ℝ} (tiny:2*m≤1/1000) (U:signs f (kind j) q)
    (second:kind j=Kind.second→2*m≤q.second f) (third:kind j=Kind.third→q.third f≤ -(2*m))
    (i:Fin 3) : (prescribed (kind j) 0 0 i=0 ∧ 2*m≤margin q f i) ∨
      (prescribed (kind j) 0 0 i=1 ∧ margin q f i≤ -(2*m)) := by
  cases h:kind j <;> rw [h] at U second third <;> dsimp only [signs] at U
  all_goals try simp only [true_implies] at second third
  all_goals rcases U with ⟨u,v⟩
  all_goals try obtain ⟨v,w⟩:=v
  all_goals fin_cases i <;> norm_num [prescribed,margin] <;> linarith
lemma nominalSigns {q:State} {f:Frame} {B m:ℝ} (U:Region q) (C:Coeff f)
    (b:0<B) (tiny:2*m≤1/1000) (th:|f.θ-3/4|≤1/1000) (δ:f.δ∈Set.Icc (0:ℝ) (1/100000))
    (k:f.k=4) (s:f.s∈Set.Icc (0:ℝ) (1/100000)) (second:q.X f B/B≤ -(2*m))
    (third:q.Z f B/B≤ -(2*m)) (j:Fin 11) (i:Fin 3) :
    (prescribed (kind j) 0 0 i=0 ∧ 2*m≤margin (loc q f j.castSucc 0 0) f i) ∨
      (prescribed (kind j) 0 0 i=1 ∧ margin (loc q f j.castSucc 0 0) f i≤ -(2*m)) := by
  have w0 : loc q f 0 0 0=q := by change q.add f 0 (0+0) (0-0)=q;cases q;simp [State.add]
  have w3 : loc q f 3 0 0=q.add f 2 1 1 := by change q.add f 2 (1+0) (1-0)=q.add f 2 1 1;simp
  have z0 :(0:ℝ)∈Set.Icc (0:ℝ) (1/1000):=⟨le_rfl,by norm_num⟩
  apply kindBinary tiny
  · by_cases hz:j=0
    · subst j;change signs f .second (loc q f 0 0 0);rw [w0];exact initialSigns C U
    · exact localSigns U C j hz (self _) (by norm_num) th δ k s z0 z0
  · intro h;have eq:=secondIndex j h;subst j
    change 2*m≤(loc q f 0 0 0).second f;rw [w0]
    have n : q.X f B/B= -(q.second f) := by dsimp [State.X];field_simp
    linarith only [n,second]
  · intro h;have eq:=thirdIndex j h;subst j
    change (loc q f 3 0 0).third f≤_;rw [w3]
    have n : q.Z f B/B=(q.add f 2 1 1).third f := by dsimp [State.Z];field_simp
    linarith only [n,third]
end Replay
end LogisticUniformCollision

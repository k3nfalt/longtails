import LongTails.Proofs.SeparableLogisticRelay.CollisionReturn
namespace LogisticUniformCollision
namespace Replay
def margin (w:State) (f:Frame) : Fin 3→ℝ := ![w.first,w.second f,w.third f]
lemma allMove {p q:State} {f:Frame} {a:ℝ} (D:Close a p q) (C:Coeff f) (a0:0≤a) (i:Fin 3) :
    |margin p f i-margin q f i|≤11*a := by
  obtain ⟨mom1,mom2,_⟩:=motion D C a0
  fin_cases i
  · change |(p.lam+p.E)-(q.lam+q.E)|≤_
    rw [show p.lam+p.E-(q.lam+q.E)=p.lam-q.lam+(p.E-q.E) by ring]
    linarith only [abs_add_le (p.lam-q.lam) (p.E-q.E),D.x,D.e,a0]
  · change |p.second f-q.second f|≤_;linarith only [mom1,a0]
  · exact mom2
lemma binary {B t m y:ℝ} (b:0≤B) (realSig:(y=0 ∧ m≤t) ∨ (y=1 ∧ t≤ -m)) :
    |Real.sigmoid (-(B*t))-y|≤Real.exp (-(B*m)) := by
  have cold' {x:ℝ} (hx:m≤x) : Real.sigmoid (-(B*x))≤Real.exp (-(B*m)) := by
    rw [Real.sigmoid_def]
    have pos:=Real.exp_pos (B*x)
    have cmp:=one_div_le_one_div_of_le pos (show Real.exp (B*x)≤1+Real.exp (B*x) by linarith)
    have h:=Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx b))
    rw [Real.exp_neg] at h
    simpa only [neg_neg,one_div] using cmp.trans (by simpa only [one_div] using h)
  rcases realSig with ⟨rfl,h⟩|⟨rfl,h⟩
  · simpa [abs_of_nonneg (Real.sigmoid_pos _).le] using cold' h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.sigmoid_lt_one _).le),Real.sigmoid_neg]
    have a:=cold' (x:=-t) (by linarith only [h])
    rw [mul_neg,neg_neg] at a;linarith only [a]
lemma shadow {f:Frame} {B m:ℝ} (C:Coeff f) (b:0≤B) (_m0:0≤m) (p:ℕ→State) (fired:ℕ→Fin 3→ℝ)
    (aa:|f.θ|≤1) (δ:|f.δ|≤1/2) (k:f.k=4) (s:|f.s|≤1) (N:ℕ)
    (small:33*(N:ℝ)*Real.exp (-(B*m))≤m)
    (signed : ∀ j<N,∀ i,(fired j i=0 ∧ 2*m≤margin (p j) f i) ∨
      (fired j i=1 ∧ margin (p j) f i≤ -(2*m)))
    (step:∀ j<N,p (j+1)=(p j).add f (fired j 0) (fired j 1) (fired j 2)) :
    ∀ j≤N,Close (3*(j:ℝ)*Real.exp (-(B*m))) (orbit B f (p 0) j) (p j) := by
  let e:=Real.exp (-(B*m))
  have ep:0<e:=Real.exp_pos _
  intro j
  induction j with
  | zero => intro _;simpa [orbit] using self (p 0)
  | succ j ih =>
    intro jt
    have jn:j<N:=by omega
    have D:=ih jn.le
    let v:=orbit B f (p 0) j
    have cast :(j:ℝ)≤N:=by exact_mod_cast jn.le
    have bound:11*(3*(j:ℝ)*e)≤m:=by nlinarith only [small,mul_le_mul_of_nonneg_right cast ep.le]
    have dif (i:Fin 3) : |weights B f v i-fired j i|≤e := by
      have h:=abs_le.mp ((allMove D C (by positivity) i).trans bound)
      have eq : weights B f v i=Real.sigmoid (-(B*margin v f i)) := by fin_cases i <;> rfl
      rw [eq];apply binary b
      rcases signed j jn i with a|a
      · exact Or.inl ⟨a.1,by dsimp only [v] at *;linarith only [h.1,a.2]⟩
      · exact Or.inr ⟨a.1,by dsimp only [v] at *;linarith only [h.2,a.2]⟩
    have rise:=addClose D ep.le aa δ k s _ _ dif
    rw [step j jn]
    unfold orbit at *
    rw [Function.iterate_succ_apply']
    convert rise using 1
    · dsimp only [e];push_cast;ring
    · rfl
end Replay
end LogisticUniformCollision

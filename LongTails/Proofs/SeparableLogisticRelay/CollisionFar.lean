import LongTails.Proofs.SeparableLogisticRelay.CollisionPeriodic
namespace LogisticUniformCollision
namespace Replay
def idx (j n:ℕ) : Fin (n+1) := ⟨min j n,by omega⟩
lemma hardPeriod {q p:State} {f:Frame} {B m e:ℝ} (U:Region p) (C:Coeff f)
    (b:0<B) (mp:0≤m) (tiny:2*m≤1/1000) (th:|f.θ-3/4|≤1/1000) (δ:f.δ∈Set.Icc (0:ℝ) (1/100000))
    (k:f.k=4) (s:f.s∈Set.Icc (0:ℝ) (1/100000)) (second:p.X f B/B≤ -(2*m)) (third:p.Z f B/B≤ -(2*m))
    (cl:Close e q p) (ep:0≤e) (small:11*(e+33*Real.exp (-(B*m)))≤m) :
    ∀ (j : ℕ), j≤11 → Close (e+3*(j:ℝ)*Real.exp (-(B*m))) (orbit B f q j) (loc p f (idx j 11) 0 0) := by
  let pos (j:ℕ):=loc p f (idx j 11) 0 0
  let fire (j:ℕ):=prescribed (kind (idx j 10)) 0 0
  have w0:pos 0=p := by change p.add f 0 (0+0) (0-0)=p;cases p;simp [State.add]
  have nz:=abs_le.mp th
  have θb:|f.θ|≤1 := by rw [abs_le];constructor <;> linarith only [nz.1,nz.2]
  have ξ:|f.δ|≤1/2:=by rw [abs_of_nonneg δ.1];linarith only [δ.2]
  have κ:|f.s|≤1:=by rw [abs_of_nonneg s.1];linarith only [s.2]
  have first:Close e q (pos 0):=w0 ▸ cl
  apply travel q C b.le mp pos fire θb ξ k κ 11 first ep (by norm_num at small ⊢;exact small)
  · intro j hj i
    have co : (idx j 10).castSucc=idx j 11 := by ext;dsimp [idx];omega
    unfold pos fire
    rw [←co]
    exact nominalSigns U C b tiny th δ k s second third _ i
  · intro j hj
    have c : (idx j 10).castSucc=idx j 11:=by ext;dsimp [idx];omega
    have d : (idx j 10).succ=idx (j+1) 11:=by ext;dsimp [idx];omega
    unfold pos fire
    rw [←c,←d,loc_succ]
lemma period_end (p:State) (f:Frame) : loc p f (idx 11 11) 0 0=p.add f 7 4 4 := by
  change p.add f 7 (4+0) (4-0)=p.add f 7 4 4;simp
lemma nominal_succ (f:Frame) (j:ℕ) : State.nominal f (j+1)=(State.nominal f j).add f 7 4 4 := by
  unfold State.nominal State.add;push_cast;congr 1 <;> ring
end Replay
end LogisticUniformCollision

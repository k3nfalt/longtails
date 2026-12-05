import LongTails.Proofs.SeparableLogisticRelay.CollisionWarm
namespace LogisticUniformCollision.ShortSeed
open Replay
lemma period {q p:State} {f:Frame} {B m e:ℝ} (C:Coeff f)
    (b:0<B) (mp:0≤m) (th:|f.θ-3/4|≤1/1000) (δ:f.δ∈Set.Icc (0:ℝ) (1/100000))
    (k:f.k=4) (s:f.s∈Set.Icc (0:ℝ) (1/100000)) (reserve:∀j:Fin 11,∀i:Fin 3,
      (prescribed (kind j) 0 0 i=0 ∧ 2*m≤margin (loc p f j.castSucc 0 0) f i) ∨
      (prescribed (kind j) 0 0 i=1 ∧ margin (loc p f j.castSucc 0 0) f i≤ -(2*m)))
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
    exact reserve _ i
  · intro j hj
    have c : (idx j 10).castSucc=idx j 11:=by ext;dsimp [idx];omega
    have d : (idx j 10).succ=idx (j+1) 11:=by ext;dsimp [idx];omega
    unfold pos fire
    rw [←c,←d,loc_succ]

lemma track {f:Frame} {B m:ℝ} (C:Coeff f) (b:0<B) (mp:0≤m) (tiny:2*m≤1/1000)
    (th:|f.θ-3/4|≤1/1000) (δ:f.δ∈Set.Icc (0:ℝ) (1/100000)) (k:f.k=4) (s:f.s∈Set.Icc (0:ℝ) (1/100000))
    (N:ℕ) (budget:11*(3*(time N:ℝ)*Real.exp (-(B*m)))≤m)
    (geo:∀t<N,∀j:Fin 11,∀i:Fin 3,
      (prescribed (kind j) 0 0 i=0 ∧ 2*m≤margin (loc (State.nominal f t) f j.castSucc 0 0) f i) ∨
      (prescribed (kind j) 0 0 i=1 ∧ margin (loc (State.nominal f t) f j.castSucc 0 0) f i≤ -(2*m))) :
    ∀ j≤N,Close (3*(time j:ℝ)*Real.exp (-(B*m))) (run B f j) (State.nominal f j) := by
  let e:=Real.exp (-(B*m))
  have ep : 0≤e := (Real.exp_pos _).le
  have tq:=abs_le.mp th
  have θb:|f.θ|≤1 := by rw [abs_le];constructor <;> linarith only [tq.1,tq.2]
  have ξ:|f.δ|≤1/2:=by rw [abs_of_nonneg δ.1];linarith only [δ.2]
  have κ:|f.s|≤1:=by rw [abs_of_nonneg s.1];linarith only [s.2]
  have monot {j l:ℕ} (jl:j≤l) : (time j:ℝ)≤time l := by exact_mod_cast (by unfold time;omega : time j≤time l)
  intro j
  induction j with
  | zero =>
    intro _
    have qt : (3:ℝ)≤time N :=by exact_mod_cast (by unfold time;omega : 3≤time N)
    have start := shadow C b.le mp (seed f) light θb ξ k κ 3
      (by have z:=mul_le_mul_of_nonneg_right qt ep
          dsimp only [e] at z
          norm_num only [Nat.cast_ofNat]
          nlinarith only [budget,z])
      (by intro j jt i;obtain ⟨a,z⟩|⟨a,z⟩:=seedMargins C k th δ s j jt i
          · exact Or.inl ⟨a,by linarith only [tiny,z]⟩
          · exact Or.inr ⟨a,by linarith only [tiny,z]⟩)
      (seedStep f) 3 le_rfl
    have at0 : State.nominal f 0=State.origin f := by
      dsimp [State.nominal,State.add,State.origin];simp
    rw [at0];exact start
  | succ j ih =>
    intro jn
    have js:j<N:=by omega
    have step:=period C b mp th δ k s (geo j js) (ih js.le) (by positivity)
      (by have h:=mul_le_mul_of_nonneg_right (monot jn) ep
          have eq : (time (j+1):ℝ)=(time j:ℝ)+11 :=by exact_mod_cast (by unfold time;omega : time (j+1)=time j+11)
          rw [eq] at h
          dsimp only [e] at h
          nlinarith only [h,budget]) 11 le_rfl
    rw [run_succ,nominal_succ,←period_end (State.nominal f j) f]
    convert step using 1
    have eq : (time (j+1):ℝ)=(time j:ℝ)+11 :=by exact_mod_cast (by unfold time;omega : time (j+1)=time j+11)
    rw [eq];ring

end LogisticUniformCollision.ShortSeed

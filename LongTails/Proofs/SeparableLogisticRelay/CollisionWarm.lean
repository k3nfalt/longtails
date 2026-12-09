import LongTails.Proofs.SeparableLogisticRelay.CollisionFar
import LongTails.Proofs.SeparableLogisticRelay.CollisionInitial
namespace LogisticUniformCollision
namespace Replay
def time (j:ℕ) := 3+11*j
noncomputable def run (B:ℝ) (f:Frame) (j:ℕ) := orbit B f (State.start f) (time j)
lemma orbit_add (B:ℝ) (f:Frame) (q:State) (s t:ℕ) : orbit B f q (s+t)=orbit B f (orbit B f q s) t := by
  dsimp [orbit];rw [Nat.add_comm s,Function.iterate_add_apply]
lemma run_succ (B:ℝ) (f:Frame) (j:ℕ) : run B f (j+1)=orbit B f (run B f j) 11 := by
  unfold run;rw [show time (j+1)=time j+11 by unfold time;omega,orbit_add]
lemma warm {f:Frame} {B m:ℝ} (C:Coeff f) (b:0<B) (mp:0≤m) (tiny:2*m≤1/1000)
    (th:|f.θ-3/4|≤1/1000) (δ:f.δ∈Set.Icc (0:ℝ) (1/100000)) (k:f.k=4) (s:f.s∈Set.Icc (0:ℝ) (1/100000))
    (N:ℕ) (budget:11*(3*(time N:ℝ)*Real.exp (-(B*m)))≤m)
    (geo:∀ j<N,Region (State.nominal f j) ∧ (State.nominal f j).X f B/B≤ -(2*m) ∧ (State.nominal f j).Z f B/B≤ -(2*m)) :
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
    have ⟨U,X,Z⟩:=geo j js
    have step:=hardPeriod U C b mp tiny th δ k s X Z (ih js.le) (by positivity)
      (by have h:=mul_le_mul_of_nonneg_right (monot jn) ep
          have eq : (time (j+1):ℝ)=(time j:ℝ)+11 :=by exact_mod_cast (by unfold time;omega : time (j+1)=time j+11)
          rw [eq] at h
          dsimp only [e] at h
          nlinarith only [h,budget]) 11 le_rfl
    rw [run_succ,nominal_succ,←period_end (State.nominal f j) f]
    convert step using 1
    have eq : (time (j+1):ℝ)=(time j:ℝ)+11 :=by exact_mod_cast (by unfold time;omega : time (j+1)=time j+11)
    rw [eq];ring
end Replay
end LogisticUniformCollision

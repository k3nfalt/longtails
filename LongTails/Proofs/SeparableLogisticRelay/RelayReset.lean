import LongTails.Proofs.SeparableLogisticRelay.CollisionReady
namespace LogisticUniformCollision
namespace Reset
open Replay
noncomputable def ε₀:ℝ:=1/10000
def First (B:ℝ) (f:Frame) (p:State):Prop := 1-ε₀≤weights B f p 0 ∧ weights B f p 1≤ε₀ ∧ weights B f p 2≤ε₀
def Full (B:ℝ) (f:Frame) (p:State):Prop := weights B f p 0≤ε₀ ∧ 1-ε₀≤weights B f p 1 ∧ 1-ε₀≤weights B f p 2
lemma probabilities (B:ℝ) (f:Frame) (p:State) (i:Fin 3):weights B f p i∈Set.Icc (0:ℝ) 1:=by
  fin_cases i <;> exact ⟨(Real.sigmoid_pos _).le,(Real.sigmoid_lt_one _).le⟩
lemma band {B:ℝ} {f:Frame} {p:State} (_C:Coeff f) (k:f.k=4) (_θ:f.θ∈Set.Icc (74/100:ℝ) (3/4))
    (δ:f.δ∈Set.Icc (0:ℝ) (1/100000)) (s:f.s∈Set.Icc (0:ℝ) f.δ)
    (E:p.E∈Set.Icc (-1/1000:ℝ) (1/1000)) (h:p.h∈Set.Icc (1/8:ℝ) (3/10)) {i:ℕ} (le:i≤4) :
    let q:=orbit B f p i
    q.E∈Set.Icc (-1/100:ℝ) (1/100) ∧ q.h∈Set.Icc (1/8:ℝ) (31/100) :=by
  have grow (j:ℕ):let q:=orbit B f p j
      p.E-4*j*f.δ≤q.E ∧ q.E≤p.E+j*f.δ :=by
    induction j with
    | zero=>simp [orbit]
    | succ j ih=>
      let q:=orbit B f p j
      let z:=weights B f q
      have y:=probabilities B f q 1;have w:=probabilities B f q 2
      have lo:-(4:ℝ)≤z 1-f.k*z 2:=by rw [k];linarith only [y.1,w.2]
      have hi:z 1-f.k*z 2≤1:=by rw [k];linarith only [y.2,w.1]
      have eq:(orbit B f p (j+1)).E=q.E+f.δ*(z 1-f.k*z 2):=by unfold orbit;rw [Function.iterate_succ_apply'];rfl
      change _≤(orbit B f p (j+1)).E ∧ _;rw [eq,Nat.cast_succ]
      change p.E-4*(j:ℝ)*f.δ≤q.E ∧ q.E≤p.E+(j:ℝ)*f.δ at ih
      constructor <;> nlinarith only [ih.1,ih.2,mul_le_mul_of_nonneg_left lo δ.1,mul_le_mul_of_nonneg_left hi δ.1]
  intro q
  have pt:=grow i;have hk:=height f B p i s.1
  have hi:(i:ℝ)≤4:=by exact_mod_cast le
  have ds:=mul_le_mul hi δ.2 δ.1 (by norm_num : (0:ℝ)≤4)
  have ss:=mul_le_mul hi (s.2.trans δ.2) s.1 (by norm_num : (0:ℝ)≤4)
  exact ⟨⟨by nlinarith only [pt.1,E.1,ds],by linarith only [pt.2,E.2,ds]⟩,⟨h.1.trans hk.1,by linarith only [h.2,hk.2,ss]⟩⟩
lemma first {B:ℝ} {f:Frame} {p:State} (C:Coeff f) (b:0≤B) (noise:Real.exp (-B/1000)≤ε₀)
    (E:p.E∈Set.Icc (-1/100:ℝ) (1/100)) (h:p.h∈Set.Icc (1/8:ℝ) (31/100)) (lam:p.lam≤ -(15/100:ℝ)) :
    First B f p:=by
  have aa:=mul_le_mul_of_nonneg_left lam (by linarith only [C.aa.1]:0≤f.a)
  have ab:=mul_le_mul_of_nonneg_left lam (by linarith only [C.bb.1]:0≤f.b)
  have ee:=mul_le_mul_of_nonneg_left E.2 C.kk.1
  have α:p.first≤ -1/1000:=by dsimp only [State.first];linarith only [lam,E.2]
  have β:1/1000≤p.second f:=by dsimp only [State.second];nlinarith only [aa,C.aa.1,E.1]
  have χ:1/1000≤p.third f:=by dsimp only [State.third];nlinarith only [ab,C.bb.1,ee,C.kk.2,h.1]
  exact ⟨(sub_le_sub_left noise 1).trans (hot b α),(cold b β).trans noise,(cold b χ).trans noise⟩
lemma full {B:ℝ} {f:Frame} {p:State} (C:Coeff f) (b:0≤B) (noise:Real.exp (-B/1000)≤ε₀)
    (E:p.E∈Set.Icc (-1/100:ℝ) (1/100)) (h:p.h∈Set.Icc (1/8:ℝ) (31/100)) (lam:(64/100:ℝ)≤p.lam) :
    Full B f p:=by
  have aa:=mul_le_mul_of_nonneg_left lam (by linarith only [C.aa.1]:0≤f.a)
  have ab:=mul_le_mul_of_nonneg_left lam (by linarith only [C.bb.1]:0≤f.b)
  have ee:=mul_le_mul_of_nonneg_left E.1 C.kk.1
  have α:1/1000≤p.first:=by dsimp only [State.first];linarith only [lam,E.1]
  have β:p.second f≤ -1/1000:=by dsimp only [State.second];nlinarith only [aa,C.aa.1,E.2]
  have χ:p.third f≤ -1/1000:=by dsimp only [State.third];nlinarith only [ab,C.bb.1,ee,C.kk.2,h.2]
  exact ⟨(cold b α).trans noise,(sub_le_sub_left noise 1).trans (hot b β),(sub_le_sub_left noise 1).trans (hot b χ)⟩
lemma raw_step (B:ℝ) (f:Frame) (p:State) (j:ℕ) :
    let u:=orbit B f p j;let v:=orbit B f p (j+1);let z:=weights B f u
    v.lam=u.lam+z 0-z 1-f.θ*z 2 ∧ v.E=u.E+f.δ*(z 1-f.k*z 2) ∧ v.h=u.h+f.s*z 2:=by
  dsimp only [orbit];rw [Function.iterate_succ_apply'];exact ⟨rfl,rfl,rfl⟩
lemma lam_one {B:ℝ} {f:Frame} {p:State} (θ:f.θ∈Set.Icc (74/100:ℝ) (3/4))
    (H:First B f p): |(realStep B f p).lam-p.lam-1|≤3*ε₀:=by
  have q:=probabilities B f p 0;have y:=probabilities B f p 1;have z:=probabilities B f p 2
  have cp:=mul_nonneg (by linarith only [θ.1]:0≤f.θ) z.1
  have cu:=mul_le_mul (show f.θ≤1 by linarith only [θ.2]) H.2.2 z.1 zero_le_one
  change |p.lam+weights B f p 0-weights B f p 1-f.θ*weights B f p 2-p.lam-1|≤_
  rw [abs_le];dsimp only [First,Full,ε₀] at *;constructor <;> nlinarith only [cp,cu,q.2,H.1,y.1,H.2.1]
lemma lam_full {B:ℝ} {f:Frame} {p:State} (θ:f.θ∈Set.Icc (74/100:ℝ) (3/4))
    (H:Full B f p): |(realStep B f p).lam-p.lam+1+f.θ|≤3*ε₀:=by
  have q:=probabilities B f p 0;have y:=probabilities B f p 1;have z:=probabilities B f p 2
  have u:=mul_le_mul_of_nonneg_left (sub_nonneg.mpr z.2) (by linarith only [θ.1]:0≤f.θ)
  have p0:=sub_nonneg.mpr z.2;have p1:=sub_le_sub_left H.2.2 1
  have cu:=mul_le_mul (show f.θ≤1 by linarith only [θ.2]) p1 p0 zero_le_one
  change |p.lam+weights B f p 0-weights B f p 1-f.θ*weights B f p 2-p.lam+1+f.θ|≤_
  rw [abs_le];dsimp only [First,Full,ε₀] at *;constructor <;> nlinarith only [mul_nonneg (by linarith only [θ.1]:0≤f.θ) p0,cu,q.1,H.1,y.2,H.2.1]
end Reset
end LogisticUniformCollision

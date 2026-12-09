import LongTails.Proofs.SeparableLogisticRelay.CollisionPeriodic
namespace LogisticUniformCollision
namespace Replay
noncomputable def seed (f:Frame) (j:ℕ) : State :=
  let p:=State.start f
  match j with | 0=>p | 1=>p.add f 1 0 0 | 2=>p.add f 1 1 1 | _=>State.origin f
def light (j:ℕ) : Fin 3→ℝ := match j with | 1=> ![0,1,1] | _=> ![1,0,0]
lemma seedStep (f:Frame) (j:ℕ) (hj:j<3) : seed f (j+1)=(seed f j).add f (light j 0) (light j 1) (light j 2) := by
  interval_cases j <;> dsimp only [seed,light,State.origin,State.add]
  all_goals congr 1 <;> norm_num <;> ring
lemma seedPhase {f:Frame} (_C:Coeff f) (k:f.k=4) (t:|f.θ-3/4|≤1/1000)
    (δ:f.δ∈Set.Icc (0:ℝ) (1/100000)) (s:f.s∈Set.Icc (0:ℝ) (1/100000)) (j:ℕ) (hj:j<3) :
    let q:=seed f j
    q.E∈Set.Icc (-(1/1000:ℝ)) (1/1000) ∧ q.h∈Set.Icc (0:ℝ) (1/1000) ∧
    ((light j= ![1,0,0] ∧ q.lam≤ -(1/4:ℝ)) ∨ (light j= ![0,1,1] ∧ (1/4:ℝ)≤q.lam)) := by
  obtain ⟨t1,t2⟩:=abs_le.mp t;obtain ⟨d1,d2⟩:=δ;obtain ⟨s1,s2⟩:=s
  interval_cases j <;> dsimp only [light,seed,State.add,State.start,k] <;> norm_num
  all_goals repeat' apply And.intro
  all_goals try rw [k]
  all_goals linarith only [t1,t2,d1,d2,s1,s2]
lemma seedMargins {f:Frame} (C:Coeff f) (k:f.k=4) (t:|f.θ-3/4|≤1/1000)
    (δ:f.δ∈Set.Icc (0:ℝ) (1/100000)) (s:f.s∈Set.Icc (0:ℝ) (1/100000)) (j:ℕ) (hj:j<3) (i:Fin 3) :
    (light j i=0 ∧ (1/10:ℝ)≤margin (seed f j) f i) ∨ (light j i=1 ∧ margin (seed f j) f i≤ -(1/10:ℝ)) := by
  let q:=seed f j
  obtain ⟨ee,hh,T⟩:=seedPhase C k t δ s j hj
  change q.E∈Set.Icc _ _ at ee;change q.h∈Set.Icc _ _ at hh
  have el:=mul_le_mul_of_nonneg_left ee.1 C.kk.1
  have eu:=mul_le_mul_of_nonneg_left ee.2 C.kk.1
  have kl:=C.kk.2
  have ak:=C.aa.1;have bk:=C.bb.1
  rcases T with ⟨on,lo⟩|⟨off,hi⟩
  · change q.lam≤_ at lo
    have a:=mul_le_mul_of_nonneg_left lo (by linarith only [ak] : 0≤f.a)
    have b:=mul_le_mul_of_nonneg_left lo (by linarith only [bk] : 0≤f.b)
    rw [on];change _ ∨ _;fin_cases i <;> norm_num [margin,State.first,State.second,State.third]
    all_goals change _ at lo; dsimp only [q] at *; nlinarith only [lo,a,b,ak,bk,ee.1,ee.2,hh.1,hh.2,el,eu,kl]
  · change _≤q.lam at hi
    have a:=mul_le_mul_of_nonneg_left hi (by linarith only [ak] : 0≤f.a)
    have b:=mul_le_mul_of_nonneg_left hi (by linarith only [bk] : 0≤f.b)
    rw [off];fin_cases i <;> norm_num [margin,State.first,State.second,State.third]
    all_goals dsimp only [q] at *; nlinarith only [hi,a,b,ak,bk,ee.1,ee.2,hh.1,hh.2,el,eu,kl]
end Replay
end LogisticUniformCollision

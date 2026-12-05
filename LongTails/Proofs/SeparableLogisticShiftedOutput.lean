import LongTails.Proofs.SeparableLogisticShiftedPropagation
import LongTails.Proofs.SeparableLogisticMixedPivots
import LongTails.Proofs.SeparableLogisticMixedLogits

namespace LongTails.Proofs.SeparableLogisticShiftedOutput

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle SeparableLogisticMixedPerturbation
open SeparableLogisticMixedGates SeparableLogisticMixedSensitivity SeparableLogisticShiftedShape
open SeparableLogisticShiftedStages SeparableLogisticShiftedPropagation SeparableLogisticMixedPivots
open SeparableLogisticBoxInverse

open SeparableLogisticMixedStages (Timing orbit)
open SeparableLogisticShiftedScale (frame)

structure Trace (N P : ℕ) where
  β : ℝ
  κ : ℝ
  A : ℝ
  inputs : ℕ → Tape

def Trace.inside {N P : ℕ} (w : Trace N P) (τ : ℝ) : Prop :=
  |w.β|≤1 ∧ |w.κ|≤1 ∧ w.A∈Set.Icc (0:ℝ) (1/32) ∧ ∀ j,(w.inputs j).small τ

def Trace.close {N P : ℕ} (w u : Trace N P) (τ D : ℝ) : Prop :=
  |w.β-u.β|≤D ∧ |w.κ-u.κ|≤D ∧ |w.A-u.A|≤D ∧ ∀ j,(w.inputs j).distLe (u.inputs j) (τ*D)

noncomputable def Trace.state {N P : ℕ} (w : Trace N P) (δ r v : ℝ) :=
  let f := frame δ r w.β w.κ
  orbit f (f.s*v+w.A) P w.inputs

noncomputable def Trace.target {N P : ℕ} (w : Trace N P) (δ r v : ℝ) : Fin 3→ℝ :=
  let f := frame δ r w.β w.κ
  let q := w.state δ r v N
  ![-q.x/(v*δ^2),-q.y/(f.m*v*δ),f.s*v+w.A-q.h]

noncomputable def Trace.nextLogit {N P : ℕ} (w : Trace N P) (δ r v B : ℝ) (j : Fin N) (G : Gate P) :=
  let f := frame δ r w.β w.κ
  odds (mass f (w.state δ r v j) (w.inputs j) G)/B

lemma denominator {δ r v β κ : ℝ} (S : Scale δ r v) :
    let f := frame δ r β κ
    δ/215 ≤ v*δ^2 ∧ δ/215 ≤ f.m*v*δ := by
  intro f
  have hm : δ≤f.m := by
    change δ≤1-(1-δ)^2
    nlinarith only [mul_nonneg S.pos.le (by linarith only [S.tiny] : 0≤1-δ)]
  have vp : 0<v := pos_of_mul_pos_right (S.normal.trans_gt (by linarith only [S.tiny])) S.pos.le
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm vp.le) S.pos.le
  constructor <;> nlinarith only [h,congrArg (fun t : ℝ => δ*t) S.normal,mul_le_mul_of_nonneg_left S.tiny S.pos.le,S.pos]

lemma target_box {δ r v τ : ℝ} {N P : ℕ} (S : Scale δ r v) (T : Timing δ τ P N)
    (w : Trace N P) (Q : w.inside τ) :
    |w.target δ r v 0| ≤ 1 ∧ |w.target δ r v 1| ≤ 1 ∧
    w.target δ r v 2 ∈ Set.Icc (0:ℝ) (1/32) := by
  obtain ⟨hb,hk,hA,hω⟩ := Q
  obtain ⟨drop,near⟩ := invariants S T hb hk hA w.inputs hω N le_rfl
  let f := frame δ r w.β w.κ
  let q := w.state δ r v N
  change |(-q.x)/(v*δ^2)| ≤ 1 ∧ |(-q.y)/(f.m*v*δ)| ≤ 1 ∧ _
  have den := denominator (β:=w.β) (κ:=w.κ) S
  have d0 : 0<v*δ^2 := lt_of_lt_of_le (by positivity [S.pos] : 0<δ/215) den.1
  have d1 : 0<f.m*v*δ := lt_of_lt_of_le (by positivity [S.pos] : 0<δ/215) den.2
  rw [abs_div,abs_neg,abs_of_pos d0,div_le_iff₀ d0,abs_div,abs_neg,abs_of_pos d1,div_le_iff₀ d1]
  refine ⟨near.horizontal.trans (by linarith only [T.small,den.1,S.pos]),
    near.vertical.trans (by linarith only [den.2,S.pos]),drop.1,drop.2.trans ?_⟩
  nlinarith only [T.count]

lemma target_secant {δ r v τ D : ℝ} {N P : ℕ} (S : Scale δ r v) (T : Timing δ τ P N)
    (w u : Trace N P) (Q : w.inside τ) (Q' : u.inside τ) (dp : 0≤D) (rel : w.close u τ D)
    (i : Fin 3) : |w.target δ r v i-u.target δ r v i|≤D/2 := by
  obtain ⟨hb,hk,hA,hω⟩ := Q
  obtain ⟨bb,kk,AA,vω⟩ := Q'
  obtain ⟨db,dk,da,dω⟩ := rel
  obtain ⟨dh,dy,dx,_⟩ := sensitivity S T hb hk hA bb kk AA w.inputs u.inputs hω vω dp db dk da dω N le_rfl
  have den := denominator (β:=w.β) (κ:=w.κ) S
  let f := frame δ r w.β w.κ
  let p := w.state δ r v N
  let q := u.state δ r v N
  have d0 : 0<v*δ^2 := lt_of_lt_of_le (by positivity [S.pos] : 0<δ/215) den.1
  have d1 : 0<f.m*v*δ := lt_of_lt_of_le (by positivity [S.pos] : 0<δ/215) den.2
  fin_cases i
  · change |(-p.x)/(v*δ^2)- -q.x/(v*δ^2)|≤_
    rw [←sub_div,show -p.x- -q.x= -(p.x-q.x) by ring,abs_div,abs_neg,abs_of_pos d0,div_le_iff₀ d0]
    exact dx.trans (by nlinarith only [mul_le_mul_of_nonneg_right T.small dp,mul_le_mul_of_nonneg_right den.1 dp,mul_nonneg S.pos.le dp])
  · change |(-p.y)/(f.m*v*δ)- -q.y/(f.m*v*δ)|≤_
    rw [←sub_div,show -p.y- -q.y= -(p.y-q.y) by ring,abs_div,abs_neg,abs_of_pos d1,div_le_iff₀ d1]
    exact dy.trans (by nlinarith only [mul_le_mul_of_nonneg_right den.2 dp,mul_nonneg S.pos.le dp])
  · exact dh.trans (by nlinarith only [mul_le_mul_of_nonneg_right T.count dp,dp])

end LongTails.Proofs.SeparableLogisticShiftedOutput

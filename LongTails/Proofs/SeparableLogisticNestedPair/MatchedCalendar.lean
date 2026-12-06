import LongTails.Proofs.SeparableLogisticNestedPair.JointShooting
import LongTails.Proofs.SeparableLogisticNestedPair.ProjectedCounts

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting
variable {Q : ℝ}

open SeparableLogisticShiftedCalibration (gateLog inverse)
open SeparableLogisticShiftedScale (base)
open SeparableLogisticMixedPivots (Gate)
open SeparableLogisticBoxInverse (odds)
variable {K P : ℕ} {τ δ r c B : ℝ} {N : ℤ} {burn : ℕ}
noncomputable section

def Matches (x : Controls K P τ c Q) (δ r B : ℝ) (N : ℤ) (burn : ℕ) :=
  feedback δ r c B N burn x=x.val

def LaunchMatches (x : Controls K P τ c Q) (δ r B : ℝ) (N : ℤ) (burn : ℕ) :=
  ∀i : Fin 5,feedback δ r c B N burn x (.inl i)=x.val (.inl i)

lemma Matches.launch {x : Controls K P τ c Q} (h : Matches x δ r B N burn) :
    LaunchMatches x δ r B N burn :=fun i=>congrFun h (.inl i)

lemma start_core_of_launch {x : Controls K P τ c Q} (S : Scales δ r N c τ Q P K)
    (M : LaunchMatches x δ r B N burn) :
    let v := (N:ℝ)/2
    let w := (gates x).source
    let f := projected δ r x
    w.state δ r v K=f.advance ⟨0,0,0⟩ (8*v-1/2) (7*v) v := by
  intro v w f
  let q:=w.state δ r v K
  have fit:= (gateFit x S.time.noise.le).core
  have C := (S.core.bounds fit.1 fit.2.1).1
  have vp : 0<v := by dsimp [v];linarith only [S.size]
  have mp : 0<f.m := S.core.pos.trans_le C.m_range.1
  have s0 : -q.x/(v*δ^2)=w.β := M (0)
  have s1 : -q.y/(f.m*v*δ)=w.κ := M (1)
  have s2 : f.s*v+w.A-q.h=w.A := M (2)
  have B0 := (div_eq_iff (by positivity [S.core.pos] : v*δ^2≠0)).mp s0
  have B1 := (div_eq_iff (by positivity [S.core.pos] : f.m*v*δ≠0)).mp s1
  change q=f.advance ⟨0,0,0⟩ (8*v-1/2) (7*v) v
  obtain ⟨e₁,e₂,e₃⟩ := f.junction v
  ext
  · rw [e₁];change q.x=(8-7*(1-δ)-(base δ+δ^2*w.β))*v-1/2
    have off : (1-base δ)*(2*v)=1-7*δ*(2*v) := S.core.offset
    nlinarith only [B0,off]
  · rw [e₂];change q.y=f.m*(7-(7+δ*w.κ))*v
    nlinarith only [B1]
  · rw [e₃];linarith only [s2]

lemma start_core {x : Controls K P τ c Q} (S : Scales δ r N c τ Q P K)
    (M : Matches x δ r B N burn) :
    let v := (N:ℝ)/2
    let w := (gates x).source
    let f := projected δ r x
    w.state δ r v K=f.advance ⟨0,0,0⟩ (8*v-1/2) (7*v) v := start_core_of_launch S M.launch

lemma start_hidden_of_launch {x : Controls K P τ c Q} (S : Scales δ r N c τ Q P K) (M : LaunchMatches x δ r B N burn) :
    let w := physical δ r N c x
    let start:=w.after (K*(2*P))
    start.p=w.b*launch x true ∧ start.m=w.b*launch x false := by
  intro w start
  have p : start.p/w.b=launch x true := M (3)
  have m : start.m/w.b=launch x false := M (4)
  have nz : w.b≠0 := (tuned S x).bp.ne'
  exact ⟨((div_eq_iff nz).mp p).trans (mul_comm ..),((div_eq_iff nz).mp m).trans (mul_comm ..)⟩

lemma start_hidden {x : Controls K P τ c Q} (S : Scales δ r N c τ Q P K) (M : Matches x δ r B N burn) :
    let w := physical δ r N c x
    let start:=w.after (K*(2*P))
    start.p=w.b*launch x true ∧ start.m=w.b*launch x false := start_hidden_of_launch S M.launch

def prescribed (δ r c : ℝ) (N : ℤ) (x : Controls K P τ c Q) : Pivot K P (sweepLength c)→ℝ
  | .core k a => factor δ r c N x*gateLog ((gates x).source.inputs k) a+
      (physical δ r N c x).correction k a
  | .joint k plus => if plus then ((gates x).mid k).p else ((gates x).mid k).m
  | .aux k s j plus => (gates x).smallRead k s j plus

lemma coreAddress (x : Controls K P τ c Q) (k : Fin K) (a : Gate P) :
    gateLog ((gates x).source.inputs k) a=x.val (.inr (.core k a)) := by
  cases a with
  | third | initial => simp [gateLog,gates,SeparableLogisticShiftedShooting.tape,
      SeparableLogisticShiftedShooting.fill,SeparableLogisticShiftedShooting.read,embedOld]
  | pair i fst => cases fst <;> simp [gateLog,gates,SeparableLogisticShiftedShooting.tape,
      SeparableLogisticShiftedShooting.fill,SeparableLogisticShiftedShooting.read,embedOld]

lemma matched_read {x : Controls K P τ c Q} (S : Scales δ r N c τ Q P K)
    (M : Matches x δ r B N burn) (p : Pivot K P (sweepLength c)) :
    prescribed δ r c N x p + sourceErr δ r c B N burn x p =
    odds ((physical δ r N c x).weight p)/B := by
  have eq := congrFun M (.inr p)
  let w:=physical δ r N c x
  let V:=factor δ r c N x
  let E:=sourceErr δ r c B N burn x
  have nz : V≠0 := (lt_of_lt_of_le (by norm_num : 0<(1:ℝ)/2) (slope_room S x).2).ne'
  cases p with
  | core k a =>
    change (odds (w.weight (.core k a))/B-E (.core k a)-w.correction k a)/V=x.val _ at eq
    change V*gateLog ((gates x).source.inputs k) a+w.correction k a+E (.core k a)=_
    rw [coreAddress]
    have t := (div_eq_iff nz).mp eq
    change _ = odds (w.weight (.core k a))/B
    linarith only [t,mul_comm V (x.val (.inr (.core k a)))]
  | joint k plus =>
    cases plus <;> change odds (w.weight _)/B-E _=x.val _ at eq <;>
      change x.val _+E _=odds (w.weight _)/B <;> linarith only [eq]
  | aux k s j plus =>
    change odds (w.weight _)/B-E _=x.val _ at eq
    change x.val _+E _=odds (w.weight _)/B
    linarith only [eq]

lemma matched_sigmoid {x : Controls K P τ c Q} (S : Scales δ r N c τ Q P K) (bp : 0<B)
    (M : Matches x δ r B N burn) (p : Pivot K P (sweepLength c)) :
    Real.sigmoid (-(B*(prescribed δ r c N x p+sourceErr δ r c B N burn x p)))=
      (physical δ r N c x).weight p := by
  rw [matched_read S M]
  have range:=Model.all_weights (tuned S x) p
  have cp : 0<c := by linarith only [S.cap]
  exact inverse bp ⟨(by positivity : 0<1/c^4).trans_le ((min_weight S x).trans range.1),range.2.trans_lt (by norm_num)⟩

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting

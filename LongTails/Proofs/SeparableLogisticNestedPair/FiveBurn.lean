import LongTails.Proofs.SeparableLogisticNestedPair.FiveRows
import LongTails.Proofs.SeparableLogisticNormalization
import LongTails.Proofs.SeparableLogisticActiveData
import LongTails.Proofs.SeparableLogisticShiftedScores

namespace LongTails.Proofs.SeparableLogisticNestedPair.FiveGram
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticMixedEpoch
open LongTails.Proofs.SeparableLogisticTrajectory (point)
open LongTails.Proofs.SeparableLogisticExecution
open scoped RealInnerProductSpace
noncomputable section

def score (f:Frame) (K v u h : ℝ) (n : Fin 5 → ℝ) (j : Fin 5) :=
  (1-K*v^2)*coreReads f n j+slow v u j*meanRaw K v u n+
    tilt K h j/(1-K)*fastRaw K h n
lemma execute {p:Params} (hn:(p.n:ℕ)=5) (f:Frame) {K v u h B η : ℝ}
    (kp:0<K) (ku:K<1) (scale:0<1-K*v^2) (mp:0≤f.m) (sp:0≤f.s) (rp:0<p.R)
    (rate:5*B=η*p.R^2) (T:ℕ) (n w:ℕ→Fin 5→ℝ) (start:n 0=0)
    (next:∀t<T,∀i,n (t+1) i=n t i+w t i)
    (gate:∀t≤T,∀i,w t i=Real.sigmoid (-(B*score f K v u h (n t) i)))
    (hot:∀t≤T,∃i,5*p.ε<w t i) :
    ∀j≤T,p.ε<loss (data hn f K v u h) ((stoppedStep (data hn f K v u h) η)^[j] 0) := by
  let r:=row f K v u h
  let D:=data hn f K v u h
  let e:=index hn
  let x:Fin p.n→Point p:=fun i=>embed hn (r (e.symm i))
  let P (t:ℕ) := ∑i,n t i • r i
  have rn:(p.n:ℝ)=5:=by exact_mod_cast hn
  have step_eq:η=B*(p.n:ℝ)/p.R^2:=by rw [rn,eq_div_iff (by positivity)];linarith only [rate]
  have sx:∀i,signed D i=p.R • x i:=signed_data hn f K v u h
  have states (t:ℕ) (tc:t≤T):point x B t=embed hn (P t):=by
    induction t with
    | zero=>simp [P,point,start]
    | succ t ih=>
      have ht:t<T:=by omega
      have prev:=ih ht.le
      have weight (i:Fin 5) : Real.sigmoid (-(B*⟪point x B t,x (e i)⟫))=w t i:=by
        rw [prev]
        change Real.sigmoid (-(B*⟪embed hn (P t),embed hn (r (e.symm (e i)))⟫))=_
        rw [e.symm_apply_apply,LinearIsometry.inner_map_map]
        exact (congrArg (fun y:ℝ=>Real.sigmoid (-(B*y))) (rowRead f kp ku scale mp sp (n t) i)).trans (gate t ht.le i).symm
      rw [point,prev,←e.sum_comp (fun i=>Real.sigmoid (-(B*⟪embed hn (P t),x i⟫)) • x i)]
      simp only [←prev,weight]
      rw [prev]
      dsimp only [x,P];simp only [e.symm_apply_apply,next t ht,add_smul,Finset.sum_add_distrib,map_add,map_sum,map_smul]
  have raw (t:ℕ) (tc:t≤T):p.ε<loss D ((step D η)^[t] 0):=by
    obtain ⟨i,hi⟩:=hot t tc
    have lo:=LongTails.Proofs.SeparableLogisticActiveData.row_loss D ((B/p.R) • point x B t) (e i)
    rw [LongTails.Proofs.SeparableLogisticNormalization.score_scaled D x rp.ne' sx B] at lo
    rw [step_eq,LongTails.Proofs.SeparableLogisticNormalization.path_scaled D x rp.ne' sx]
    rw [rn,states t tc] at lo
    change Real.sigmoid (-(B*⟪embed hn (P t),embed hn (r (e.symm (e i)))⟫))/5≤_ at lo
    rw [e.symm_apply_apply,LinearIsometry.inner_map_map] at lo
    have value:=rowRead (u:=u) (h:=h) f kp ku scale mp sp (n t) i
    change ⟪P t,r i⟫=score f K v u h (n t) i at value
    rw [value,←gate t tc i] at lo
    rw [←states t tc] at lo
    linarith only [hi,lo]
  intro j jT
  rw [stopped_of_miss D η j (fun i hi => raw i (by omega))]
  exact raw j jT
end
end LongTails.Proofs.SeparableLogisticNestedPair.FiveGram

namespace LongTails.Proofs.SeparableLogisticNestedPair.FiveGram
open LongTails.Proofs.SeparableLogisticMixedEpoch
open LongTails.Proofs.SeparableLogisticMixedBurn
open LongTails.Proofs.SeparableLogisticShiftedScores
open LongTails.Proofs.SeparableLogisticMixedBurnScores
noncomputable section
lemma helperBurn {f:Frame} {N : ℤ} {δ ρ : ℝ} (C:Cert f N δ ρ) {i:LongTails.Proofs.SeparableLogisticMixedBurn.State}
    (ok:Good N i) :
    (i.t=1 → f.score₃ (pos f i)≤ -(1/50)) ∧
    (i.t≤ -1 → 1/25≤f.score₃ (pos f i)) := by
  have expr:=(identities f i).2.2
  have inV : (0:ℤ) ≤ i.v := le_trans (by decide : (0:ℤ)≤1) ok.2.1
  have inU : (0:ℤ) ≤ i.u := inV.trans ok.2.2.2.1
  have nu: (0:ℝ) ≤ i.u:=by exact_mod_cast inU
  have nv: (0:ℝ) ≤ i.v:=by exact_mod_cast inV
  have vu:(i.v:ℝ)≤N:=by exact_mod_cast ok.2.2.1
  have ub:(i.u:ℝ)-i.v≤6*N:=by exact_mod_cast ok.2.2.2.2.1
  have pitch:δ*(N:ℝ)≤1/107:=by linarith only [C.pitch,C.positive]
  constructor
  · intro eq
    rw [eq] at expr
    norm_num only [Int.cast_one,mul_one] at expr
    nlinarith only [expr,C.base,mul_le_mul_of_nonneg_right C.tangent.2 nu,
      mul_le_mul_of_nonneg_right C.gap.2 nv,mul_le_mul_of_nonneg_left vu C.positive.le,pitch]
  · intro small
    have st:(i.t:ℝ)≤ -1:=by exact_mod_cast small
    have bp:0≤f.b:=by linarith only [C.base]
    nlinarith only [expr,mul_le_mul_of_nonneg_left st bp,C.base,
      mul_le_mul_of_nonneg_right C.tangent.1 nu,mul_le_mul_of_nonneg_right C.gap.1 nv,
      mul_le_mul_of_nonneg_left ub C.positive.le,mul_nonneg C.positive.le nv,pitch]

lemma robust {w G Y F u v h K : ℝ} (Klo:0≤K) (Khi:K≤1/100000)
    (v1:|v|≤1/100) (outer:|u|≤2) (skew:|h|≤K) (Yfit:|Y|≤16*K) (Ffit:|F|≤1) (base:G=(1-K*v^2)*w+u*Y+h/(1-K)*F) :
    (w≤ -(1/50) → G≤ -(1/100)) ∧ (1/25≤w → 1/100≤G) := by
  have vv:v^2≤1:=by nlinarith only [sq_le_sq' (abs_le.mp v1).1 (abs_le.mp v1).2]
  have p : 9/10≤1-K*v^2 := by nlinarith only [mul_le_mul_of_nonneg_left vv Klo,Khi]
  have yd : |u*Y|≤32*K:=by rw [abs_mul];nlinarith only [mul_le_mul outer Yfit (abs_nonneg _) (by norm_num : 0≤(2:ℝ))]
  have den:0<1-K:=by linarith
  have fd : |h/(1-K)*F|≤2*K:=by
    rw [abs_mul,abs_div,abs_of_nonneg den.le]
    apply (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) den.le) Ffit).trans
    apply (div_le_iff₀ den).mpr
    nlinarith only [skew,mul_le_mul_of_nonneg_left Khi Klo,Klo]
  constructor
  · intro wi
    nlinarith only [mul_le_mul_of_nonneg_left wi (show 0≤1-K*v^2 by linarith),base,(abs_le.mp yd).2,(abs_le.mp fd).2,p,Khi]
  · intro wi
    nlinarith only [mul_le_mul_of_nonneg_left wi (show 0≤1-K*v^2 by linarith),base,(abs_le.mp yd).1,(abs_le.mp fd).1,p,Khi]
end
end LongTails.Proofs.SeparableLogisticNestedPair.FiveGram

namespace LongTails.Proofs.SeparableLogisticNestedPair.FiveGram
open LongTails.Proofs.SeparableLogisticMixedBurn
open LongTails.Proofs.SeparableLogisticMixedEpoch (Frame)
open LongTails.Proofs.SeparableLogisticMixedBurnScores (pos)
open LongTails.Proofs.SeparableLogisticShiftedScores (Cert)
noncomputable section

def burnWeights (x : State) (e:ℤ) : Fin 5 → ℝ :=
  ![((x.t:ℝ)+x.u+x.v)/2,(x.u:ℝ)/2,(x.v:ℝ)/2,(x.v:ℝ)/2+e,(x.v:ℝ)/2+e]

lemma burnMean (x:State) (e:ℤ) (K v : ℝ) :
    meanRaw K v (-2+25*v/8) (burnWeights x e) =
      2*K*e+K*v/16*(17*(x.v:ℝ)-16*x.u-8*x.t) := by
  simp [meanRaw,burnWeights]
  ring

lemma burnFast (x:State) (e:ℤ) (K h : ℝ) :
    fastRaw K h (burnWeights x e) = h*(x.v:ℝ)/2 := by
  simp [fastRaw,burnWeights]
  ring

lemma burnRange {N:ℤ} {x:State} (ok:Good N x) {e:ℤ} (ev:-1≤e ∧ e≤1)
    {K v α : ℝ} (kp:0≤K) (vp:0≤v) (vs:v*(N:ℝ)≤1) (hfit:|α| *(N:ℝ)≤1) :
    |meanRaw K v (-2+25*v/8) (burnWeights x e)|≤16*K ∧
    |fastRaw K α (burnWeights x e)|≤1 := by
  have nn:(1:ℝ)≤(N:ℝ):=by exact_mod_cast ok.2.1.trans ok.2.2.1
  have xp:(0:ℝ)≤x.v:=by exact_mod_cast (le_trans (by decide : (0:ℤ)≤1) ok.2.1)
  have xv:(x.v:ℝ)≤N:=by exact_mod_cast ok.2.2.1
  have xu:(x.u:ℝ)≤7*N:=by
    have p:=ok.2.2.2.2.1;have j:=ok.2.2.1
    exact_mod_cast (by omega : x.u≤7*N)
  have uv:(x.v:ℝ)≤x.u:=by exact_mod_cast ok.2.2.2.1
  have te:(x.t:ℝ)∈Set.Icc (-3:ℝ) 1:=by
    rcases ok.1 with h|h|h <;> rw [h] <;> norm_num
  have ec:((e:ℝ)∈Set.Icc (-1:ℝ) 1):=by constructor <;> exact_mod_cast (by omega: _)
  have low:-(120*(N:ℝ)) ≤ 17*(x.v:ℝ)-16*x.u-8*x.t:=by linarith only [nn,xu,xp,te.2]
  have high:17*(x.v:ℝ)-16*x.u-8*x.t≤41*N:=by linarith only [nn,xv,uv,xp,te.1]
  have l:=mul_le_mul_of_nonneg_left low vp
  have h:=mul_le_mul_of_nonneg_left high vp
  rw [burnMean,burnFast]
  constructor
  · apply abs_le.mpr
    have vl:v*(17*(x.v:ℝ)-16*x.u-8*x.t)≥ -120:=by linarith only [l,vs]
    have vh:v*(17*(x.v:ℝ)-16*x.u-8*x.t)≤41:=by linarith only [h,vs]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left vl kp,mul_le_mul_of_nonneg_left vh kp,mul_le_mul_of_nonneg_left ec.1 kp,mul_le_mul_of_nonneg_left ec.2 kp,kp]
  · rw [abs_div,abs_mul,abs_of_nonneg xp]
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_left xv (abs_nonneg α),hfit]

lemma oldCore (f:Frame) (x:State) (e:ℤ) :
    let w:=burnWeights x e
    coreReads f w 0=(pos f x).x ∧ coreReads f w 1=f.score₂ (pos f x) ∧
      coreReads f w 2=f.score₃ (pos f x) := by
  obtain ⟨a,b,c⟩:=LongTails.Proofs.SeparableLogisticShiftedScores.identities f x
  simp [coreReads,burnWeights]
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c]⟩

lemma outerSign {s d v K Y : ℝ} (kp:0≤K) (vp:0≤v) (vs:v≤1) (ks:K≤1/10)
    (yp:|Y|≤16*K) (edge:32*K*v≤d) (dp:0≤d) :
    (d≤s → d/4≤(1-K*v^2)*s-v*Y) ∧ (s≤ -d → (1-K*v^2)*s-v*Y≤ -(d/4)) := by
  have vv:v^2≤1:=by nlinarith only [mul_self_le_mul_self vp vs]
  have P:9/10≤1-K*v^2:=by nlinarith only [mul_le_mul_of_nonneg_left vv kp,ks]
  have pl:0≤1-K*v^2:=by linarith
  have yl:=mul_le_mul_of_nonneg_left (abs_le.mp yp).1 vp
  have yh:=mul_le_mul_of_nonneg_left (abs_le.mp yp).2 vp
  constructor
  · intro h;nlinarith only [mul_le_mul_of_nonneg_left h pl, mul_le_mul_of_nonneg_right P dp,edge,yh,dp]
  · intro h;nlinarith only [mul_le_mul_of_nonneg_left h pl, mul_le_mul_of_nonneg_right P dp,edge,yl,dp]

end
end LongTails.Proofs.SeparableLogisticNestedPair.FiveGram

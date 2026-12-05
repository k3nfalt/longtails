import LongTails.Proofs.SeparableLogisticRelay.RelayWarmAlgebra
import LongTails.Proofs.SeparableLogisticRelay.RelayReset
namespace LogisticUniformCollision
namespace Warm
open Replay Set
structure Near (B:ℝ) (f:Frame) (w:State) (η:ℝ):Prop where
  first:1-r B f w 0 0≤η
  third:r B f w 0 2≤η
  middleFirst:r B f w 1 0≤η
  middleSecond:1-r B f w 1 1≤η
  lastFirst:1-r B f w 2 0≤η
  lastSecond:r B f w 2 1≤η
  lastThird:r B f w 2 2≤η
lemma near {B η:ℝ} {f:Frame} {w:State} (C:Coeff f) (b:0≤B) (noise:Real.exp (-B/1000)≤η)
    (err:η≤1/1000000) (k:f.k=4) (th:f.θ∈Icc (74/100:ℝ) (3/4))
    (d:f.δ∈Icc (0:ℝ) (1/1000000)) (s:0≤f.s) (h:0≤w.h)
    (E:w.E∈Icc (-3/100:ℝ) (1/1000000)) (lam:w.lam∈Icc (-31/1000:ℝ) (1/1000))
    (first:1-r B f w 0 0≤η) (third:r B f w 0 2≤η) (t:r B f w 0 1∈Icc (1/8:ℝ) (7/8)):
    Near B f w η:=by
  let p:=orbit B f w
  let q:=r B f w
  have val (j:ℕ) (i:Fin 3):q j i∈Icc (0:ℝ) 1:=Reset.probabilities B f (p j) i
  have l (j:ℕ):(p (j+1)).lam=(p j).lam+q j 0-q j 1-f.θ*q j 2:=(Reset.raw_step B f w j).1
  have e (j:ℕ):(p (j+1)).E-(p j).E∈Icc (-4*f.δ) f.δ:=by
    have eq:=(Reset.raw_step B f w j).2.1
    rw [k] at eq
    change (p (j+1)).E=(p j).E+f.δ*(q j 1-4*q j 2) at eq
    have lo:=mul_le_mul_of_nonneg_left (show -(4:ℝ)≤q j 1-4*q j 2 by linarith only [(val j 1).1,(val j 2).2]) d.1
    have hi:=mul_le_mul_of_nonneg_left (show q j 1-4*q j 2≤1 by linarith only [(val j 1).2,(val j 2).1]) d.1
    constructor <;> nlinarith only [eq,lo,hi]
  have hh (j:ℕ):0≤(p j).h:= h.trans (height f B w j s).1
  change (p 0).E∈Icc _ _ at E;change (p 0).lam∈Icc _ _ at lam
  change 1-q 0 0≤η at first;change q 0 2≤η at third;change q 0 1∈Icc _ _ at t
  have θpos:0≤f.θ:=by linarith only [th.1]
  have θub:f.θ≤1:=by linarith only [th.2]
  have v0:=mul_le_mul θub third (val 0 2).1 zero_le_one
  have vpos (j:ℕ):0≤f.θ*q j 2:=mul_nonneg θpos (val j 2).1
  have L1:(p 1).lam∈Icc (9/100:ℝ) (9/10):=by constructor <;> nlinarith only [l 0,lam.1,lam.2,v0,vpos 0,t.1,t.2,first,(val 0 0).2,err]
  have E1: (p 1).E∈Icc (-(31/1000):ℝ) (1/1000):=by constructor <;> linarith only [(e 0).1,(e 0).2,E.1,E.2,d.2]
  have s1:(1/1000:ℝ)≤(p 1).first:=by dsimp only [State.first];linarith only [L1.1,E1.1]
  have s2:(p 1).second f≤ -1/1000:=by
    have p0:=mul_le_mul C.aa.1 L1.1 (by norm_num) (by linarith only [C.aa.1]:0≤f.a)
    dsimp only [State.second];nlinarith only [p0,E1.2]
  have a:q 1 0≤η:=(cold b s1).trans noise
  have b1:1-q 1 1≤η:=by have z:=hot b s2;change _≤q 1 1 at z;linarith only [z,noise]
  have L2:(p 2).lam≤ -(1/10:ℝ):=by
    nlinarith only [l 0,l 1,lam.2,t.1,(val 0 0).2,vpos 0,vpos 1,a,b1,err]
  have E2:(p 2).E≤1/10000:=by linarith only [(e 1).2,(e 0).2,E.2,d.2]
  have E2l:-(31/1000:ℝ)≤(p 2).E:=by linarith only [(e 1).1,(e 0).1,E.1,d.2]
  have s3:(p 2).first≤ -1/1000:=by dsimp only [State.first];linarith only [L2,E2]
  have s4:(1/1000:ℝ)≤(p 2).second f:=by
    have p0:=mul_le_mul_of_nonneg_left L2 (by linarith only [C.aa.1]:0≤f.a)
    dsimp only [State.second];nlinarith only [p0,C.aa.1,E2l]
  have s5:(1/1000:ℝ)≤(p 2).third f:=by
    have p0:=mul_le_mul_of_nonneg_left L2 (by linarith only [C.bb.1]:0≤f.b)
    have p1:=mul_le_mul_of_nonneg_left E2 C.kk.1
    dsimp only [State.third];nlinarith only [p0,p1,hh 2,C.bb.1,C.kk.2]
  refine ⟨first,third,a,b1,?_,(cold b s4).trans noise,(cold b s5).trans noise⟩
  have z:=hot b s3; change _≤q 2 0 at z;change 1-q 2 0≤_;linarith only [z,noise]
end Warm
end LogisticUniformCollision

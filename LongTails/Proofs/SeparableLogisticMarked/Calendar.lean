import LongTails.Proofs.SeparableLogisticTrajectory
import Mathlib.Data.Finset.Sort

namespace LongTails.Proofs.SeparableLogisticMarked

open scoped RealInnerProductSpace Classical
open LongTails.Proofs.SeparableLogisticTrajectory

namespace LogisticCone

noncomputable section

lemma telescopes (M:ℕ→ℝ) (s N:ℕ):(∑t∈Finset.range N,(M (s+t+1)-M (s+t)))=M (s+N)-M s:=by
  induction N with
  | zero=>simp
  | succ n ih=>rw [Finset.sum_range_succ,ih,←Nat.add_assoc];ring

lemma sliding (M:ℕ→ℝ) (mono:Monotone M) (a T N k:ℕ) (room:a+N+k≤T):
    (∑t∈Finset.range N,(M (a+t+k)-M (a+t)))≤k*(M T-M a):=by
  induction k with
  | zero=>simp
  | succ j ih=>
    have prev:=ih (by omega)
    have eq(t:ℕ):M (a+t+(j+1))-M (a+t)=M (a+t+j)-M (a+t)+(M (a+j+t+1)-M (a+j+t)):=by
      rw [show a+t+(j+1)=a+j+t+1 by omega,show a+t+j=a+j+t by omega];ring
    simp only [eq,Finset.sum_add_distrib,telescopes,Nat.cast_succ]
    linarith only [prev,mono (show a+j+N≤T by omega),mono (Nat.le_add_right a j)]

end

end LogisticCone

namespace LogisticSimplex

noncomputable section

def scales (q:ℝ):ℕ:=⌈4*q⌉₊+1

lemma dyadic {q S B Y:ℝ} (qh:1≤q) (sp:0≤S) (bp:0<B) (yb:1/B≤Y)
    (logS:Real.log (1+S*B)≤q):S<2^(scales q)*Y:=by
  have yp:0<Y:=(by positivity:0<1/B).trans_le yb
  have log2:1/2≤Real.log 2:=by have h:=Real.one_sub_inv_le_log_of_pos (by norm_num:0<(2:ℝ));norm_num at h ⊢;linarith only [h]
  have j:4*q≤(scales q:ℝ):=by
    have c:=Nat.le_ceil (4*q);dsimp only [scales];rw [Nat.cast_add_one];linarith only [c]
  have l:Real.log (1+S*B)≤(scales q:ℝ)*Real.log 2:=by nlinarith only [qh,j,logS,mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (scales q))]
  have exp:=Real.exp_le_exp.mpr l
  rw [Real.exp_log (by positivity),←Real.log_pow,Real.exp_log (by positivity)] at exp
  have cmp:=mul_le_mul exp yb (by positivity:0≤1/B) (by positivity:0≤(2:ℝ)^(scales q))
  have e:(1+S*B)*(1/B)=1/B+S:=by field_simp
  rw [e] at cmp;linarith only [cmp,one_div_pos.mpr bp]

end

end LogisticSimplex

namespace LocalFaceMass

noncomputable section

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma hot_score (x:I→E) {B θ:ℝ} (bp:0<B) (tp:0<θ) {t:ℕ} {i:I}
    (hit:θ≤weight x B t i) : ⟪point x B t,x i⟫≤ -Real.log θ/B:=by
  let s:=B*⟪point x B t,x i⟫
  change θ≤Real.sigmoid (-s) at hit
  have h:Real.sigmoid (-s)≤Real.exp (-s):=by
    rw [Real.sigmoid_def,neg_neg,Real.exp_neg,inv_le_inv₀ (by positivity) (by positivity)]
    linarith
  have f:=Real.log_le_log tp (hit.trans h)
  rw [Real.log_exp] at f
  apply (le_div_iff₀ bp).mpr
  change Real.log θ≤ -(B*⟪point x B t,x i⟫) at f
  linarith only [f]

lemma tick_mass (x:I→E) {B m:ℝ} (s l:ℕ) (live:∀a<l,m≤∑i,weight x B (s+a) i):
    m*l≤total x B (s+l)-total x B s:=by
  induction l with
  | zero=>simp
  | succ l ih=>
    have acc:=ih (fun a h=>live a (by omega))
    rw [←Nat.add_assoc,total_succ,Nat.cast_succ]
    linarith only [acc,live l (by omega)]

lemma missedScore (x:I→E)(A:Finset I){B:ℝ}(bp:0<B)(t:ℕ)(no:¬∀i∈A,0≤⟪point x B t,x i⟫):
    1≤2*(total x B (t+1)-total x B t):=by
  push Not at no
  obtain ⟨i,_,neg⟩:=no
  have pro:0≤-(B*⟪point x B t,x i⟫):=neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos bp.le neg.le)
  have z:=Real.sigmoid_strictMono.monotone pro
  rw [Real.sigmoid_zero] at z
  have a:weight x B t i≤∑k,weight x B t k:=Finset.single_le_sum (f:=fun k=>weight x B t k) (fun k _=>(Real.sigmoid_pos _).le) (Finset.mem_univ i)
  rw [total_succ];change _≤weight x B t i at z;linarith only [a,z]

end

end LocalFaceMass

end LongTails.Proofs.SeparableLogisticMarked

import LongTails.Proofs.SeparableLogisticScalarDiscount
import Mathlib.Topology.Order.Compact

namespace LongTails.Proofs.SeparableLogisticScalarOptimum

open LogisticRenewal.Isotonic

variable {ι:Type*} [Fintype ι] [Preorder ι]

lemma compact_best (a:ι→ℝ) (one:∀i,1≤a i) :
    ∃t:ι→ℝ,(∀i,0≤t i ∧ t i≤1) ∧ Monotone t ∧
      ∀u:ι→ℝ,(∀i,0≤u i)→Monotone u→charge a u≤charge a t := by
  let B:Set (ι→ℝ):=Set.Icc (fun _=>0) (fun _=>1) ∩ {v|Monotone v}
  have closed:IsClosed {v:ι→ℝ|Monotone v} := by
    have e:{v:ι→ℝ|Monotone v}=⋂(i:ι)(j:ι)(_h:i≤j),{v:ι→ℝ|v i≤v j}:=by ext; simp [Monotone]
    rw [e];exact isClosed_iInter (fun i=>isClosed_iInter (fun j=>isClosed_iInter (fun _=>
      isClosed_le (continuous_apply i) (continuous_apply j))))
  have comp:IsCompact B:=isCompact_Icc.inter_right closed
  have z:(fun _:ι=>(0:ℝ))∈B:=⟨⟨fun _=>le_rfl,fun _=>zero_le_one⟩,monotone_const⟩
  have cont:Continuous (charge a):=by unfold charge contact;fun_prop
  obtain ⟨t,ht,best⟩:=comp.exists_isMaxOn ⟨_,z⟩ cont.continuousOn
  refine ⟨t,fun i=>⟨ht.1.1 i,ht.1.2 i⟩,ht.2,?_⟩
  intro u un um
  let v:=fun i=>min (u i) 1
  have mem:v∈B:=⟨⟨fun i=>le_min (un i) zero_le_one,fun _=>min_le_right _ _⟩,um.min monotone_const⟩
  apply le_trans _ (best mem)
  apply Finset.sum_le_sum
  intro i _
  by_cases h:u i≤1
  · simp [v,min_eq_left h]
  · have ge:1≤u i:=le_of_not_ge h
    have aa:0≤a i:=zero_le_one.trans (one i)
    have x:a i≤u i*a i:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right ge aa
    simp only [v,min_eq_right ge,one_mul,contact]
    nlinarith only [mul_self_le_mul_self (sub_nonneg.mpr (one i)) (show a i-1≤u i*a i-1 by linarith)]

lemma energy (a t:ι→ℝ) (tn:∀i,0≤t i) (tm:Monotone t)
    (best:∀u:ι→ℝ,(∀i,0≤u i)→Monotone u→charge a u≤charge a t) :
    charge a t=∑i,(a i*t i)^2 := by
  have zero:=projected a t (fun _=>0) tn tm (fun _=>le_rfl) monotone_const best
  have two:=projected a t (fun i=>2*t i) tn tm (fun i=>by positivity [tn i])
    (fun i j h=>mul_le_mul_of_nonneg_left (tm h) (by norm_num)) best
  have eq:(∑i,(a i*(2*t i-t i))^2)=∑i,(a i*t i)^2:=by apply Finset.sum_congr rfl;intros;ring
  rw [eq] at two
  have eq2:charge a (fun i=>2*t i)=2*charge a t-2*(∑i,(a i*t i)^2) := by
    simp only [charge,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _=>by dsimp [contact];ring)
  rw [eq2] at two
  have v0:charge a (fun _=>0)=0:=by simp [charge,contact]
  simp only [v0,zero_add,zero_sub,mul_neg,neg_sq] at zero
  linarith only [zero,two]

end LongTails.Proofs.SeparableLogisticScalarOptimum
